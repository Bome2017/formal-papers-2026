module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian E. Häggblom, "Gaussian
   Critical-Threshold Instability in Real Phase Retrieval", arXiv:2609.28198,
   https://arxiv.org/abs/2609.28198. Original paper copyright (c) 2026 Christian E. Häggblom,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMatrix.GaussianMatrixGram
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_2609_28198.Defs

import PaperLib.Probability.RandomMatrix.WishartSpectralTail
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Rectangular Gaussian Hard Edge and Inverse Moments

Hard-edge lower-tail bounds, central inverse-operator moments, row-conditioned factor moments, and
truncated inverse moments for the smallest nonzero singular value `μ_s(C) = σ_{M - s}(C)` of a
rectangular standard Gaussian matrix `C ∈ ℝ^{(M - s) × M}`.

All results are proved inside `namespace Papers.arxiv_2609_28198` under standard Lean axioms.

## Main declarations

* `rectangular_gaussian_hard_edge_unscaled`, `rectangular_gaussian_hard_edge`: pure-power
  rectangular Gaussian hard-edge lower-tail bounds.
* `spectralNorm_inv_eq_inv_sigmaMin`, `sigmaMin_rowOrthoLeft_eq_muRect`,
  `spectralNorm_inv_rowOrthoLeft_eq_inv_muRect`: spectral norm of the inverse row-orthogonalized
  factor `S(C)⁻¹`.
* `central_inverse_operator_moments_of_lt`, `central_inverse_operator_moments`: `L^p` moments of
  `μ_s(C)⁻¹` in the central overlap regime.
* `horizStack`, `rowCondFactor`, `row_conditioned_factor_moments`: block-matrix helpers and `L^p`
  moment bounds for `S⁻¹`, `G₁ S⁻¹`, and `K = (-G₁ S⁻¹, I_s)`.
* `truncated_inverse_moment`: truncated inverse second-moment bounds for `s ≥ 2` and the
  logarithmic endpoint `s = 1`.
-/

public section

open scoped ENNReal InnerProductSpace Matrix Real
open MeasureTheory ProbabilityTheory TauCeti.Probability

namespace Papers.arxiv_2609_28198

/-! ### 1. Rectangular Gaussian Hard-Edge Estimates -/

section RectangularHardEdge

private lemma measureReal_singularValue_last_le_aux {M s k : ℕ} (hk_eq : M - s = k) (hk : 1 ≤ k)
    (hs : 1 ≤ s) {ε : ℝ} (hε : 0 < ε) :
    (stdGaussianMatrix k M).real {Cmat | Cmat.singularValue (k - 1) ≤ ε} ≤
      (2 * Real.exp 1 * Real.sqrt (M : ℝ) / (s : ℝ) * ε) ^ (s + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hle : m + 1 ≤ M := by omega
  have hM_eq : M = (m + 1) + s := by omega
  have hM_cast : (M : ℝ) = ((m + 1 : ℕ) : ℝ) + (s : ℝ) := by exact_mod_cast hM_eq
  set μ := stdGaussianMatrix (m + 1) M
  have hε2 : 0 < (2 * ε) ^ 2 := sq_pos_of_pos (by positivity)
  let S : Set (selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) :=
    {W | (W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ).PosDef ∧ wishartMinEigenvalue W < (2 * ε) ^ 2}
  have hae : ∀ᵐ Cmat ∂μ, (Cmat * Cmatᵀ).PosDef :=
    ae_posDef_mul_transpose_stdGaussianMatrix hle
  have hsub_ae : {Cmat : Matrix (Fin (m + 1)) (Fin M) ℝ | Cmat.singularValue m ≤ ε} ≤ᵐ[μ]
      gaussianGram ⁻¹' S := by
    filter_upwards [hae] with Cmat hpos hle_ε
    refine ⟨?_, ?_⟩
    · simpa [gaussianGram_coe] using hpos
    · rw [← singularValue_last_sq_eq_wishartMinEigenvalue Cmat]
      have hnn : 0 ≤ Cmat.singularValue m := Matrix.singularValue_nonneg Cmat m
      have hsq : Cmat.singularValue m ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ hnn hle_ε 2
      nlinarith
  have hmeas_le : μ {Cmat | Cmat.singularValue m ≤ ε} ≤ (μ.map gaussianGram) S := by
    calc μ {Cmat | Cmat.singularValue m ≤ ε}
        ≤ μ (gaussianGram ⁻¹' S) := measure_mono_ae hsub_ae
      _ ≤ (μ.map gaussianGram) S :=
        Measure.le_map_apply (measurable_gaussianGram (m + 1) M).aemeasurable S
  have hreal_le : μ.real {Cmat | Cmat.singularValue m ≤ ε} ≤ (μ.map gaussianGram).real S := by
    rw [Measure.real_def, Measure.real_def]
    exact ENNReal.toReal_mono (measure_ne_top _ _) hmeas_le
  have hmap : μ.map gaussianGram =
      nonsingularWishartMeasure (((m + 1 : ℕ) : ℝ) + (s : ℝ))
        (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) := by
    rw [map_gaussianGram_stdGaussianMatrix_eq_nonsingular hle, hM_cast]
  have htail := measureReal_minEigenvalue_lt_nonsingularWishartMeasure_le_pow
    (k := m + 1) (p := s) (Nat.succ_pos m) hε2
  have hreal_bound : μ.real {Cmat | Cmat.singularValue m ≤ ε} ≤
      (Real.exp 1 * Real.sqrt (((m + 1 : ℕ) : ℝ) + (s : ℝ)) / ((s : ℝ) + 1) *
        Real.sqrt ((2 * ε) ^ 2)) ^ (s + 1) := by
    refine hreal_le.trans ?_
    rw [hmap]
    exact htail
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  refine hreal_bound.trans ?_
  rw [← hM_cast, Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * ε)]
  refine pow_le_pow_left₀ (by positivity) ?_ (s + 1)
  have hdiv : Real.exp 1 * Real.sqrt (M : ℝ) / ((s : ℝ) + 1) ≤
      Real.exp 1 * Real.sqrt (M : ℝ) / (s : ℝ) :=
    div_le_div_of_nonneg_left (by positivity) hs_pos (by linarith)
  calc Real.exp 1 * Real.sqrt (M : ℝ) / ((s : ℝ) + 1) * (2 * ε)
      ≤ Real.exp 1 * Real.sqrt (M : ℝ) / (s : ℝ) * (2 * ε) :=
        mul_le_mul_of_nonneg_right hdiv (by positivity)
    _ = 2 * Real.exp 1 * Real.sqrt (M : ℝ) / (s : ℝ) * ε := by ring

/-- Unscaled rectangular Gaussian hard-edge lower-tail bound: there exists an absolute constant
`C > 0` such that `P(μ_s(C) ≤ ε) ≤ (C * √M / s * ε) ^ (s + 1)` for all `1 ≤ s ≤ M - 1` and
`ε > 0`. -/
theorem rectangular_gaussian_hard_edge_unscaled :
    ∃ C > 0, ∀ M s : ℕ, 1 ≤ s → s ≤ M - 1 → ∀ ε : ℝ, 0 < ε →
      (stdGaussianMatrix (M - s) M).real {Cmat | muRect (M := M) (s := s) Cmat ≤ ε} ≤
        (C * Real.sqrt (M : ℝ) / (s : ℝ) * ε) ^ (s + 1) := by
  refine ⟨2 * Real.exp 1, by positivity, ?_⟩
  intro M s hs hsM ε hε
  have hk : 1 ≤ M - s := by omega
  have hne : M - s ≠ 0 := by omega
  have hset : {Cmat : Matrix (Fin (M - s)) (Fin M) ℝ | muRect (M := M) (s := s) Cmat ≤ ε} =
      {Cmat | Cmat.singularValue (M - s - 1) ≤ ε} := by
    ext Cmat
    simp [muRect_def, hne]
  rw [hset]
  exact measureReal_singularValue_last_le_aux rfl hk hs hε

/-- Scaled rectangular Gaussian hard-edge lower-tail bound: there exist absolute constants
`C, c > 0` such that `P(μ_s(C) ≤ u * s / √M) ≤ (C * u) ^ (s + 1)` for all `1 ≤ s ≤ M - 1` and
`0 < u ≤ c`. -/
theorem rectangular_gaussian_hard_edge :
    ∃ C > 0, ∃ c > 0, ∀ M s : ℕ, 1 ≤ s → s ≤ M - 1 → ∀ u : ℝ, 0 < u → u ≤ c →
      (stdGaussianMatrix (M - s) M).real
          {Cmat | muRect (M := M) (s := s) Cmat ≤ u * ((s : ℝ) / Real.sqrt (M : ℝ))} ≤
        (C * u) ^ (s + 1) := by
  obtain ⟨C, hC, hunscaled⟩ := rectangular_gaussian_hard_edge_unscaled
  refine ⟨C, hC, 1, zero_lt_one, ?_⟩
  intro M s hs hsM u hu _
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
  have hsqrt_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hM_pos
  have hε : 0 < u * ((s : ℝ) / Real.sqrt (M : ℝ)) := by positivity
  refine (hunscaled M s hs hsM _ hε).trans_eq ?_
  congr 1
  field_simp [hs_pos.ne', hsqrt_pos.ne']

end RectangularHardEdge

/-! ### 2. Spectral Norm of Inverses and Row-Orthogonalized Factors -/

section SpectralNormInverse

/-- For an invertible square matrix `S ∈ ℝ^{m × m}` (`m ≥ 1`), the spectral norm of `S⁻¹` equals
`(sigmaMin S)⁻¹`. -/
theorem spectralNorm_inv_eq_inv_sigmaMin {m : ℕ} (hm : 1 ≤ m) {S : Matrix (Fin m) (Fin m) ℝ}
    (hS : IsUnit S.det) :
    Matrix.spectralNorm S⁻¹ = (sigmaMin S)⁻¹ := by
  have hrank : S.rank = m := by
    have hmul : S.mulVecLin.comp S⁻¹.mulVecLin = LinearMap.id := by
      rw [← Matrix.mulVecLin_mul, Matrix.mul_nonsing_inv S hS, Matrix.mulVecLin_one]
    have hsurj : Function.Surjective S.mulVecLin :=
      Function.RightInverse.surjective (fun x ↦ congrArg (fun f : _ →ₗ[ℝ] _ ↦ f x) hmul)
    rw [Matrix.rank, LinearMap.range_eq_top.mpr hsurj, finrank_top]
    simp
  have hσ_pos : 0 < sigmaMin S := (sigmaMin_pos_iff hm S).mpr hrank
  have hSSinv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hS
  have hSinvS : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hS
  have hlin_mul : ∀ (A B : Matrix (Fin m) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin m)),
      A.toEuclideanLin (B.toEuclideanLin x) = (A * B).toEuclideanLin x := fun A B x ↦ by
    ext i
    change (A *ᵥ (B *ᵥ x.ofLp)) i = ((A * B) *ᵥ x.ofLp) i
    rw [Matrix.mulVec_mulVec]
  have hlin_one : ∀ x : EuclideanSpace ℝ (Fin m),
      (1 : Matrix (Fin m) (Fin m) ℝ).toEuclideanLin x = x := fun x ↦ by
    ext i
    change ((1 : Matrix (Fin m) (Fin m) ℝ) *ᵥ x.ofLp) i = x.ofLp i
    simp
  refine le_antisymm ?_ ?_
  · rw [Matrix.spectralNorm_le_iff (inv_nonneg.mpr hσ_pos.le)]
    intro x
    have h1 := sigmaMin_mul_norm_le S (S⁻¹.toEuclideanLin x)
    rw [hlin_mul, hSSinv, hlin_one] at h1
    rw [inv_mul_eq_div, le_div_iff₀' hσ_pos]
    exact h1
  · obtain ⟨x, hx, hSx⟩ := exists_unit_norm_apply_eq_sigmaMin hm S
    have h1 := Matrix.norm_toEuclideanLin_le_spectralNorm S⁻¹ (S.toEuclideanLin x)
    rw [hlin_mul, hSinvS, hlin_one, hx, hSx] at h1
    rw [inv_le_iff_one_le_mul₀ hσ_pos]
    exact h1

private lemma isHermitian_eigenvalues₀_congr {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℝ}
    (hAB : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (k : Fin (Fintype.card (Fin m))) :
    hA.eigenvalues₀ k = hB.eigenvalues₀ k := by
  subst hAB; rfl

/-- When `(C * Cᵀ).PosDef`, the least singular value of `rowOrthoLeft h C` equals `muRect C`. -/
theorem sigmaMin_rowOrthoLeft_eq_muRect {M s : ℕ} (h : M - s ≤ M)
    {C : Matrix (Fin (M - s)) (Fin M) ℝ} (hC : (C * Cᵀ).PosDef) :
    sigmaMin (rowOrthoLeft h C) = muRect (M := M) (s := s) C := by
  by_cases h0 : M - s = 0
  · simp [sigmaMin_def, muRect_def, h0]
  · have hm : 1 ≤ M - s := by omega
    rw [sigmaMin_eq_singularValue hm, muRect_def, ite_eq_right_iff.mpr (fun heq ↦ absurd heq h0)]
    let k : Fin (M - s) := ⟨M - s - 1, by omega⟩
    have hgram : rowOrthoLeft h C * (rowOrthoLeft h C)ᴴ = C * Cᴴ := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        rowOrthoLeft_mul_transpose_eq h hC
    have hsq : (rowOrthoLeft h C).singularValue k ^ 2 = C.singularValue k ^ 2 := by
      rw [singularValue_sq_eq_eigenvalues₀_mul_transpose (rowOrthoLeft h C) k,
        singularValue_sq_eq_eigenvalues₀_mul_transpose C k]
      exact isHermitian_eigenvalues₀_congr hgram _ _ _
    have hnn1 : 0 ≤ (rowOrthoLeft h C).singularValue k := Matrix.singularValue_nonneg _ _
    have hnn2 : 0 ≤ C.singularValue k := Matrix.singularValue_nonneg _ _
    exact (sq_eq_sq₀ hnn1 hnn2).mp hsq

/-- When `(C * Cᵀ).PosDef` and `1 ≤ M - s`, the spectral norm of `(rowOrthoLeft h C)⁻¹` equals
`(muRect C)⁻¹`. -/
theorem spectralNorm_inv_rowOrthoLeft_eq_inv_muRect {M s : ℕ} (hm : 1 ≤ M - s) (h : M - s ≤ M)
    {C : Matrix (Fin (M - s)) (Fin M) ℝ} (hC : (C * Cᵀ).PosDef) :
    Matrix.spectralNorm (rowOrthoLeft h C)⁻¹ = (muRect (M := M) (s := s) C)⁻¹ := by
  rw [spectralNorm_inv_eq_inv_sigmaMin hm (rowOrthoLeft_isUnit_det h hC),
    sigmaMin_rowOrthoLeft_eq_muRect h hC]

end SpectralNormInverse

/-! ### 3. Central Inverse-Operator Moments -/

section CentralInverseMoments

/-- General central inverse-operator moment bound: for `η > 0` and `p > 0`, there is `C > 0`
such that whenever `1 ≤ s ≤ M - 1`, `η * M ≤ s`, and `p < s + 1`, `μ_s(C)^(-p)` is integrable
with `𝔼[μ_s(C)^(-p)] ≤ C * M^(-p / 2)`. -/
theorem central_inverse_operator_moments_of_lt {η p : ℝ} (hη0 : 0 < η) (hp : 0 < p) :
    ∃ C > 0, ∀ M s : ℕ, 1 ≤ s → s ≤ M - 1 → η * (M : ℝ) ≤ (s : ℝ) → p < (s : ℝ) + 1 →
      Integrable
        (fun Cmat : Matrix (Fin (M - s)) (Fin M) ℝ ↦ (muRect (M := M) (s := s) Cmat) ^ (-p))
        (stdGaussianMatrix (M - s) M) ∧
      ∫ Cmat, (muRect (M := M) (s := s) Cmat) ^ (-p) ∂(stdGaussianMatrix (M - s) M) ≤
        C * (M : ℝ) ^ (-p / 2) := by
  obtain ⟨C₀, hC₀, htail⟩ := rectangular_gaussian_hard_edge_unscaled
  let Cη : ℝ := C₀ / η
  have hCη : 0 < Cη := div_pos hC₀ hη0
  let L : ℝ := 2 * Cη
  have hL : 0 < L := by positivity
  let δp : ℝ := ((Nat.floor p : ℝ) + 1) - p
  have hδp : 0 < δp := by
    dsimp [δp]
    linarith [Nat.lt_floor_add_one p]
  let K : ℝ := L ^ p + p * L ^ p / δp
  have hK : 0 < K := by positivity
  refine ⟨K, hK, ?_⟩
  intro M s hs hsM hηM hps
  set μ := stdGaussianMatrix (M - s) M
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hsqrt_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hM_pos
  let Y : Matrix (Fin (M - s)) (Fin M) ℝ → ℝ :=
    fun Cmat ↦ Real.sqrt (M : ℝ) / muRect (M := M) (s := s) Cmat
  have hY_nn : 0 ≤ᵐ[μ] Y :=
    Filter.Eventually.of_forall fun Cmat ↦ div_nonneg hsqrt_pos.le (muRect_nonneg Cmat)
  have hY_meas : Measurable Y := measurable_const.div (measurable_muRect M s)
  have hδ_le : δp ≤ (s : ℝ) + 1 - p := by
    have hfl : Nat.floor p < s + 1 :=
      (Nat.floor_lt hp.le).mpr (by exact_mod_cast hps : p < ((s + 1 : ℕ) : ℝ))
    have hfl_le : (Nat.floor p : ℝ) + 1 ≤ (s : ℝ) + 1 := by
      have : Nat.floor p + 1 ≤ s + 1 := hfl
      exact_mod_cast this
    dsimp [δp]
    linarith
  have hY_tail : ∀ v : ℝ, 0 < v → μ.real {Cmat | v ≤ Y Cmat} ≤ (Cη / v) ^ (s + 1) := by
    intro v hv
    have hsub : {Cmat | v ≤ Y Cmat} ⊆
        {Cmat | muRect (M := M) (s := s) Cmat ≤ Real.sqrt (M : ℝ) / v} := by
      intro Cmat hCmat
      change v ≤ Real.sqrt (M : ℝ) / muRect (M := M) (s := s) Cmat at hCmat
      have hμ_pos : 0 < muRect (M := M) (s := s) Cmat := by
        by_contra hle
        have h0 : muRect (M := M) (s := s) Cmat = 0 :=
          le_antisymm (not_lt.mp hle) (muRect_nonneg Cmat)
        rw [h0, div_zero] at hCmat
        linarith
      exact (le_div_iff₀ hv).mpr (by rw [mul_comm]; exact (le_div_iff₀ hμ_pos).mp hCmat)
    have hmono : μ.real {Cmat | v ≤ Y Cmat} ≤
        μ.real {Cmat | muRect (M := M) (s := s) Cmat ≤ Real.sqrt (M : ℝ) / v} :=
      measureReal_mono hsub
    have hε : 0 < Real.sqrt (M : ℝ) / v := div_pos hsqrt_pos hv
    refine hmono.trans ((htail M s hs hsM _ hε).trans ?_)
    refine pow_le_pow_left₀ (by positivity) ?_ (s + 1)
    have hM_div_s : (M : ℝ) / (s : ℝ) ≤ 1 / η := by
      rw [div_le_div_iff₀ hs_pos hη0, one_mul]
      linarith
    calc C₀ * Real.sqrt (M : ℝ) / (s : ℝ) * (Real.sqrt (M : ℝ) / v)
        = C₀ * ((M : ℝ) / (s : ℝ)) / v := by
          field_simp [hs_pos.ne', hv.ne']
          rw [Real.sq_sqrt hM_pos.le]
      _ ≤ C₀ * (1 / η) / v := by gcongr
      _ = Cη / v := by dsimp [Cη]; ring
  have hIoi_split : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) L ∪ Set.Ioi L := by
    ext v
    simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro hv
      rcases le_or_gt v L with h | h
      · exact Or.inl ⟨hv, h⟩
      · exact Or.inr h
    · rintro (⟨hv, _⟩ | hv)
      · exact hv
      · exact hL.trans hv
  have hpart1 : ENNReal.ofReal p *
      ∫⁻ v in Set.Ioc (0 : ℝ) L, μ {Cmat | v ≤ Y Cmat} * ENNReal.ofReal (v ^ (p - 1)) ≤
        ENNReal.ofReal (L ^ p) := by
    have hle1 : ∫⁻ v in Set.Ioc (0 : ℝ) L, μ {Cmat | v ≤ Y Cmat} * ENNReal.ofReal (v ^ (p - 1)) ≤
        ∫⁻ v in Set.Ioc (0 : ℝ) L, ENNReal.ofReal (v ^ (p - 1)) := by
      refine setLIntegral_mono_ae' measurableSet_Ioc (Filter.Eventually.of_forall fun v _ ↦ ?_)
      calc μ {Cmat | v ≤ Y Cmat} * ENNReal.ofReal (v ^ (p - 1))
          ≤ 1 * ENNReal.ofReal (v ^ (p - 1)) := by gcongr; exact prob_le_one
        _ = ENNReal.ofReal (v ^ (p - 1)) := one_mul _
    have hint1 : IntervalIntegrable (fun v : ℝ ↦ v ^ (p - 1)) volume 0 L :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have hval1 : ∫ v in (0 : ℝ)..L, v ^ (p - 1) = L ^ p / p := by
      rw [integral_rpow (Or.inl (by linarith : -1 < p - 1))]
      simp [Real.zero_rpow hp.ne']
    have hset1 : ∫⁻ v in Set.Ioc (0 : ℝ) L, ENNReal.ofReal (v ^ (p - 1)) =
        ENNReal.ofReal (L ^ p / p) := by
      have hint_on : IntegrableOn (fun v : ℝ ↦ v ^ (p - 1)) (Set.Ioc 0 L) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).mp hint1
      rw [← ofReal_integral_eq_lintegral_ofReal hint_on
        (ae_restrict_of_forall_mem measurableSet_Ioc fun v hv ↦
          Real.rpow_nonneg hv.1.le _),
        ← intervalIntegral.integral_of_le hL.le, hval1]
    calc ENNReal.ofReal p *
          ∫⁻ v in Set.Ioc (0 : ℝ) L, μ {Cmat | v ≤ Y Cmat} * ENNReal.ofReal (v ^ (p - 1))
        ≤ ENNReal.ofReal p * ENNReal.ofReal (L ^ p / p) := by
          rw [← hset1]; gcongr
      _ = ENNReal.ofReal (p * (L ^ p / p)) := (ENNReal.ofReal_mul hp.le).symm
      _ = ENNReal.ofReal (L ^ p) := by congr 1; field_simp [hp.ne']
  have hpart2 : ENNReal.ofReal p *
      ∫⁻ v in Set.Ioi L, μ {Cmat | v ≤ Y Cmat} * ENNReal.ofReal (v ^ (p - 1)) ≤
        ENNReal.ofReal (p * L ^ p / δp) := by
    have hexp : p - (s : ℝ) - 2 < -1 := by linarith
    have hint2 : IntegrableOn (fun v : ℝ ↦ Cη ^ (s + 1) * v ^ (p - (s : ℝ) - 2))
        (Set.Ioi L) volume :=
      (integrableOn_Ioi_rpow_of_lt hexp hL).const_mul (Cη ^ (s + 1))
    have hmono2 : ∫⁻ v in Set.Ioi L, μ {Cmat | v ≤ Y Cmat} * ENNReal.ofReal (v ^ (p - 1)) ≤
        ∫⁻ v in Set.Ioi L, ENNReal.ofReal (Cη ^ (s + 1) * v ^ (p - (s : ℝ) - 2)) := by
      refine setLIntegral_mono_ae' measurableSet_Ioi (Filter.Eventually.of_forall fun v hv ↦ ?_)
      have hv_pos : 0 < v := hL.trans hv
      have hmeas_v : μ {Cmat | v ≤ Y Cmat} ≤ ENNReal.ofReal ((Cη / v) ^ (s + 1)) := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
        exact ENNReal.ofReal_le_ofReal (hY_tail v hv_pos)
      calc μ {Cmat | v ≤ Y Cmat} * ENNReal.ofReal (v ^ (p - 1))
          ≤ ENNReal.ofReal ((Cη / v) ^ (s + 1)) * ENNReal.ofReal (v ^ (p - 1)) := by gcongr
        _ = ENNReal.ofReal ((Cη / v) ^ (s + 1) * v ^ (p - 1)) :=
            (ENNReal.ofReal_mul (by positivity)).symm
        _ = ENNReal.ofReal (Cη ^ (s + 1) * v ^ (p - (s : ℝ) - 2)) := by
            congr 1
            rw [div_pow, div_eq_mul_inv, mul_assoc, ← Real.rpow_natCast v (s + 1),
              ← Real.rpow_neg hv_pos.le, ← Real.rpow_add hv_pos]
            congr 2
            push_cast
            ring
    have hval2 : ∫ v in Set.Ioi L, Cη ^ (s + 1) * v ^ (p - (s : ℝ) - 2) =
        Cη ^ (s + 1) * (L ^ (p - (s : ℝ) - 1) / ((s : ℝ) + 1 - p)) := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt hexp hL]
      have h1 : p - (s : ℝ) - 2 + 1 = p - (s : ℝ) - 1 := by ring
      have hne1 : p - (s : ℝ) - 1 ≠ 0 := by linarith
      have hne2 : (s : ℝ) + 1 - p ≠ 0 := by linarith
      rw [h1]
      congr 1
      field_simp [hne1, hne2]
      ring
    have hbound2 : p * (Cη ^ (s + 1) * (L ^ (p - (s : ℝ) - 1) / ((s : ℝ) + 1 - p))) ≤
        p * L ^ p / δp := by
      have hrew : Cη ^ (s + 1) * L ^ (p - (s : ℝ) - 1) = L ^ p * (Cη / L) ^ (s + 1) := by
        have hCL_pow : (Cη / L) ^ (s + 1) = Cη ^ (s + 1) * L ^ (-(((s + 1 : ℕ) : ℝ))) := by
          rw [div_pow, div_eq_mul_inv, ← Real.rpow_natCast L (s + 1), ← Real.rpow_neg hL.le]
        rw [hCL_pow]
        calc Cη ^ (s + 1) * L ^ (p - (s : ℝ) - 1)
            = Cη ^ (s + 1) * (L ^ p * L ^ (-(((s + 1 : ℕ) : ℝ)))) := by
              rw [← Real.rpow_add hL]
              congr 2
              push_cast
              ring
          _ = L ^ p * (Cη ^ (s + 1) * L ^ (-(((s + 1 : ℕ) : ℝ)))) := by ring
      have hhalf : (Cη / L) ^ (s + 1) ≤ 1 := by
        have hCL : Cη / L = 1 / 2 := by dsimp [L]; field_simp [hCη.ne']
        rw [hCL]
        exact pow_le_one₀ (by norm_num) (by norm_num)
      have hsp_pos : 0 < (s : ℝ) + 1 - p := by linarith
      calc p * (Cη ^ (s + 1) * (L ^ (p - (s : ℝ) - 1) / ((s : ℝ) + 1 - p)))
          = p * (L ^ p * (Cη / L) ^ (s + 1)) / ((s : ℝ) + 1 - p) := by rw [← hrew]; ring
        _ ≤ p * (L ^ p * 1) / ((s : ℝ) + 1 - p) := by gcongr
        _ = p * L ^ p / ((s : ℝ) + 1 - p) := by ring
        _ ≤ p * L ^ p / δp := div_le_div_of_nonneg_left (by positivity) hδp hδ_le
    calc ENNReal.ofReal p *
          ∫⁻ v in Set.Ioi L, μ {Cmat | v ≤ Y Cmat} * ENNReal.ofReal (v ^ (p - 1))
        ≤ ENNReal.ofReal p *
            ∫⁻ v in Set.Ioi L, ENNReal.ofReal (Cη ^ (s + 1) * v ^ (p - (s : ℝ) - 2)) := by
          gcongr
      _ = ENNReal.ofReal p *
            ENNReal.ofReal (∫ v in Set.Ioi L, Cη ^ (s + 1) * v ^ (p - (s : ℝ) - 2)) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hint2
            (ae_restrict_of_forall_mem measurableSet_Ioi fun v hv ↦
              mul_nonneg (by positivity) (Real.rpow_nonneg (hL.trans hv).le _))]
      _ = ENNReal.ofReal (p * (Cη ^ (s + 1) * (L ^ (p - (s : ℝ) - 1) / ((s : ℝ) + 1 - p)))) := by
          rw [hval2, ← ENNReal.ofReal_mul hp.le]
      _ ≤ ENNReal.ofReal (p * L ^ p / δp) := ENNReal.ofReal_le_ofReal hbound2
  have hY_lin : ∫⁻ Cmat, ENNReal.ofReal (Y Cmat ^ p) ∂μ ≤ ENNReal.ofReal K := by
    rw [MeasureTheory.lintegral_rpow_eq_lintegral_meas_le_mul μ hY_nn hY_meas.aemeasurable hp,
      hIoi_split, lintegral_union measurableSet_Ioi (Set.Ioc_disjoint_Ioi_same), mul_add]
    calc (ENNReal.ofReal p *
            ∫⁻ v in Set.Ioc (0 : ℝ) L, μ {Cmat | v ≤ Y Cmat} * ENNReal.ofReal (v ^ (p - 1))) +
          (ENNReal.ofReal p *
            ∫⁻ v in Set.Ioi L, μ {Cmat | v ≤ Y Cmat} * ENNReal.ofReal (v ^ (p - 1)))
        ≤ ENNReal.ofReal (L ^ p) + ENNReal.ofReal (p * L ^ p / δp) := add_le_add hpart1 hpart2
      _ = ENNReal.ofReal K := (ENNReal.ofReal_add (by positivity) (by positivity)).symm
  have hY_int : Integrable (fun Cmat ↦ Y Cmat ^ p) μ := by
    refine ⟨(hY_meas.pow_const p).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall fun Cmat ↦
        Real.rpow_nonneg (div_nonneg hsqrt_pos.le (muRect_nonneg Cmat)) p)]
    exact lt_of_le_of_lt hY_lin ENNReal.ofReal_lt_top
  have hY_exp : ∫ Cmat, Y Cmat ^ p ∂μ ≤ K := by
    have hle := hY_lin
    rw [← ofReal_integral_eq_lintegral_ofReal hY_int
      (Filter.Eventually.of_forall fun Cmat ↦
        Real.rpow_nonneg (div_nonneg hsqrt_pos.le (muRect_nonneg Cmat)) p)] at hle
    exact (ENNReal.ofReal_le_ofReal_iff hK.le).mp hle
  have hscale : (fun Cmat : Matrix (Fin (M - s)) (Fin M) ℝ ↦
        (muRect (M := M) (s := s) Cmat) ^ (-p)) =
      fun Cmat ↦ (M : ℝ) ^ (-p / 2) * Y Cmat ^ p := by
    funext Cmat
    dsimp [Y]
    rw [Real.div_rpow hsqrt_pos.le (muRect_nonneg Cmat),
      div_eq_mul_inv (Real.sqrt (M : ℝ) ^ p), ← Real.rpow_neg (muRect_nonneg Cmat),
      Real.sqrt_eq_rpow, ← Real.rpow_mul hM_pos.le, ← mul_assoc, ← Real.rpow_add hM_pos]
    have hexp0 : -p / 2 + 1 / 2 * p = 0 := by ring
    rw [hexp0, Real.rpow_zero, one_mul]
  rw [hscale]
  refine ⟨hY_int.const_mul _, ?_⟩
  rw [integral_const_mul, mul_comm K ((M : ℝ) ^ (-p / 2))]
  exact mul_le_mul_of_nonneg_left hY_exp (Real.rpow_nonneg hM_pos.le _)

/-- Central inverse-operator moment bound: for fixed `η ∈ (0, 1/2)` and `p > 0`, there exist
`M₀ : ℕ` and `C > 0` such that for all `M ≥ M₀` and `s ∈ centralOverlapSet η M`, `μ_s(C)^(-p)` is
integrable with `𝔼[μ_s(C)^(-p)] ≤ C * M^(-p / 2)`. -/
theorem central_inverse_operator_moments {η p : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2) (hp : 0 < p) :
    ∃ M₀ : ℕ, ∃ C > 0, ∀ M s : ℕ, M₀ ≤ M → s ∈ centralOverlapSet η M →
      Integrable
        (fun Cmat : Matrix (Fin (M - s)) (Fin M) ℝ ↦ (muRect (M := M) (s := s) Cmat) ^ (-p))
        (stdGaussianMatrix (M - s) M) ∧
      ∫ Cmat, (muRect (M := M) (s := s) Cmat) ^ (-p) ∂(stdGaussianMatrix (M - s) M) ≤
        C * (M : ℝ) ^ (-p / 2) := by
  obtain ⟨C, hC, hlt⟩ := central_inverse_operator_moments_of_lt hη0 hp
  let M₀ : ℕ := max (Nat.ceil (1 / η) + 1) (Nat.ceil (p / η) + 1)
  refine ⟨M₀, C, hC, ?_⟩
  intro M s hM hs_mem
  rw [mem_centralOverlapSet] at hs_mem
  have hM1 : (1 / η : ℝ) < (M : ℝ) := by
    have h1 : Nat.ceil (1 / η) + 1 ≤ M := le_trans (le_max_left _ _) hM
    have h2 : 1 / η ≤ (Nat.ceil (1 / η) : ℝ) := Nat.le_ceil _
    have h3 : ((Nat.ceil (1 / η) : ℝ) + 1) ≤ (M : ℝ) := by exact_mod_cast h1
    linarith
  have hMp : (p / η : ℝ) < (M : ℝ) := by
    have h1 : Nat.ceil (p / η) + 1 ≤ M := le_trans (le_max_right _ _) hM
    have h2 : p / η ≤ (Nat.ceil (p / η) : ℝ) := Nat.le_ceil _
    have h3 : ((Nat.ceil (p / η) : ℝ) + 1) ≤ (M : ℝ) := by exact_mod_cast h1
    linarith
  have hηM_gt1 : 1 < η * (M : ℝ) := by
    have := (div_lt_iff₀ hη0).mp hM1
    linarith
  have hηM_gtp : p < η * (M : ℝ) := by
    have := (div_lt_iff₀ hη0).mp hMp
    linarith
  have hs1 : 1 ≤ s := by
    have : (1 : ℝ) < (s : ℝ) := hηM_gt1.trans_le hs_mem.1
    exact_mod_cast this.le
  have hsM : s ≤ M - 1 := by
    have h1 : (s : ℝ) < (M : ℝ) - 1 := by linarith [hs_mem.2]
    have h2 : s + 1 ≤ M := by
      have : (s : ℝ) + 1 < (M : ℝ) := by linarith
      exact_mod_cast this.le
    omega
  have hps : p < (s : ℝ) + 1 := by linarith [hs_mem.1]
  exact hlt M s hs1 hsM hs_mem.1 hps

end CentralInverseMoments

/-! ### 4. Horizontal Block Stacking and Row-Conditioned Factor Moments -/

section RowConditionedFactor

/-- Horizontal block concatenation `(A, B) ∈ ℝ^{s × (m₁ + m₂)}`. -/
def horizStack {s m₁ m₂ : ℕ} (A : Matrix (Fin s) (Fin m₁) ℝ) (B : Matrix (Fin s) (Fin m₂) ℝ) :
    Matrix (Fin s) (Fin (m₁ + m₂)) ℝ :=
  Matrix.of fun i ↦ Fin.append (A i) (B i)

/-- Definitional expansion of `horizStack`. -/
theorem horizStack_def {s m₁ m₂ : ℕ} (A : Matrix (Fin s) (Fin m₁) ℝ)
    (B : Matrix (Fin s) (Fin m₂) ℝ) :
    horizStack A B = Matrix.of (fun i ↦ Fin.append (A i) (B i)) := by rfl

/-- Left block evaluation of `horizStack`. -/
@[simp] theorem horizStack_castAdd {s m₁ m₂ : ℕ} (A : Matrix (Fin s) (Fin m₁) ℝ)
    (B : Matrix (Fin s) (Fin m₂) ℝ) (i : Fin s) (j : Fin m₁) :
    horizStack A B i (Fin.castAdd m₂ j) = A i j := by
  rw [horizStack_def, Matrix.of_apply]
  exact Fin.append_left (A i) (B i) j

/-- Right block evaluation of `horizStack`. -/
@[simp] theorem horizStack_natAdd {s m₁ m₂ : ℕ} (A : Matrix (Fin s) (Fin m₁) ℝ)
    (B : Matrix (Fin s) (Fin m₂) ℝ) (i : Fin s) (j : Fin m₂) :
    horizStack A B i (Fin.natAdd m₁ j) = B i j := by
  rw [horizStack_def, Matrix.of_apply]
  exact Fin.append_right (A i) (B i) j

/-- `horizStack` is jointly continuous in `(A, B)`. -/
theorem continuous_horizStack {s m₁ m₂ : ℕ} :
    Continuous (fun p : Matrix (Fin s) (Fin m₁) ℝ × Matrix (Fin s) (Fin m₂) ℝ ↦
      horizStack p.1 p.2) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
  · have h : (fun p : Matrix (Fin s) (Fin m₁) ℝ × Matrix (Fin s) (Fin m₂) ℝ ↦
        horizStack p.1 p.2 i (Fin.castAdd m₂ j₁)) = fun p ↦ p.1 i j₁ := by
      ext p; exact horizStack_castAdd p.1 p.2 i j₁
    rw [h]
    exact (continuous_apply j₁).comp ((continuous_apply i).comp continuous_fst)
  · have h : (fun p : Matrix (Fin s) (Fin m₁) ℝ × Matrix (Fin s) (Fin m₂) ℝ ↦
        horizStack p.1 p.2 i (Fin.natAdd m₁ j₂)) = fun p ↦ p.2 i j₂ := by
      ext p; exact horizStack_natAdd p.1 p.2 i j₂
    rw [h]
    exact (continuous_apply j₂).comp ((continuous_apply i).comp continuous_snd)

/-- `horizStack` is jointly measurable in `(A, B)`. -/
theorem measurable_horizStack {s m₁ m₂ : ℕ} :
    Measurable (fun p : Matrix (Fin s) (Fin m₁) ℝ × Matrix (Fin s) (Fin m₂) ℝ ↦
      horizStack p.1 p.2) := by
  refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
  refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
  · have h : (fun p : Matrix (Fin s) (Fin m₁) ℝ × Matrix (Fin s) (Fin m₂) ℝ ↦
        horizStack p.1 p.2 i (Fin.castAdd m₂ j₁)) = fun p ↦ p.1 i j₁ := by
      ext p; exact horizStack_castAdd p.1 p.2 i j₁
    rw [h]
    exact (measurable_pi_apply j₁).comp ((measurable_pi_apply i).comp measurable_fst)
  · have h : (fun p : Matrix (Fin s) (Fin m₁) ℝ × Matrix (Fin s) (Fin m₂) ℝ ↦
        horizStack p.1 p.2 i (Fin.natAdd m₁ j₂)) = fun p ↦ p.2 i j₂ := by
      ext p; exact horizStack_natAdd p.1 p.2 i j₂
    rw [h]
    exact (measurable_pi_apply j₂).comp ((measurable_pi_apply i).comp measurable_snd)

private lemma norm_horizStack_transpose_mulVec_sq_general {s m₁ m₂ : ℕ}
    (A : Matrix (Fin s) (Fin m₁) ℝ) (B : Matrix (Fin s) (Fin m₂) ℝ) (u : Fin s → ℝ) :
    ‖WithLp.toLp 2 ((horizStack A B)ᵀ *ᵥ u)‖ ^ 2 =
      ‖WithLp.toLp 2 (Aᵀ *ᵥ u)‖ ^ 2 + ‖WithLp.toLp 2 (Bᵀ *ᵥ u)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcoord : ((horizStack A B)ᵀ *ᵥ u) (Fin.castAdd m₂ j) = (Aᵀ *ᵥ u) j := by
      simp [Matrix.mulVec, dotProduct]
    simp [hcoord]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcoord : ((horizStack A B)ᵀ *ᵥ u) (Fin.natAdd m₁ j) = (Bᵀ *ᵥ u) j := by
      simp [Matrix.mulVec, dotProduct]
    simp [hcoord]

/-- Pythagorean identity for `(horizStack A 1)ᵀ *ᵥ u`. -/
theorem norm_horizStack_transpose_mulVec_sq {s m₁ : ℕ} (A : Matrix (Fin s) (Fin m₁) ℝ)
    (u : Fin s → ℝ) :
    ‖WithLp.toLp 2 ((horizStack A (1 : Matrix (Fin s) (Fin s) ℝ))ᵀ *ᵥ u)‖ ^ 2 =
      ‖WithLp.toLp 2 (Aᵀ *ᵥ u)‖ ^ 2 + ‖WithLp.toLp 2 u‖ ^ 2 := by
  rw [norm_horizStack_transpose_mulVec_sq_general, Matrix.transpose_one, Matrix.one_mulVec]

/-- Spectral norm triangle bound for horizontal block concatenation:
`‖(A, B)‖₂ ≤ ‖A‖₂ + ‖B‖₂`. -/
theorem spectralNorm_horizStack_le {s m₁ m₂ : ℕ} (A : Matrix (Fin s) (Fin m₁) ℝ)
    (B : Matrix (Fin s) (Fin m₂) ℝ) :
    Matrix.spectralNorm (horizStack A B) ≤ Matrix.spectralNorm A + Matrix.spectralNorm B := by
  rw [← Matrix.spectralNorm_transpose (horizStack A B),
    ← Matrix.spectralNorm_transpose A, ← Matrix.spectralNorm_transpose B,
    Matrix.spectralNorm_le_iff (add_nonneg (Matrix.spectralNorm_nonneg _)
      (Matrix.spectralNorm_nonneg _))]
  intro u
  have hsq : ‖(horizStack A B)ᵀ.toEuclideanLin u‖ ^ 2 ≤
      (‖Aᵀ.toEuclideanLin u‖ + ‖Bᵀ.toEuclideanLin u‖) ^ 2 := by
    have hpyth := norm_horizStack_transpose_mulVec_sq_general A B u.ofLp
    have h1 : ‖(horizStack A B)ᵀ.toEuclideanLin u‖ ^ 2 =
        ‖Aᵀ.toEuclideanLin u‖ ^ 2 + ‖Bᵀ.toEuclideanLin u‖ ^ 2 := hpyth
    rw [h1]
    nlinarith [norm_nonneg (Aᵀ.toEuclideanLin u), norm_nonneg (Bᵀ.toEuclideanLin u)]
  have hle : ‖(horizStack A B)ᵀ.toEuclideanLin u‖ ≤
      ‖Aᵀ.toEuclideanLin u‖ + ‖Bᵀ.toEuclideanLin u‖ :=
    (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq
  calc ‖(horizStack A B)ᵀ.toEuclideanLin u‖
      ≤ ‖Aᵀ.toEuclideanLin u‖ + ‖Bᵀ.toEuclideanLin u‖ := hle
    _ ≤ Matrix.spectralNorm Aᵀ * ‖u‖ + Matrix.spectralNorm Bᵀ * ‖u‖ :=
        add_le_add (Matrix.norm_toEuclideanLin_le_spectralNorm Aᵀ u)
          (Matrix.norm_toEuclideanLin_le_spectralNorm Bᵀ u)
    _ = (Matrix.spectralNorm Aᵀ + Matrix.spectralNorm Bᵀ) * ‖u‖ := (add_mul _ _ _).symm

/-- Gram matrix of a horizontal block concatenation: `(A, B)(A, B)ᵀ = A Aᵀ + B Bᵀ`. -/
theorem horizStack_mul_transpose {s m₁ m₂ : ℕ} (A : Matrix (Fin s) (Fin m₁) ℝ)
    (B : Matrix (Fin s) (Fin m₂) ℝ) :
    horizStack A B * (horizStack A B)ᵀ = A * Aᵀ + B * Bᵀ := by
  ext i k
  simp [Matrix.mul_apply, Fin.sum_univ_add]

/-- For `K = (A, I_s)`, the Gram matrix satisfies `K Kᵀ ≽ I_s`, i.e., `(K Kᵀ - 1).PosSemidef`. -/
theorem horizStack_mul_transpose_ge_one {s m₁ : ℕ} (A : Matrix (Fin s) (Fin m₁) ℝ) :
    (horizStack A (1 : Matrix (Fin s) (Fin s) ℝ) *
      (horizStack A (1 : Matrix (Fin s) (Fin s) ℝ))ᵀ - 1).PosSemidef := by
  rw [horizStack_mul_transpose, Matrix.transpose_one, Matrix.mul_one, add_sub_cancel_right]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose A

/-- The row-conditioned factor `K := (-G₁ S⁻¹, I_s)` associated to `C` and `G₁`, where
`S = rowOrthoLeft h C`. -/
noncomputable def rowCondFactor {M s : ℕ} (h : M - s ≤ M) (C : Matrix (Fin (M - s)) (Fin M) ℝ)
    (G₁ : Matrix (Fin s) (Fin (M - s)) ℝ) : Matrix (Fin s) (Fin ((M - s) + s)) ℝ :=
  horizStack (-(G₁ * (rowOrthoLeft h C)⁻¹)) (1 : Matrix (Fin s) (Fin s) ℝ)

/-- Definitional expansion of `rowCondFactor`. -/
theorem rowCondFactor_def {M s : ℕ} (h : M - s ≤ M) (C : Matrix (Fin (M - s)) (Fin M) ℝ)
    (G₁ : Matrix (Fin s) (Fin (M - s)) ℝ) :
    rowCondFactor h C G₁ =
      horizStack (-(G₁ * (rowOrthoLeft h C)⁻¹)) (1 : Matrix (Fin s) (Fin s) ℝ) := by rfl

private lemma continuous_matrix_adjugate (m : ℕ) :
    Continuous (fun A : Matrix (Fin m) (Fin m) ℝ ↦ A.adjugate) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  have h : (fun A : Matrix (Fin m) (Fin m) ℝ ↦ A.adjugate i j) =
      fun A ↦ (A.updateRow j (Pi.single i 1)).det := by
    funext A
    exact Matrix.adjugate_apply A i j
  rw [h]
  refine Continuous.matrix_det (continuous_pi fun r ↦ continuous_pi fun c ↦ ?_)
  by_cases hr : r = j
  · subst hr
    simp [Matrix.updateRow_self, continuous_const]
  · simp only [Matrix.updateRow_ne hr]
    exact (continuous_apply c).comp (continuous_apply r)

private lemma measurable_matrix_inv (m : ℕ) :
    Measurable (fun A : Matrix (Fin m) (Fin m) ℝ ↦ A⁻¹) := by
  have h : (fun A : Matrix (Fin m) (Fin m) ℝ ↦ A⁻¹) =
      fun A ↦ A.det⁻¹ • A.adjugate := by
    funext A
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [h]
  exact ((continuous_id.matrix_det.measurable.inv).smul (continuous_matrix_adjugate m).measurable)

private lemma measurable_matrix_mul (a b c : ℕ) :
    Measurable (fun p : Matrix (Fin a) (Fin b) ℝ × Matrix (Fin b) (Fin c) ℝ ↦ p.1 * p.2) := by
  refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
  have h : (fun p : Matrix (Fin a) (Fin b) ℝ × Matrix (Fin b) (Fin c) ℝ ↦ (p.1 * p.2) i j) =
      fun p ↦ ∑ k : Fin b, p.1 i k * p.2 k j := by
    funext p; rfl
  rw [h]
  exact Finset.measurable_sum Finset.univ fun k _ ↦
    ((measurable_pi_apply (a := k)).comp ((measurable_pi_apply (a := i)).comp measurable_fst) :
      Measurable fun p : Matrix (Fin a) (Fin b) ℝ × Matrix (Fin b) (Fin c) ℝ ↦ p.1 i k).mul
      ((measurable_pi_apply (a := j)).comp ((measurable_pi_apply (a := k)).comp measurable_snd))

/-- `rowCondFactor h` is jointly measurable in `(C, G₁)`. -/
theorem measurable_rowCondFactor {M s : ℕ} (h : M - s ≤ M) :
    Measurable (fun pCG : Matrix (Fin (M - s)) (Fin M) ℝ × Matrix (Fin s) (Fin (M - s)) ℝ ↦
      rowCondFactor h pCG.1 pCG.2) := by
  have hSinv : Measurable (fun pCG : Matrix (Fin (M - s)) (Fin M) ℝ ×
      Matrix (Fin s) (Fin (M - s)) ℝ ↦ (rowOrthoLeft h pCG.1)⁻¹) :=
    (measurable_matrix_inv (M - s)).comp ((measurable_rowOrthoLeft h).comp measurable_fst)
  have hmul : Measurable (fun pCG : Matrix (Fin (M - s)) (Fin M) ℝ ×
      Matrix (Fin s) (Fin (M - s)) ℝ ↦ -(pCG.2 * (rowOrthoLeft h pCG.1)⁻¹)) :=
    ((measurable_matrix_mul s (M - s) (M - s)).comp (measurable_snd.prodMk hSinv)).neg
  exact measurable_horizStack.comp (hmul.prodMk measurable_const)

private lemma spectralNorm_one_le (s : ℕ) :
    Matrix.spectralNorm (1 : Matrix (Fin s) (Fin s) ℝ) ≤ 1 := by
  rw [Matrix.spectralNorm_le_iff zero_le_one]
  intro x
  have h1 : (1 : Matrix (Fin s) (Fin s) ℝ).toEuclideanLin x = x := by
    ext i
    change ((1 : Matrix (Fin s) (Fin s) ℝ) *ᵥ x.ofLp) i = x.ofLp i
    simp
  rw [h1, one_mul]

/-- Moments of the row-conditioned factor: for `η ∈ (0, 1/2)` and `p > 0`, there exist `M₀ : ℕ`
and `C > 0` such that for all `M ≥ M₀` and `s ∈ centralOverlapSet η M`, `‖S⁻¹‖^p`, `‖G₁ S⁻¹‖^p`,
and `‖K‖^p` are integrable with `𝔼‖S⁻¹‖^p ≤ C M^(-p/2)`, `𝔼‖G₁ S⁻¹‖^p ≤ C`, and `𝔼‖K‖^p ≤ C`. -/
theorem row_conditioned_factor_moments {η p : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2) (hp : 0 < p) :
    ∃ M₀ : ℕ, ∃ C > 0, ∀ M s : ℕ, M₀ ≤ M → s ∈ centralOverlapSet η M →
      let h : M - s ≤ M := Nat.sub_le M s
      let μC := stdGaussianMatrix (M - s) M
      let μG := stdGaussianMatrix s (M - s)
      (Integrable (fun Cmat ↦ Matrix.spectralNorm (rowOrthoLeft h Cmat)⁻¹ ^ p) μC ∧
        ∫ Cmat, Matrix.spectralNorm (rowOrthoLeft h Cmat)⁻¹ ^ p ∂μC ≤
          C * (M : ℝ) ^ (-p / 2)) ∧
      (Integrable
          (fun pCG : Matrix (Fin (M - s)) (Fin M) ℝ × Matrix (Fin s) (Fin (M - s)) ℝ ↦
            Matrix.spectralNorm (pCG.2 * (rowOrthoLeft h pCG.1)⁻¹) ^ p)
          (μC.prod μG) ∧
        ∫ pCG, Matrix.spectralNorm (pCG.2 * (rowOrthoLeft h pCG.1)⁻¹) ^ p ∂(μC.prod μG) ≤ C) ∧
      (Integrable
          (fun pCG : Matrix (Fin (M - s)) (Fin M) ℝ × Matrix (Fin s) (Fin (M - s)) ℝ ↦
            Matrix.spectralNorm (rowCondFactor h pCG.1 pCG.2) ^ p)
          (μC.prod μG) ∧
        ∫ pCG, Matrix.spectralNorm (rowCondFactor h pCG.1 pCG.2) ^ p ∂(μC.prod μG) ≤ C) := by
  obtain ⟨M₀_inv, C₁, hC₁, hinv⟩ := central_inverse_operator_moments hη0 hη1 hp
  obtain ⟨C₂, hC₂, hGbound⟩ := integral_spectralNorm_rpow_stdGaussianMatrix_le hp
  let M₀ : ℕ := max M₀_inv (Nat.ceil (1 / η) + 1)
  let C_prod : ℝ := C₁ * C₂ * (2 : ℝ) ^ p
  let C_K : ℝ := (2 : ℝ) ^ p * (C_prod + 1)
  let C : ℝ := max C₁ (max C_prod C_K)
  have hC : 0 < C := lt_of_lt_of_le hC₁ (le_max_left _ _)
  refine ⟨M₀, C, hC, ?_⟩
  intro M s hM hs_mem
  have hM_inv : M₀_inv ≤ M := le_trans (le_max_left _ _) hM
  have hM1 : (1 / η : ℝ) < (M : ℝ) := by
    have h1 : Nat.ceil (1 / η) + 1 ≤ M := le_trans (le_max_right _ _) hM
    have h2 : 1 / η ≤ (Nat.ceil (1 / η) : ℝ) := Nat.le_ceil _
    have h3 : ((Nat.ceil (1 / η) : ℝ) + 1) ≤ (M : ℝ) := by exact_mod_cast h1
    linarith
  have hηM_gt1 : 1 < η * (M : ℝ) := by
    have := (div_lt_iff₀ hη0).mp hM1
    linarith
  rw [mem_centralOverlapSet] at hs_mem
  have hsM : s ≤ M - 1 := by
    have h1 : (s : ℝ) < (M : ℝ) - 1 := by linarith [hs_mem.2]
    have h2 : s + 1 ≤ M := by
      have : (s : ℝ) + 1 < (M : ℝ) := by linarith
      exact_mod_cast this.le
    omega
  have hM_pos_nat : 1 ≤ M := by
    have : (1 : ℝ) < (M : ℝ) := by nlinarith
    exact_mod_cast this.le
  have hm : 1 ≤ M - s := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos_nat
  let h : M - s ≤ M := Nat.sub_le M s
  let μC := stdGaussianMatrix (M - s) M
  let μG := stdGaussianMatrix s (M - s)
  have hmu_moment := hinv M s hM_inv (mem_centralOverlapSet.mpr hs_mem)
  -- Part 1: ‖S⁻¹‖^p
  have hae_eq : (fun Cmat ↦ (muRect (M := M) (s := s) Cmat) ^ (-p)) =ᵐ[μC]
      fun Cmat ↦ Matrix.spectralNorm (rowOrthoLeft h Cmat)⁻¹ ^ p := by
    filter_upwards [ae_posDef_mul_transpose_stdGaussianMatrix h] with Cmat hpos
    rw [spectralNorm_inv_rowOrthoLeft_eq_inv_muRect hm h hpos,
      Real.inv_rpow (muRect_nonneg Cmat), Real.rpow_neg (muRect_nonneg Cmat)]
  have hS_int : Integrable (fun Cmat ↦ Matrix.spectralNorm (rowOrthoLeft h Cmat)⁻¹ ^ p) μC :=
    hmu_moment.1.congr hae_eq
  have hS_exp₁ : ∫ Cmat, Matrix.spectralNorm (rowOrthoLeft h Cmat)⁻¹ ^ p ∂μC ≤
      C₁ * (M : ℝ) ^ (-p / 2) := by
    rw [← integral_congr_ae hae_eq]
    exact hmu_moment.2
  have hS_exp : ∫ Cmat, Matrix.spectralNorm (rowOrthoLeft h Cmat)⁻¹ ^ p ∂μC ≤
      C * (M : ℝ) ^ (-p / 2) :=
    hS_exp₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hM_pos.le _))
  -- Part 2: ‖G₁ S⁻¹‖^p
  have hG_int : Integrable (fun G₁ : Matrix (Fin s) (Fin (M - s)) ℝ ↦
      Matrix.spectralNorm G₁ ^ p) μG :=
    integrable_spectralNorm_rpow_stdGaussianMatrix s (M - s) hp
  have hprod_int : Integrable
      (fun pCG : Matrix (Fin (M - s)) (Fin M) ℝ × Matrix (Fin s) (Fin (M - s)) ℝ ↦
        Matrix.spectralNorm (rowOrthoLeft h pCG.1)⁻¹ ^ p * Matrix.spectralNorm pCG.2 ^ p)
      (μC.prod μG) :=
    hS_int.mul_prod hG_int
  have hGS_meas : Measurable
      (fun pCG : Matrix (Fin (M - s)) (Fin M) ℝ × Matrix (Fin s) (Fin (M - s)) ℝ ↦
        Matrix.spectralNorm (pCG.2 * (rowOrthoLeft h pCG.1)⁻¹) ^ p) := by
    have hSinv : Measurable (fun pCG : Matrix (Fin (M - s)) (Fin M) ℝ ×
        Matrix (Fin s) (Fin (M - s)) ℝ ↦ (rowOrthoLeft h pCG.1)⁻¹) :=
      (measurable_matrix_inv (M - s)).comp ((measurable_rowOrthoLeft h).comp measurable_fst)
    exact ((continuous_spectralNorm.measurable.comp
      ((measurable_matrix_mul s (M - s) (M - s)).comp
        (measurable_snd.prodMk hSinv))).pow_const p)
  have hGS_le : ∀ pCG : Matrix (Fin (M - s)) (Fin M) ℝ × Matrix (Fin s) (Fin (M - s)) ℝ,
      Matrix.spectralNorm (pCG.2 * (rowOrthoLeft h pCG.1)⁻¹) ^ p ≤
        Matrix.spectralNorm (rowOrthoLeft h pCG.1)⁻¹ ^ p * Matrix.spectralNorm pCG.2 ^ p := by
    intro pCG
    calc Matrix.spectralNorm (pCG.2 * (rowOrthoLeft h pCG.1)⁻¹) ^ p
        ≤ (Matrix.spectralNorm pCG.2 * Matrix.spectralNorm (rowOrthoLeft h pCG.1)⁻¹) ^ p :=
          Real.rpow_le_rpow (Matrix.spectralNorm_nonneg _)
            (Matrix.spectralNorm_mul_le _ _) hp.le
      _ = Matrix.spectralNorm pCG.2 ^ p * Matrix.spectralNorm (rowOrthoLeft h pCG.1)⁻¹ ^ p :=
          Real.mul_rpow (Matrix.spectralNorm_nonneg _) (Matrix.spectralNorm_nonneg _)
      _ = Matrix.spectralNorm (rowOrthoLeft h pCG.1)⁻¹ ^ p * Matrix.spectralNorm pCG.2 ^ p :=
          mul_comm _ _
  have hGS_int : Integrable
      (fun pCG : Matrix (Fin (M - s)) (Fin M) ℝ × Matrix (Fin s) (Fin (M - s)) ℝ ↦
        Matrix.spectralNorm (pCG.2 * (rowOrthoLeft h pCG.1)⁻¹) ^ p)
      (μC.prod μG) := by
    refine hprod_int.mono' hGS_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun pCG ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Matrix.spectralNorm_nonneg _) p)]
    exact hGS_le pCG
  have hG_exp : ∫ G₁, Matrix.spectralNorm G₁ ^ p ∂μG ≤ C₂ * (2 : ℝ) ^ p * (M : ℝ) ^ (p / 2) := by
    have hsum_pos : 1 ≤ s + (M - s) := by omega
    have hGb := hGbound s (M - s) hsum_pos
    have hsqrt_le : Real.sqrt (s : ℝ) + Real.sqrt ((M - s : ℕ) : ℝ) ≤ 2 * Real.sqrt (M : ℝ) := by
      have hs_le : (s : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : s ≤ M)
      have hms_le : ((M - s : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (Nat.sub_le M s)
      linarith [Real.sqrt_le_sqrt hs_le, Real.sqrt_le_sqrt hms_le]
    have hpow_le : (Real.sqrt (s : ℝ) + Real.sqrt ((M - s : ℕ) : ℝ)) ^ p ≤
        (2 : ℝ) ^ p * (M : ℝ) ^ (p / 2) := by
      calc (Real.sqrt (s : ℝ) + Real.sqrt ((M - s : ℕ) : ℝ)) ^ p
          ≤ (2 * Real.sqrt (M : ℝ)) ^ p :=
            Real.rpow_le_rpow (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hsqrt_le hp.le
        _ = (2 : ℝ) ^ p * (Real.sqrt (M : ℝ)) ^ p :=
            Real.mul_rpow (by norm_num) (Real.sqrt_nonneg _)
        _ = (2 : ℝ) ^ p * (M : ℝ) ^ (p / 2) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hM_pos.le]
            congr 2; ring
    calc ∫ G₁, Matrix.spectralNorm G₁ ^ p ∂μG
        ≤ C₂ * (Real.sqrt (s : ℝ) + Real.sqrt ((M - s : ℕ) : ℝ)) ^ p := hGb
      _ ≤ C₂ * ((2 : ℝ) ^ p * (M : ℝ) ^ (p / 2)) :=
          mul_le_mul_of_nonneg_left hpow_le hC₂.le
      _ = C₂ * (2 : ℝ) ^ p * (M : ℝ) ^ (p / 2) := by ring
  have hGS_exp₁ : ∫ pCG, Matrix.spectralNorm (pCG.2 * (rowOrthoLeft h pCG.1)⁻¹) ^ p
      ∂(μC.prod μG) ≤ C_prod := by
    have hle := integral_mono hGS_int hprod_int hGS_le
    have hprod_eq :
        ∫ pCG, Matrix.spectralNorm (rowOrthoLeft h pCG.1)⁻¹ ^ p * Matrix.spectralNorm pCG.2 ^ p
          ∂(μC.prod μG) =
        (∫ Cmat, Matrix.spectralNorm (rowOrthoLeft h Cmat)⁻¹ ^ p ∂μC) *
          (∫ G₁, Matrix.spectralNorm G₁ ^ p ∂μG) :=
      MeasureTheory.integral_prod_mul
        (fun Cmat ↦ Matrix.spectralNorm (rowOrthoLeft h Cmat)⁻¹ ^ p)
        (fun G₁ ↦ Matrix.spectralNorm G₁ ^ p)
    rw [hprod_eq] at hle
    have hS_nn : 0 ≤ ∫ Cmat, Matrix.spectralNorm (rowOrthoLeft h Cmat)⁻¹ ^ p ∂μC :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (Matrix.spectralNorm_nonneg _) p
    have hG_nn : 0 ≤ ∫ G₁, Matrix.spectralNorm G₁ ^ p ∂μG :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (Matrix.spectralNorm_nonneg _) p
    calc ∫ pCG, Matrix.spectralNorm (pCG.2 * (rowOrthoLeft h pCG.1)⁻¹) ^ p ∂(μC.prod μG)
        ≤ (∫ Cmat, Matrix.spectralNorm (rowOrthoLeft h Cmat)⁻¹ ^ p ∂μC) *
            (∫ G₁, Matrix.spectralNorm G₁ ^ p ∂μG) := hle
      _ ≤ (C₁ * (M : ℝ) ^ (-p / 2)) * (C₂ * (2 : ℝ) ^ p * (M : ℝ) ^ (p / 2)) :=
          mul_le_mul hS_exp₁ hG_exp hG_nn (by positivity)
      _ = C_prod * ((M : ℝ) ^ (-p / 2) * (M : ℝ) ^ (p / 2)) := by dsimp [C_prod]; ring
      _ = C_prod := by
          rw [← Real.rpow_add hM_pos]
          have : -p / 2 + p / 2 = 0 := by ring
          rw [this, Real.rpow_zero, mul_one]
  have hGS_exp : ∫ pCG, Matrix.spectralNorm (pCG.2 * (rowOrthoLeft h pCG.1)⁻¹) ^ p
      ∂(μC.prod μG) ≤ C :=
    hGS_exp₁.trans (le_trans (le_max_left _ _) (le_max_right _ _))
  -- Part 3: ‖K‖^p
  have hK_meas : Measurable
      (fun pCG : Matrix (Fin (M - s)) (Fin M) ℝ × Matrix (Fin s) (Fin (M - s)) ℝ ↦
        Matrix.spectralNorm (rowCondFactor h pCG.1 pCG.2) ^ p) :=
    (continuous_spectralNorm.measurable.comp (measurable_rowCondFactor h)).pow_const p
  have hK_le : ∀ pCG : Matrix (Fin (M - s)) (Fin M) ℝ × Matrix (Fin s) (Fin (M - s)) ℝ,
      Matrix.spectralNorm (rowCondFactor h pCG.1 pCG.2) ^ p ≤
        (2 : ℝ) ^ p * (Matrix.spectralNorm (pCG.2 * (rowOrthoLeft h pCG.1)⁻¹) ^ p + 1) := by
    intro pCG
    let a : ℝ := Matrix.spectralNorm (pCG.2 * (rowOrthoLeft h pCG.1)⁻¹)
    have ha : 0 ≤ a := Matrix.spectralNorm_nonneg _
    have hnorm : Matrix.spectralNorm (rowCondFactor h pCG.1 pCG.2) ≤ 2 * max a 1 := by
      have h1 : Matrix.spectralNorm (rowCondFactor h pCG.1 pCG.2) ≤ a + 1 := by
        rw [rowCondFactor_def]
        calc Matrix.spectralNorm
              (horizStack (-(pCG.2 * (rowOrthoLeft h pCG.1)⁻¹)) (1 : Matrix (Fin s) (Fin s) ℝ))
            ≤ Matrix.spectralNorm (-(pCG.2 * (rowOrthoLeft h pCG.1)⁻¹)) +
                Matrix.spectralNorm (1 : Matrix (Fin s) (Fin s) ℝ) :=
              spectralNorm_horizStack_le _ _
          _ ≤ a + 1 := by
              rw [Matrix.spectralNorm_neg]
              linarith [spectralNorm_one_le s]
      linarith [le_max_left a 1, le_max_right a 1]
    calc Matrix.spectralNorm (rowCondFactor h pCG.1 pCG.2) ^ p
        ≤ (2 * max a 1) ^ p := Real.rpow_le_rpow (Matrix.spectralNorm_nonneg _) hnorm hp.le
      _ = (2 : ℝ) ^ p * (max a 1) ^ p :=
          Real.mul_rpow (by norm_num) (le_trans zero_le_one (le_max_right a 1))
      _ ≤ (2 : ℝ) ^ p * (a ^ p + 1) := by
          gcongr
          rcases le_total a 1 with hle | hle
          · rw [max_eq_right hle, Real.one_rpow]
            linarith [Real.rpow_nonneg ha p]
          · rw [max_eq_left hle]
            linarith
  have hdom_int : Integrable
      (fun pCG : Matrix (Fin (M - s)) (Fin M) ℝ × Matrix (Fin s) (Fin (M - s)) ℝ ↦
        (2 : ℝ) ^ p * (Matrix.spectralNorm (pCG.2 * (rowOrthoLeft h pCG.1)⁻¹) ^ p + 1))
      (μC.prod μG) :=
    (hGS_int.add (integrable_const (1 : ℝ))).const_mul ((2 : ℝ) ^ p)
  have hK_int : Integrable
      (fun pCG : Matrix (Fin (M - s)) (Fin M) ℝ × Matrix (Fin s) (Fin (M - s)) ℝ ↦
        Matrix.spectralNorm (rowCondFactor h pCG.1 pCG.2) ^ p)
      (μC.prod μG) := by
    refine hdom_int.mono' hK_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun pCG ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Matrix.spectralNorm_nonneg _) p)]
    exact hK_le pCG
  have hK_exp : ∫ pCG, Matrix.spectralNorm (rowCondFactor h pCG.1 pCG.2) ^ p ∂(μC.prod μG) ≤ C := by
    have hle := integral_mono hK_int hdom_int hK_le
    rw [integral_const_mul, integral_add hGS_int (integrable_const (1 : ℝ)), integral_const] at hle
    have hprob : (μC.prod μG).real Set.univ = 1 := by simp [Measure.real_def]
    rw [hprob, smul_eq_mul, mul_one] at hle
    have hCK : (2 : ℝ) ^ p *
        (∫ pCG, Matrix.spectralNorm (pCG.2 * (rowOrthoLeft h pCG.1)⁻¹) ^ p ∂(μC.prod μG) + 1) ≤
          C_K := by
      dsimp [C_K]
      gcongr
    exact hle.trans (hCK.trans (le_trans (le_max_right _ _) (le_max_right _ _)))
  exact ⟨⟨hS_int, hS_exp⟩, ⟨hGS_int, hGS_exp⟩, ⟨hK_int, hK_exp⟩⟩

end RowConditionedFactor

/-! ### 5. Truncated Inverse Moments -/

section TruncatedInverseMoments

private lemma lintegral_min_one_div_sq_le {M s : ℕ} (hs : 1 ≤ s) (hsM : s ≤ M - 1)
    {C₀ c a : ℝ} (hC₀ : 0 < C₀) (hc : 0 < c)
    (htail : ∀ u : ℝ, 0 < u → u ≤ c →
      (stdGaussianMatrix (M - s) M).real
          {Cmat | muRect (M := M) (s := s) Cmat ≤ u * ((s : ℝ) / Real.sqrt (M : ℝ))} ≤
        (C₀ * u) ^ (s + 1))
    (ha : 0 < a) (hab_le : a * Real.sqrt (M : ℝ) / (s : ℝ) ≤ c) :
    ∫ Cmat, min 1 (a ^ 2 / (muRect (M := M) (s := s) Cmat) ^ 2) ∂(stdGaussianMatrix (M - s) M) ≤
      (a * Real.sqrt (M : ℝ) / (s : ℝ) / c) ^ 2 +
        (C₀ * (a * Real.sqrt (M : ℝ) / (s : ℝ))) ^ (s + 1) *
          ∫ t in ((a * Real.sqrt (M : ℝ) / (s : ℝ) / c) ^ 2)..(1 : ℝ),
            t ^ (-(((s : ℝ) + 1) / 2)) := by
  set μ := stdGaussianMatrix (M - s) M
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hsqrt_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hM_pos
  set b : ℝ := a * Real.sqrt (M : ℝ) / (s : ℝ)
  have hb_pos : 0 < b := by positivity
  set t₀ : ℝ := (b / c) ^ 2
  have ht₀_pos : 0 < t₀ := sq_pos_of_pos (div_pos hb_pos hc)
  have ht₀_le1 : t₀ ≤ 1 := by
    have : b / c ≤ 1 := (div_le_one hc).mpr hab_le
    nlinarith [div_nonneg hb_pos.le hc.le]
  let f : Matrix (Fin (M - s)) (Fin M) ℝ → ℝ :=
    fun Cmat ↦ min 1 (a ^ 2 / (muRect (M := M) (s := s) Cmat) ^ 2)
  have hf_nn : ∀ Cmat, 0 ≤ f Cmat := fun Cmat ↦ le_min zero_le_one (by positivity)
  have hf_le1 : ∀ Cmat, f Cmat ≤ 1 := fun Cmat ↦ min_le_left _ _
  have hf_meas : Measurable f :=
    measurable_const.min (measurable_const.div ((measurable_muRect M s).pow_const 2))
  have hf_int : Integrable f μ := by
    refine (integrable_const (1 : ℝ)).mono' hf_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun Cmat ↦ ?_)
    rw [Real.norm_of_nonneg (hf_nn Cmat)]
    exact hf_le1 Cmat
  have hIoi_eq : ∫⁻ t in Set.Ioi (0 : ℝ), μ {Cmat | t ≤ f Cmat} =
      ∫⁻ t in Set.Ioc (0 : ℝ) 1, μ {Cmat | t ≤ f Cmat} := by
    have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) := by
      ext t
      simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro ht
        rcases le_or_gt t 1 with h | h
        · exact Or.inl ⟨ht, h⟩
        · exact Or.inr h
      · rintro (⟨ht, _⟩ | ht)
        · exact ht
        · linarith
    rw [hsplit, lintegral_union measurableSet_Ioi Set.Ioc_disjoint_Ioi_same]
    have hzero : ∫⁻ t in Set.Ioi (1 : ℝ), μ {Cmat | t ≤ f Cmat} = 0 := by
      rw [setLIntegral_eq_zero_iff' measurableSet_Ioi (by
        have hanti : Antitone (fun t : ℝ ↦ μ {Cmat | t ≤ f Cmat}) :=
          fun t₁ t₂ hle ↦ measure_mono fun Cmat hC ↦ hle.trans hC
        exact hanti.measurable.aemeasurable)]
      refine Filter.Eventually.of_forall fun t ht ↦ ?_
      have hempty : {Cmat | t ≤ f Cmat} = ∅ := by
        ext Cmat
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        exact lt_of_le_of_lt (hf_le1 Cmat) ht
      rw [hempty, measure_empty]
    rw [hzero, add_zero]
  have hsplit2 : Set.Ioc (0 : ℝ) 1 = Set.Ioc (0 : ℝ) t₀ ∪ Set.Ioc t₀ 1 :=
    (Set.Ioc_union_Ioc_eq_Ioc ht₀_pos.le ht₀_le1).symm
  have hpart1 : ∫⁻ t in Set.Ioc (0 : ℝ) t₀, μ {Cmat | t ≤ f Cmat} ≤ ENNReal.ofReal t₀ := by
    calc ∫⁻ t in Set.Ioc (0 : ℝ) t₀, μ {Cmat | t ≤ f Cmat}
        ≤ ∫⁻ _ in Set.Ioc (0 : ℝ) t₀, (1 : ℝ≥0∞) :=
          setLIntegral_mono_ae' measurableSet_Ioc
            (Filter.Eventually.of_forall fun _ _ ↦ prob_le_one)
      _ = volume (Set.Ioc (0 : ℝ) t₀) := by simp
      _ = ENNReal.ofReal t₀ := by rw [Real.volume_Ioc, sub_zero]
  have hpart2 : ∫⁻ t in Set.Ioc t₀ 1, μ {Cmat | t ≤ f Cmat} ≤
      ENNReal.ofReal ((C₀ * b) ^ (s + 1) *
        ∫ t in t₀..(1 : ℝ), t ^ (-(((s : ℝ) + 1) / 2))) := by
    have hmono : ∫⁻ t in Set.Ioc t₀ 1, μ {Cmat | t ≤ f Cmat} ≤
        ∫⁻ t in Set.Ioc t₀ 1, ENNReal.ofReal ((C₀ * b) ^ (s + 1) * t ^ (-(((s : ℝ) + 1) / 2))) := by
      refine setLIntegral_mono_ae' measurableSet_Ioc (Filter.Eventually.of_forall fun t ht ↦ ?_)
      have ht_pos : 0 < t := ht₀_pos.trans ht.1
      have hsqt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
      let u : ℝ := b / Real.sqrt t
      have hu_pos : 0 < u := div_pos hb_pos hsqt_pos
      have hu_le : u ≤ c := by
        have hsq : b / c ≤ Real.sqrt t := by
          rw [← Real.sqrt_sq (div_nonneg hb_pos.le hc.le)]
          exact Real.sqrt_le_sqrt ht.1.le
        dsimp [u]
        rw [div_le_iff₀ hsqt_pos]
        have := (div_le_iff₀ hc).mp hsq
        linarith
      have hsub : {Cmat | t ≤ f Cmat} ⊆
          {Cmat | muRect (M := M) (s := s) Cmat ≤ u * ((s : ℝ) / Real.sqrt (M : ℝ))} := by
        intro Cmat hCmat
        have hle_div : t ≤ a ^ 2 / (muRect (M := M) (s := s) Cmat) ^ 2 :=
          le_trans hCmat (min_le_right _ _)
        have hμ_pos : 0 < muRect (M := M) (s := s) Cmat := by
          by_contra hle
          have h0 : muRect (M := M) (s := s) Cmat = 0 :=
            le_antisymm (not_lt.mp hle) (muRect_nonneg Cmat)
          rw [h0, zero_pow two_ne_zero, div_zero] at hle_div
          linarith
        have hsq_le : (muRect (M := M) (s := s) Cmat) ^ 2 ≤ (a / Real.sqrt t) ^ 2 := by
          rw [div_pow, Real.sq_sqrt ht_pos.le, le_div_iff₀ ht_pos]
          have := (le_div_iff₀ (sq_pos_of_pos hμ_pos)).mp hle_div
          linarith
        have hμ_le : muRect (M := M) (s := s) Cmat ≤ a / Real.sqrt t :=
          (sq_le_sq₀ (muRect_nonneg Cmat) (div_nonneg ha.le hsqt_pos.le)).mp hsq_le
        refine hμ_le.trans_eq ?_
        dsimp [u, b]
        field_simp [hs_pos.ne', hsqrt_pos.ne', hsqt_pos.ne']
      have hmeas_le : μ.real {Cmat | t ≤ f Cmat} ≤ (C₀ * u) ^ (s + 1) :=
        (measureReal_mono hsub).trans (htail u hu_pos hu_le)
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
      refine ENNReal.ofReal_le_ofReal (hmeas_le.trans_eq ?_)
      dsimp [u]
      rw [← mul_div_assoc, div_pow, div_eq_mul_inv, Real.sqrt_eq_rpow,
        ← Real.rpow_natCast (t ^ (1 / 2 : ℝ)) (s + 1),
        ← Real.rpow_mul ht_pos.le, ← Real.rpow_neg ht_pos.le]
      congr 2
      push_cast
      ring
    have hint_t : IntegrableOn (fun t : ℝ ↦ (C₀ * b) ^ (s + 1) * t ^ (-(((s : ℝ) + 1) / 2)))
        (Set.Ioc t₀ 1) volume := by
      have hcont : ContinuousOn (fun t : ℝ ↦ (C₀ * b) ^ (s + 1) * t ^ (-(((s : ℝ) + 1) / 2)))
          (Set.Icc t₀ 1) :=
        continuousOn_const.mul (continuousOn_id.rpow_const fun t ht ↦
          Or.inl (ne_of_gt (lt_of_lt_of_le ht₀_pos ht.1)))
      exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    refine hmono.trans_eq ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hint_t
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
        mul_nonneg (by positivity) (Real.rpow_nonneg (ht₀_pos.trans ht.1).le _)),
      ← intervalIntegral.integral_of_le ht₀_le1, intervalIntegral.integral_const_mul]
  have hlin : ∫⁻ Cmat, ENNReal.ofReal (f Cmat) ∂μ ≤
      ENNReal.ofReal (t₀ + (C₀ * b) ^ (s + 1) *
        ∫ t in t₀..(1 : ℝ), t ^ (-(((s : ℝ) + 1) / 2))) := by
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) t₀) (Set.Ioc t₀ 1) :=
      Set.disjoint_left.mpr fun t h1 h2 ↦ not_le.mpr h2.1 h1.2
    rw [MeasureTheory.lintegral_eq_lintegral_meas_le μ (Filter.Eventually.of_forall hf_nn)
        hf_meas.aemeasurable,
      hIoi_eq, hsplit2, lintegral_union measurableSet_Ioc hdisj]
    have hint_nn : 0 ≤ (C₀ * b) ^ (s + 1) * ∫ t in t₀..(1 : ℝ), t ^ (-(((s : ℝ) + 1) / 2)) :=
      mul_nonneg (by positivity) (intervalIntegral.integral_nonneg ht₀_le1 fun t ht ↦
        Real.rpow_nonneg (le_trans ht₀_pos.le ht.1) _)
    calc (∫⁻ t in Set.Ioc (0 : ℝ) t₀, μ {Cmat | t ≤ f Cmat}) +
            (∫⁻ t in Set.Ioc t₀ 1, μ {Cmat | t ≤ f Cmat})
        ≤ ENNReal.ofReal t₀ +
            ENNReal.ofReal ((C₀ * b) ^ (s + 1) *
              ∫ t in t₀..(1 : ℝ), t ^ (-(((s : ℝ) + 1) / 2))) := add_le_add hpart1 hpart2
      _ = ENNReal.ofReal (t₀ + (C₀ * b) ^ (s + 1) *
            ∫ t in t₀..(1 : ℝ), t ^ (-(((s : ℝ) + 1) / 2))) :=
          (ENNReal.ofReal_add ht₀_pos.le hint_nn).symm
  rw [← ofReal_integral_eq_lintegral_ofReal hf_int (Filter.Eventually.of_forall hf_nn)] at hlin
  have hrhs_nn : 0 ≤ t₀ + (C₀ * b) ^ (s + 1) *
      ∫ t in t₀..(1 : ℝ), t ^ (-(((s : ℝ) + 1) / 2)) :=
    add_nonneg ht₀_pos.le (mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg ht₀_le1 fun t ht ↦
        Real.rpow_nonneg (le_trans ht₀_pos.le ht.1) _))
  exact (ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp hlin

/-- Truncated inverse second-moment bounds for `μ_s(C)`: for `2 ≤ s ≤ M - 1` and
`0 < a ≤ c * s / √M`, `𝔼 min(1, a² / μ_s(C)²) ≤ C * a² * M / s²`; and at the endpoint `s = 1`
for `0 < a ≤ c / √M`, `𝔼 min(1, a² / μ_1(C)²) ≤ C * a² * M * log(e / (a √M))`. -/
theorem truncated_inverse_moment :
    ∃ C > 0, ∃ c > 0,
      (∀ M s : ℕ, 2 ≤ s → s ≤ M - 1 → ∀ a : ℝ, 0 < a →
          a ≤ c * ((s : ℝ) / Real.sqrt (M : ℝ)) →
        ∫ Cmat, min 1 (a ^ 2 / (muRect (M := M) (s := s) Cmat) ^ 2)
            ∂(stdGaussianMatrix (M - s) M) ≤
          C * a ^ 2 * ((M : ℝ) / (s : ℝ) ^ 2)) ∧
      (∀ M : ℕ, 2 ≤ M → ∀ a : ℝ, 0 < a → a ≤ c / Real.sqrt (M : ℝ) →
        ∫ Cmat, min 1 (a ^ 2 / (muRect (M := M) (s := 1) Cmat) ^ 2)
            ∂(stdGaussianMatrix (M - 1) M) ≤
          C * a ^ 2 * (M : ℝ) * Real.log (Real.exp 1 / (a * Real.sqrt (M : ℝ)))) := by
  obtain ⟨C₀, hC₀, c₀, hc₀, htail⟩ := rectangular_gaussian_hard_edge
  let c : ℝ := min c₀ (min (1 / (2 * C₀)) 1)
  have hc_pos : 0 < c := lt_min hc₀ (lt_min (by positivity) zero_lt_one)
  have hc_le_c₀ : c ≤ c₀ := min_le_left _ _
  have hc_le_half : c ≤ 1 / (2 * C₀) := le_trans (min_le_right _ _) (min_le_left _ _)
  have hc_le_one : c ≤ 1 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hCc : C₀ * c ≤ 1 / 2 := by
    calc C₀ * c ≤ C₀ * (1 / (2 * C₀)) := mul_le_mul_of_nonneg_left hc_le_half hC₀.le
      _ = 1 / 2 := by field_simp [hC₀.ne']
  let C : ℝ := 1 / c ^ 2 + 2 * C₀ ^ 2
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, c, hc_pos, ?_, ?_⟩
  · intro M s hs hsM a ha ha_le
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 1 ≤ s)
    have hs2 : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    have hsqrt_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hM_pos
    set b : ℝ := a * Real.sqrt (M : ℝ) / (s : ℝ)
    have hb_pos : 0 < b := by positivity
    have hb_le : b ≤ c := by
      dsimp [b]
      rw [div_le_iff₀ hs_pos]
      have := (le_div_iff₀ hsqrt_pos).mp (by
        calc a ≤ c * ((s : ℝ) / Real.sqrt (M : ℝ)) := ha_le
          _ = c * (s : ℝ) / Real.sqrt (M : ℝ) := by ring)
      linarith
    have hbase := lintegral_min_one_div_sq_le (by omega) hsM hC₀ hc_pos
      (fun u hu hu_le ↦ htail M s (by omega) hsM u hu (hu_le.trans hc_le_c₀)) ha hb_le
    set t₀ : ℝ := (b / c) ^ 2
    have ht₀_pos : 0 < t₀ := sq_pos_of_pos (div_pos hb_pos hc_pos)
    have hr_ne : -(((s : ℝ) + 1) / 2) ≠ -1 := by linarith
    have hint_val : ∫ t in t₀..(1 : ℝ), t ^ (-(((s : ℝ) + 1) / 2)) =
        (t₀ ^ (-(((s : ℝ) - 1) / 2)) - 1) / (((s : ℝ) - 1) / 2) := by
      rw [integral_rpow (Or.inr ⟨hr_ne, fun h0 ↦ by
        rw [Set.uIcc_of_le (by
          have : b / c ≤ 1 := (div_le_one hc_pos).mpr hb_le
          nlinarith [div_nonneg hb_pos.le hc_pos.le] : t₀ ≤ 1)] at h0
        linarith [h0.1]⟩)]
      have h1 : -(((s : ℝ) + 1) / 2) + 1 = -(((s : ℝ) - 1) / 2) := by ring
      have hne1 : -(((s : ℝ) - 1) / 2) ≠ 0 := by linarith
      have hne2 : ((s : ℝ) - 1) / 2 ≠ 0 := by linarith
      rw [h1, Real.one_rpow]
      field_simp [hne1, hne2]
      ring
    have ht₀_pow : t₀ ^ (-(((s : ℝ) - 1) / 2)) = (c / b) ^ (s - 1) := by
      dsimp [t₀]
      rw [show ((b / c) ^ 2) = (b / c) ^ (2 : ℝ) by norm_cast,
        ← Real.rpow_mul (div_nonneg hb_pos.le hc_pos.le)]
      have hexp : (2 : ℝ) * -(((s : ℝ) - 1) / 2) = -(((s - 1 : ℕ) : ℝ)) := by
        rw [Nat.cast_sub (by omega : 1 ≤ s)]; push_cast; ring
      rw [hexp, Real.rpow_neg (div_nonneg hb_pos.le hc_pos.le), Real.rpow_natCast,
        ← inv_pow, inv_div]
    have hterm2 : (C₀ * b) ^ (s + 1) * ∫ t in t₀..(1 : ℝ), t ^ (-(((s : ℝ) + 1) / 2)) ≤
        2 * C₀ ^ 2 * b ^ 2 := by
      rw [hint_val, ht₀_pow]
      have hs1_pos : 0 < ((s : ℝ) - 1) / 2 := by linarith
      have hnum : (c / b) ^ (s - 1) - 1 ≤ (c / b) ^ (s - 1) := by linarith
      have hpow_alg : (C₀ * b) ^ (s + 1) * (c / b) ^ (s - 1) =
          C₀ ^ 2 * b ^ 2 * (C₀ * c) ^ (s - 1) := by
        have hsplit : s + 1 = 2 + (s - 1) := by omega
        rw [hsplit, pow_add, mul_assoc, ← mul_pow]
        have hsimp : C₀ * b * (c / b) = C₀ * c := by field_simp [hb_pos.ne']
        rw [hsimp, mul_pow]
      have hhalf_pow : (C₀ * c) ^ (s - 1) ≤ 1 :=
        pow_le_one₀ (by positivity) (by linarith)
      have hdiv2 : 1 / (((s : ℝ) - 1) / 2) ≤ 2 := by
        rw [div_le_iff₀ hs1_pos]; linarith
      calc (C₀ * b) ^ (s + 1) * (((c / b) ^ (s - 1) - 1) / (((s : ℝ) - 1) / 2))
          ≤ (C₀ * b) ^ (s + 1) * ((c / b) ^ (s - 1) / (((s : ℝ) - 1) / 2)) := by gcongr
        _ = (C₀ * b) ^ (s + 1) * (c / b) ^ (s - 1) * (1 / (((s : ℝ) - 1) / 2)) := by ring
        _ = C₀ ^ 2 * b ^ 2 * (C₀ * c) ^ (s - 1) * (1 / (((s : ℝ) - 1) / 2)) := by rw [hpow_alg]
        _ ≤ C₀ ^ 2 * b ^ 2 * 1 * 2 := by gcongr
        _ = 2 * C₀ ^ 2 * b ^ 2 := by ring
    have hb2 : b ^ 2 = a ^ 2 * ((M : ℝ) / (s : ℝ) ^ 2) := by
      dsimp [b]
      rw [div_pow, mul_pow, Real.sq_sqrt hM_pos.le]
      ring
    calc ∫ Cmat, min 1 (a ^ 2 / (muRect (M := M) (s := s) Cmat) ^ 2)
            ∂(stdGaussianMatrix (M - s) M)
        ≤ t₀ + (C₀ * b) ^ (s + 1) * ∫ t in t₀..(1 : ℝ), t ^ (-(((s : ℝ) + 1) / 2)) := hbase
      _ ≤ (1 / c ^ 2) * b ^ 2 + 2 * C₀ ^ 2 * b ^ 2 := by
          have ht₀_eq : t₀ = (1 / c ^ 2) * b ^ 2 := by dsimp [t₀]; ring
          linarith
      _ = C * b ^ 2 := by dsimp [C]; ring
      _ = C * a ^ 2 * ((M : ℝ) / (s : ℝ) ^ 2) := by rw [hb2]; ring
  · intro M hM a ha ha_le
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
    have hsqrt_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hM_pos
    set b : ℝ := a * Real.sqrt (M : ℝ)
    have hb_pos : 0 < b := by positivity
    have hb_le : b ≤ c := (le_div_iff₀ hsqrt_pos).mp ha_le
    have hb_eq : a * Real.sqrt (M : ℝ) / ((1 : ℕ) : ℝ) = b := by simp [b]
    have hbase := lintegral_min_one_div_sq_le (s := 1) le_rfl (by omega) hC₀ hc_pos
      (fun u hu hu_le ↦ htail M 1 le_rfl (by omega) u hu (hu_le.trans hc_le_c₀)) ha
      (by simpa [hb_eq] using hb_le)
    rw [hb_eq] at hbase
    set t₀ : ℝ := (b / c) ^ 2
    have ht₀_pos : 0 < t₀ := sq_pos_of_pos (div_pos hb_pos hc_pos)
    have ht₀_le1 : t₀ ≤ 1 := by
      have : b / c ≤ 1 := (div_le_one hc_pos).mpr hb_le
      nlinarith [div_nonneg hb_pos.le hc_pos.le]
    have hint_val : ∫ t in t₀..(1 : ℝ), t ^ (-((((1 : ℕ) : ℝ) + 1) / 2)) =
        2 * Real.log (c / b) := by
      have hexp : -((((1 : ℕ) : ℝ) + 1) / 2) = -1 := by norm_num
      rw [hexp]
      have hfun : (fun t : ℝ ↦ t ^ (-1 : ℝ)) = fun t ↦ t⁻¹ := by
        funext t; exact Real.rpow_neg_one t
      rw [hfun, integral_inv_of_pos ht₀_pos zero_lt_one, one_div]
      dsimp [t₀]
      rw [← inv_pow, inv_div, Real.log_pow]
      ring
    have hlog_ge1 : 1 ≤ Real.log (Real.exp 1 / b) := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (Real.exp 1 / b) := by
            refine Real.log_le_log (Real.exp_pos 1) ?_
            rw [le_div_iff₀ hb_pos]
            have hb1 : b ≤ 1 := hb_le.trans hc_le_one
            nlinarith [Real.exp_pos 1]
    have hlog_le : Real.log (c / b) ≤ Real.log (Real.exp 1 / b) := by
      refine Real.log_le_log (div_pos hc_pos hb_pos) ?_
      refine div_le_div_of_nonneg_right ?_ hb_pos.le
      linarith [Real.add_one_le_exp (1 : ℝ)]
    have hb2 : b ^ 2 = a ^ 2 * (M : ℝ) := by
      dsimp [b]
      rw [mul_pow, Real.sq_sqrt hM_pos.le]
    calc ∫ Cmat, min 1 (a ^ 2 / (muRect (M := M) (s := 1) Cmat) ^ 2)
            ∂(stdGaussianMatrix (M - 1) M)
        ≤ t₀ + (C₀ * b) ^ (1 + 1) * (2 * Real.log (c / b)) := by
          rw [hint_val] at hbase; exact hbase
      _ = (1 / c ^ 2) * b ^ 2 * 1 + 2 * C₀ ^ 2 * b ^ 2 * Real.log (c / b) := by
          dsimp [t₀]; ring
      _ ≤ (1 / c ^ 2) * b ^ 2 * Real.log (Real.exp 1 / b) +
            2 * C₀ ^ 2 * b ^ 2 * Real.log (Real.exp 1 / b) := by gcongr
      _ = C * b ^ 2 * Real.log (Real.exp 1 / b) := by dsimp [C]; ring
      _ = C * a ^ 2 * (M : ℝ) * Real.log (Real.exp 1 / (a * Real.sqrt (M : ℝ))) := by
          rw [hb2]; ring

end TruncatedInverseMoments

end Papers.arxiv_2609_28198
