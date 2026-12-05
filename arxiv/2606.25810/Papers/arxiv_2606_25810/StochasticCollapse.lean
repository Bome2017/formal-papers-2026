module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jokubas Petkevicius, "Spectral Collapse
   Under Geometric Alignment of Extreme Events", arXiv:2606.25810,
   https://arxiv.org/abs/2606.25810v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_25810.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Stochastic Spectral Collapse Under Geometric Alignment

This module formalizes the non-asymptotic stability estimates, stochastic spectral collapse in
probability and almost surely, spectral weight collapse, and pathwise jump-diffusion
specializations from Section 7 of J. Petkevicius, *"Spectral Collapse Under Geometric Alignment
of Extreme Events"* (`arXiv:2606.25810v1`).

## Main declarations

- **Jump-count helpers**: `maxJumpMagnitude`, `maxJumpMagnitude_def`,
  `maxJumpMagnitude_le_of_forall_le`, `rangeJumpMatrix`, `rangeJumpMatrix_def`,
  `rangeJumpMatrix_apply`, `rangeJumpMatrix_eq_jumpMatrix`, `posSemidef_rangeJumpMatrix`,
  `trace_rangeJumpMatrix`.
- **Non-asymptotic quantitative stability**: `nonasymptotic_spectral_collapse_bounds`.
- **Stochastic spectral collapse (in probability and almost surely)**:
  `stochastic_spectral_collapse_in_prob`, `stochastic_spectral_collapse_ae`.
- **Spectral weight collapse**: `matrixSpectralWeight_le_exp_sub_one_sub`,
  `weight_collapse_in_prob`, `weight_collapse_ae`.
- **Jump-diffusion specialization**: `jumpDiffusion_spectral_collapse_in_prob`,
  `jumpDiffusion_spectral_collapse_ae`.

## Source correspondence

- Section 7.1–7.2 (Stochastic Setup and Assumptions): `maxJumpMagnitude`, `rangeJumpMatrix`,
  and their positivity, trace, and jump-matrix bridge lemmas.
- Section 7.3 (Main Stochastic Theorem, in probability and almost surely):
  `nonasymptotic_spectral_collapse_bounds`, `stochastic_spectral_collapse_in_prob`, and
  `stochastic_spectral_collapse_ae`.
- Section 7.3 (Weight Collapse Corollary): `matrixSpectralWeight_le_exp_sub_one_sub`,
  `weight_collapse_in_prob`, and `weight_collapse_ae`.
- Section 7.1 & 7.3 (Pathwise Jump-Diffusion Specialization):
  `jumpDiffusion_spectral_collapse_in_prob` and `jumpDiffusion_spectral_collapse_ae`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_25810

open scoped Matrix NNReal Topology InnerProductSpace Matrix.Norms.L2Operator

/-! ### 1. Jump-Count Helpers -/

section JumpCountHelpers

/-- Maximum jump magnitude among the first `m` jumps `θ 0, ..., θ (m - 1)` (truncated below at
`0`). -/
def maxJumpMagnitude (m : ℕ) (θ : ℕ → ℝ) : ℝ :=
  (Finset.range m).fold max 0 θ

/-- Definitional formula for `maxJumpMagnitude`. -/
theorem maxJumpMagnitude_def (m : ℕ) (θ : ℕ → ℝ) :
    maxJumpMagnitude m θ = (Finset.range m).fold max 0 θ :=
  rfl

/-- If `0 ≤ C` and `θ k ≤ C` for all `k < m`, then `maxJumpMagnitude m θ ≤ C`. -/
theorem maxJumpMagnitude_le_of_forall_le {m : ℕ} {θ : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ k < m, θ k ≤ C) :
    maxJumpMagnitude m θ ≤ C := by
  rw [maxJumpMagnitude_def, Finset.fold_max_le]
  exact ⟨hC, fun k hk ↦ h k (Finset.mem_range.mp hk)⟩

/-- Jump matrix `∑ k ∈ Finset.range m, θ k • vecMulVec (v k) (v k)` indexed over `ℕ`. -/
def rangeJumpMatrix {d : ℕ} (m : ℕ) (θ : ℕ → ℝ) (v : ℕ → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  ∑ k ∈ Finset.range m, θ k • Matrix.vecMulVec (v k).ofLp (v k).ofLp

/-- Definitional formula for `rangeJumpMatrix`. -/
theorem rangeJumpMatrix_def {d : ℕ} (m : ℕ) (θ : ℕ → ℝ) (v : ℕ → EuclideanSpace ℝ (Fin d)) :
    rangeJumpMatrix m θ v =
      ∑ k ∈ Finset.range m, θ k • Matrix.vecMulVec (v k).ofLp (v k).ofLp :=
  rfl

/-- Entrywise evaluation of `rangeJumpMatrix`. -/
@[simp, grind =]
theorem rangeJumpMatrix_apply {d : ℕ} (m : ℕ) (θ : ℕ → ℝ)
    (v : ℕ → EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    rangeJumpMatrix m θ v i j = ∑ k ∈ Finset.range m, θ k * v k i * v k j := by
  simp [rangeJumpMatrix, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, mul_assoc]

/-- Rewrites `rangeJumpMatrix m θ v` as a `jumpMatrix` indexed by `Fin m`. -/
theorem rangeJumpMatrix_eq_jumpMatrix {d : ℕ} (m : ℕ) (θ : ℕ → ℝ)
    (v : ℕ → EuclideanSpace ℝ (Fin d)) :
    rangeJumpMatrix m θ v = jumpMatrix m (fun k : Fin m ↦ θ k.1) (fun k : Fin m ↦ v k.1) := by
  rw [rangeJumpMatrix_def, jumpMatrix_def, ← Fin.sum_univ_eq_sum_range]

/-- When `θ k ≥ 0` for all `k < m`, `rangeJumpMatrix m θ v` is positive semidefinite. -/
theorem posSemidef_rangeJumpMatrix {d : ℕ} {m : ℕ} {θ : ℕ → ℝ}
    (hθ : ∀ k < m, 0 ≤ θ k) (v : ℕ → EuclideanSpace ℝ (Fin d)) :
    (rangeJumpMatrix m θ v).PosSemidef := by
  rw [rangeJumpMatrix_eq_jumpMatrix]
  exact posSemidef_jumpMatrix (fun k ↦ hθ k.1 k.2) _

/-- When `‖v k‖ = 1` for all `k < m`, the trace of `rangeJumpMatrix m θ v` equals
`∑ k ∈ Finset.range m, θ k`. -/
theorem trace_rangeJumpMatrix {d : ℕ} (m : ℕ) (θ : ℕ → ℝ)
    {v : ℕ → EuclideanSpace ℝ (Fin d)} (hv : ∀ k < m, ‖v k‖ = 1) :
    (rangeJumpMatrix m θ v).trace = ∑ k ∈ Finset.range m, θ k := by
  rw [rangeJumpMatrix_eq_jumpMatrix, trace_jumpMatrix _ (fun k ↦ hv k.1 k.2),
    Fin.sum_univ_eq_sum_range]

end JumpCountHelpers

/-! ### 2. Non-Asymptotic Quantitative Stability Lemma -/

section NonAsymptoticStability

private lemma matrixSpectralWeight_eq_exp {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hd : 0 < d) :
    matrixSpectralWeight A hd = Real.exp (- topEigenvalue A hd) :=
  rfl

private lemma inner_toEuclideanLin_le_topEigenvalue {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (hd : 0 < d) {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    ⟪u, A.toEuclideanLin u⟫_ℝ ≤ topEigenvalue A hd := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [topEigenvalue_eq_leadingEigenvalue hA hd]
  have hle := hA.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq u
  rw [hu, one_pow, mul_one] at hle
  exact hle

private lemma inner_toEuclideanLin_rangeJumpMatrix {d : ℕ} (m : ℕ) (θ : ℕ → ℝ)
    (v : ℕ → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d)) :
    ⟪u, (rangeJumpMatrix m θ v).toEuclideanLin u⟫_ℝ =
      ∑ k ∈ Finset.range m, θ k * @inner ℝ _ _ (v k) u ^ 2 := by
  have hinner0 : ⟪u, (rangeJumpMatrix m θ v).toEuclideanLin u⟫_ℝ =
      dotProduct u.ofLp ((rangeJumpMatrix m θ v) *ᵥ u.ofLp) :=
    Matrix.inner_toEuclideanCLM (rangeJumpMatrix m θ v) u u
  rw [hinner0]
  simp only [dotProduct, Matrix.mulVec, rangeJumpMatrix_apply, Finset.sum_mul, Finset.mul_sum]
  have hswap : ∀ i : Fin d,
      (∑ j : Fin d, ∑ k ∈ Finset.range m, u i * (θ k * v k i * v k j * u j)) =
        ∑ k ∈ Finset.range m, ∑ j : Fin d, u i * (θ k * v k i * v k j * u j) :=
    fun _ ↦ Finset.sum_comm
  simp_rw [hswap]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hinner : @inner ℝ _ _ (v k) u = ∑ i : Fin d, u i * v k i :=
    rfl
  rw [hinner, sq]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma topEigenvalue_posSemidef_le_add {d : ℕ} {A E : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (hE : E.PosSemidef) (hd : 0 < d) :
    topEigenvalue A hd ≤ topEigenvalue (E + A) hd := by
  have hadd : (A + E).IsHermitian := hA.add hE.isHermitian
  have h1 : topEigenvalue A hd ≤ topEigenvalue (A + E) hd := by
    rw [topEigenvalue_eq_leadingEigenvalue hA hd, topEigenvalue_eq_leadingEigenvalue hadd hd]
    exact (weyl_eigenvalues_of_posSemidef hA hE hd ⟨0, hd⟩).1
  rwa [add_comm A E] at h1

/-- **Non-Asymptotic Quantitative Spectral Collapse Stability**: when jump weights sum to within
relative error `δ` of `a > 0`, alignment defect is at most `δ * a`, background trace is at most
`δ * a`, and background Hilbert–Schmidt norm squared is at most `δ ^ 2 * a ^ 2` (`0 ≤ δ < 1 / 4`),
the perturbed covariance `Q = B + J` has positive trace and leading eigenvalue, relative spectral
gap at most `4 * δ`, effective rank within `1 / (1 - 4 * δ) ^ 2 - 1` of `1`, leading eigenvalue at
least `(1 - 3 * δ) * a`, and spectral weight bounded by the jump concentration exponent. -/
theorem nonasymptotic_spectral_collapse_bounds {d : ℕ} (hd : 0 < d)
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosSemidef) (m : ℕ) (θ : ℕ → ℝ)
    (v : ℕ → EuclideanSpace ℝ (Fin d)) (hθv : ∀ k < m, 0 ≤ θ k ∧ ‖v k‖ = 1)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) {a δ : ℝ} (ha : 0 < a) (hδ0 : 0 ≤ δ)
    (hδ4 : δ < 1 / 4)
    (h1 : |(∑ k ∈ Finset.range m, θ k) / a - 1| ≤ δ)
    (h2 : |(∑ k ∈ Finset.range m, θ k * (1 - @inner ℝ _ _ (v k) u ^ 2)) / a| ≤ δ)
    (h3 : |B.trace / a| ≤ δ)
    (h4 : |(B * B).trace / a ^ 2| ≤ δ ^ 2) :
    let J := rangeJumpMatrix m θ v
    let Q := B + J
    (0 < J.trace ∧ 0 < Q.trace ∧ 0 < topEigenvalue Q hd ∧ 0 < Q.trace ^ 2) ∧
      |topEigenvalue Q hd / Q.trace - 1| ≤ 4 * δ ∧
      |effectiveRank Q - 1| ≤ 1 / (1 - 4 * δ) ^ 2 - 1 ∧
      (1 - 3 * δ) * a ≤ topEigenvalue Q hd ∧
      matrixSpectralWeight Q hd ≤
        Real.exp (- (1 - (1 - topEigenvalue J hd / J.trace)) * J.trace) := by
  intro J Q
  have hJ : J.PosSemidef := posSemidef_rangeJumpMatrix (fun k hk ↦ (hθv k hk).1) v
  have hQ : Q.PosSemidef := hB.add hJ
  have hJtr_eq : J.trace = ∑ k ∈ Finset.range m, θ k :=
    trace_rangeJumpMatrix m θ (fun k hk ↦ (hθv k hk).2)
  have hJtr_bounds : (1 - δ) * a ≤ J.trace ∧ J.trace ≤ (1 + δ) * a := by
    rw [← hJtr_eq] at h1
    have h1' : 1 - δ ≤ J.trace / a := by linarith [(abs_le.mp h1).1]
    have h1'' : J.trace / a ≤ 1 + δ := by linarith [(abs_le.mp h1).2]
    exact ⟨(le_div_iff₀ ha).mp h1', (div_le_iff₀ ha).mp h1''⟩
  have hJtr_pos : 0 < J.trace := by
    have h1δ : 0 < 1 - δ := by linarith
    nlinarith
  have halign_le : ∑ k ∈ Finset.range m, θ k * (1 - @inner ℝ _ _ (v k) u ^ 2) ≤ δ * a :=
    (div_le_iff₀ ha).mp (abs_le.mp h2).2
  have hBtr_bounds : 0 ≤ B.trace ∧ B.trace ≤ δ * a :=
    ⟨hB.trace_nonneg, (div_le_iff₀ ha).mp (abs_le.mp h3).2⟩
  have hQtr_eq : Q.trace = B.trace + J.trace := Matrix.trace_add B J
  have hQtr_pos : 0 < Q.trace := by linarith
  have hQtr_upper : Q.trace ≤ (1 + 2 * δ) * a := by linarith
  have huJu : (1 - 2 * δ) * a ≤ ⟪u, J.toEuclideanLin u⟫_ℝ := by
    rw [inner_toEuclideanLin_rangeJumpMatrix]
    have hsum_split : (∑ k ∈ Finset.range m, θ k * @inner ℝ _ _ (v k) u ^ 2) =
        (∑ k ∈ Finset.range m, θ k) -
          ∑ k ∈ Finset.range m, θ k * (1 - @inner ℝ _ _ (v k) u ^ 2) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    linarith
  have huBu_nonneg : 0 ≤ ⟪u, B.toEuclideanLin u⟫_ℝ := by
    have hinnerB : ⟪u, B.toEuclideanLin u⟫_ℝ = dotProduct u.ofLp (B *ᵥ u.ofLp) :=
      Matrix.inner_toEuclideanCLM B u u
    rw [hinnerB]
    simpa only [star_trivial] using hB.dotProduct_mulVec_nonneg u.ofLp
  have hopB : ‖B‖ ≤ δ * a := by
    have hsq1 : ‖B‖ ^ 2 ≤ (B * B).trace := opNorm_sq_le_trace_mul_self hB.isHermitian
    have hsq2 : (B * B).trace ≤ (δ * a) ^ 2 := by
      have hdiv := (div_le_iff₀ (sq_pos_of_pos ha)).mp (abs_le.mp h4).2
      linarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hδ0 ha.le) (hsq1.trans hsq2)
  have huBu_lower : - (δ * a) ≤ ⟪u, B.toEuclideanLin u⟫_ℝ := by
    have habs : |dotProduct u.ofLp (B *ᵥ u.ofLp)| ≤ ‖B‖ :=
      abs_dotProduct_mulVec_le_opNorm hB.isHermitian hu
    have hinnerB : ⟪u, B.toEuclideanLin u⟫_ℝ = dotProduct u.ofLp (B *ᵥ u.ofLp) :=
      Matrix.inner_toEuclideanCLM B u u
    rw [← hinnerB] at habs
    linarith [(abs_le.mp habs).1]
  have huQu_eq : ⟪u, Q.toEuclideanLin u⟫_ℝ =
      ⟪u, B.toEuclideanLin u⟫_ℝ + ⟪u, J.toEuclideanLin u⟫_ℝ := by
    change ⟪u, (B + J).toEuclideanLin u⟫_ℝ = _
    rw [map_add, LinearMap.add_apply, inner_add_right]
  have htopQ_ge_2δ : (1 - 2 * δ) * a ≤ topEigenvalue Q hd := by
    have hle := inner_toEuclideanLin_le_topEigenvalue hQ.isHermitian hd hu
    linarith
  have htopQ_ge_3δ : (1 - 3 * δ) * a ≤ topEigenvalue Q hd := by
    have hle := inner_toEuclideanLin_le_topEigenvalue hQ.isHermitian hd hu
    linarith
  have htopQ_pos : 0 < topEigenvalue Q hd := by
    have h12 : 0 < 1 - 2 * δ := by linarith
    nlinarith
  have hratio_le_one : topEigenvalue Q hd / Q.trace ≤ 1 := by
    rw [div_le_one hQtr_pos, topEigenvalue_eq_leadingEigenvalue hQ.isHermitian hd]
    exact leadingEigenvalue_le_trace hQ hd
  have hratio_ge : 1 - 4 * δ ≤ topEigenvalue Q hd / Q.trace := by
    have h12pos : 0 < (1 + 2 * δ) * a := by positivity
    have hstep1 : (1 - 2 * δ) / (1 + 2 * δ) ≤ topEigenvalue Q hd / Q.trace := by
      calc (1 - 2 * δ) / (1 + 2 * δ)
          = ((1 - 2 * δ) * a) / ((1 + 2 * δ) * a) := by
            field_simp [ha.ne']
        _ ≤ topEigenvalue Q hd / ((1 + 2 * δ) * a) :=
            div_le_div_of_nonneg_right htopQ_ge_2δ h12pos.le
        _ ≤ topEigenvalue Q hd / Q.trace :=
            div_le_div_of_nonneg_left htopQ_pos.le hQtr_pos hQtr_upper
    have hstep2 : 1 - 4 * δ ≤ (1 - 2 * δ) / (1 + 2 * δ) := by
      have h12d : 0 < 1 + 2 * δ := by linarith
      rw [le_div_iff₀ h12d]
      nlinarith [sq_nonneg δ]
    linarith
  have hratio_abs : |topEigenvalue Q hd / Q.trace - 1| ≤ 4 * δ :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have herank_abs : |effectiveRank Q - 1| ≤ 1 / (1 - 4 * δ) ^ 2 - 1 := by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    have h14pos : 0 < 1 - 4 * δ := by linarith
    have hsq_pos : 0 < (1 - 4 * δ) ^ 2 := sq_pos_of_pos h14pos
    have hopQ : ‖Q‖ = topEigenvalue Q hd := by
      rw [hQ.l2_opNorm_eq_eigenvalues₀_zero, topEigenvalue_eq_leadingEigenvalue hQ.isHermitian hd]
      rfl
    have hconc := (hQ.spectral_concentration_bounds hQtr_pos).1
    rw [hopQ] at hconc
    have hsq_le : (1 - 4 * δ) ^ 2 ≤ (Q * Q).trace / Q.trace ^ 2 :=
      (pow_le_pow_left₀ h14pos.le hratio_ge 2).trans hconc
    have herank_le : effectiveRank Q ≤ 1 / (1 - 4 * δ) ^ 2 := by
      rw [effectiveRank_def, ← one_div_div]
      exact one_div_le_one_div_of_le hsq_pos hsq_le
    have hone_le : 1 ≤ effectiveRank Q := one_le_effectiveRank hQ hQtr_pos
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hweight : matrixSpectralWeight Q hd ≤
      Real.exp (- (1 - (1 - topEigenvalue J hd / J.trace)) * J.trace) := by
    rw [matrixSpectralWeight_eq_exp]
    have htop_le : topEigenvalue J hd ≤ topEigenvalue Q hd :=
      topEigenvalue_posSemidef_le_add hJ.isHermitian hB hd
    have hsub : 1 - (1 - topEigenvalue J hd / J.trace) = topEigenvalue J hd / J.trace := by ring
    rw [neg_mul, hsub, div_mul_cancel₀ _ hJtr_pos.ne']
    exact Real.exp_le_exp.mpr (neg_le_neg htop_le)
  exact ⟨⟨hJtr_pos, hQtr_pos, htopQ_pos, sq_pos_of_pos hQtr_pos⟩,
    hratio_abs, herank_abs, htopQ_ge_3δ, hweight⟩

end NonAsymptoticStability

/-! ### 3. Stochastic Spectral Collapse (Theorem 3: In Probability & Almost Surely) -/

section StochasticCollapse

private lemma tendstoInMeasure_const_of_bad {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) (f : ℕ → Ω → ℝ) (c : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (Bad : ℕ → Set Ω),
      Filter.Tendsto (fun n ↦ P (Bad n)) Filter.atTop (𝓝 0) ∧
        ∀ n ≥ N, ∀ ω, ω ∉ Bad n → |f n ω - c| < ε) :
    MeasureTheory.TendstoInMeasure P f Filter.atTop (fun _ ↦ c) := by
  rw [MeasureTheory.tendstoInMeasure_iff_dist]
  intro ε hε
  obtain ⟨N, Bad, hBad, hbound⟩ := h ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hBad
    (Filter.Eventually.of_forall fun _ ↦ zero_le) ?_
  rw [Filter.eventually_atTop]
  refine ⟨N, fun n hn ↦ MeasureTheory.measure_mono fun ω hω ↦ ?_⟩
  by_contra hnot
  change ε ≤ dist (f n ω) c at hω
  rw [Real.dist_eq] at hω
  exact absurd (hbound n hn ω hnot) (not_lt.mpr hω)

private lemma tendsto_measure_gt_abs_sub_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {g : ℕ → Ω → ℝ} {c : ℝ}
    (hg : MeasureTheory.TendstoInMeasure P g Filter.atTop (fun _ ↦ c))
    {δ : ℝ} (hδ : 0 < δ) :
    Filter.Tendsto (fun n ↦ P {ω | δ < |g n ω - c|}) Filter.atTop (𝓝 0) := by
  have ht := (MeasureTheory.tendstoInMeasure_iff_dist.mp hg) δ hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ ↦ zero_le) (fun n ↦ MeasureTheory.measure_mono fun ω hω ↦ ?_)
  change δ < |g n ω - c| at hω
  change δ ≤ dist (g n ω) c
  rw [Real.dist_eq]
  exact hω.le

private lemma tendsto_measure_bad_union {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) (N0 E1 E2 E3 E4 E5 : ℕ → Set Ω)
    (h0 : ∀ n, P (N0 n) = 0)
    (h1 : Filter.Tendsto (fun n ↦ P (E1 n)) Filter.atTop (𝓝 0))
    (h2 : Filter.Tendsto (fun n ↦ P (E2 n)) Filter.atTop (𝓝 0))
    (h3 : Filter.Tendsto (fun n ↦ P (E3 n)) Filter.atTop (𝓝 0))
    (h4 : Filter.Tendsto (fun n ↦ P (E4 n)) Filter.atTop (𝓝 0))
    (h5 : Filter.Tendsto (fun n ↦ P (E5 n)) Filter.atTop (𝓝 0)) :
    Filter.Tendsto
      (fun n ↦ P (N0 n ∪ E1 n ∪ E2 n ∪ E3 n ∪ E4 n ∪ E5 n)) Filter.atTop (𝓝 0) := by
  have hsum : Filter.Tendsto
      (fun n ↦ P (N0 n) + P (E1 n) + P (E2 n) + P (E3 n) + P (E4 n) + P (E5 n))
      Filter.atTop (𝓝 0) := by
    have h0' : Filter.Tendsto (fun n ↦ P (N0 n)) Filter.atTop (𝓝 0) := by
      simp [h0]
    simpa only [add_zero] using ((((h0'.add h1).add h2).add h3).add h4).add h5
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ zero_le) fun n ↦ ?_
  calc P (N0 n ∪ E1 n ∪ E2 n ∪ E3 n ∪ E4 n ∪ E5 n)
      ≤ P (N0 n ∪ E1 n ∪ E2 n ∪ E3 n ∪ E4 n) + P (E5 n) :=
        MeasureTheory.measure_union_le _ _
    _ ≤ P (N0 n ∪ E1 n ∪ E2 n ∪ E3 n) + P (E4 n) + P (E5 n) := by
        gcongr
        exact MeasureTheory.measure_union_le _ _
    _ ≤ P (N0 n ∪ E1 n ∪ E2 n) + P (E3 n) + P (E4 n) + P (E5 n) := by
        gcongr
        exact MeasureTheory.measure_union_le _ _
    _ ≤ P (N0 n ∪ E1 n) + P (E2 n) + P (E3 n) + P (E4 n) + P (E5 n) := by
        gcongr
        exact MeasureTheory.measure_union_le _ _
    _ ≤ P (N0 n) + P (E1 n) + P (E2 n) + P (E3 n) + P (E4 n) + P (E5 n) := by
        gcongr
        exact MeasureTheory.measure_union_le _ _

private lemma exists_bad_nonasymptotic_bounds {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω)
    (d : ℕ → ℕ) (hd : ∀ n, 0 < d n)
    (B : ∀ n, Ω → Matrix (Fin (d n)) (Fin (d n)) ℝ)
    (M : ℕ → Ω → ℕ) (θ : ℕ → Ω → ℕ → ℝ)
    (v : ∀ n, Ω → ℕ → EuclideanSpace ℝ (Fin (d n)))
    (U : ∀ n, Ω → EuclideanSpace ℝ (Fin (d n)))
    (hreg : ∀ n, ∀ᵐ ω ∂P,
      (B n ω).PosSemidef ∧ (∀ k < M n ω, 0 ≤ θ n ω k ∧ ‖v n ω k‖ = 1))
    (hUnorm : ∀ n ω, ‖U n ω‖ = 1)
    (a : ℕ → ℝ) (ha : Filter.Tendsto a Filter.atTop Filter.atTop)
    (htotal : MeasureTheory.TendstoInMeasure P
      (fun n ω ↦ (∑ k ∈ Finset.range (M n ω), θ n ω k) / a n) Filter.atTop (fun _ ↦ (1 : ℝ)))
    (hmax : MeasureTheory.TendstoInMeasure P
      (fun n ω ↦ maxJumpMagnitude (M n ω) (θ n ω) / a n) Filter.atTop (fun _ ↦ (0 : ℝ)))
    (halign_lim : MeasureTheory.TendstoInMeasure P
      (fun n ω ↦ (∑ k ∈ Finset.range (M n ω),
        θ n ω k * (1 - @inner ℝ _ _ (v n ω k) (U n ω) ^ 2)) / a n)
      Filter.atTop (fun _ ↦ (0 : ℝ)))
    (htraceB : MeasureTheory.TendstoInMeasure P
      (fun n ω ↦ (B n ω).trace / a n) Filter.atTop (fun _ ↦ (0 : ℝ)))
    (hmomentB : MeasureTheory.TendstoInMeasure P
      (fun n ω ↦ (B n ω * B n ω).trace / (a n ^ 2)) Filter.atTop (fun _ ↦ (0 : ℝ)))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4) (R : ℝ) :
    ∃ (N : ℕ) (Bad : ℕ → Set Ω),
      Filter.Tendsto (fun n ↦ P (Bad n)) Filter.atTop (𝓝 0) ∧
        ∀ n ≥ N, ∀ ω, ω ∉ Bad n →
          let Q := B n ω + rangeJumpMatrix (M n ω) (θ n ω) (v n ω)
          R ≤ a n ∧
            maxJumpMagnitude (M n ω) (θ n ω) ≤ δ * a n ∧
            |topEigenvalue Q (hd n) / Q.trace - 1| ≤ 4 * δ ∧
            |effectiveRank Q - 1| ≤ 1 / (1 - 4 * δ) ^ 2 - 1 ∧
            (1 - 3 * δ) * a n ≤ topEigenvalue Q (hd n) := by
  have hN0 : ∀ n, P {ω | ¬ ((B n ω).PosSemidef ∧
      (∀ k < M n ω, 0 ≤ θ n ω k ∧ ‖v n ω k‖ = 1))} = 0 :=
    fun n ↦ MeasureTheory.ae_iff.mp (hreg n)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((Filter.tendsto_atTop.mp ha) (max 1 R))
  let N0 : ℕ → Set Ω := fun n ↦
    {ω | ¬ ((B n ω).PosSemidef ∧ (∀ k < M n ω, 0 ≤ θ n ω k ∧ ‖v n ω k‖ = 1))}
  let E1 : ℕ → Set Ω := fun n ↦
    {ω | δ < |(∑ k ∈ Finset.range (M n ω), θ n ω k) / a n - 1|}
  let E2 : ℕ → Set Ω := fun n ↦
    {ω | δ < |(∑ k ∈ Finset.range (M n ω),
      θ n ω k * (1 - @inner ℝ _ _ (v n ω k) (U n ω) ^ 2)) / a n - 0|}
  let E3 : ℕ → Set Ω := fun n ↦ {ω | δ < |(B n ω).trace / a n - 0|}
  let E4 : ℕ → Set Ω := fun n ↦ {ω | δ ^ 2 < |(B n ω * B n ω).trace / (a n ^ 2) - 0|}
  let E5 : ℕ → Set Ω := fun n ↦ {ω | δ < |maxJumpMagnitude (M n ω) (θ n ω) / a n - 0|}
  let Bad : ℕ → Set Ω := fun n ↦ N0 n ∪ E1 n ∪ E2 n ∪ E3 n ∪ E4 n ∪ E5 n
  refine ⟨N, Bad, tendsto_measure_bad_union P N0 E1 E2 E3 E4 E5 hN0
    (tendsto_measure_gt_abs_sub_zero htotal hδ0)
    (tendsto_measure_gt_abs_sub_zero halign_lim hδ0)
    (tendsto_measure_gt_abs_sub_zero htraceB hδ0)
    (tendsto_measure_gt_abs_sub_zero hmomentB (sq_pos_of_pos hδ0))
    (tendsto_measure_gt_abs_sub_zero hmax hδ0), ?_⟩
  intro n hn ω hω
  have hnotN0 : ω ∉ N0 n := fun h ↦ hω (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))
  have hnotE1 : ω ∉ E1 n := fun h ↦ hω (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
  have hnotE2 : ω ∉ E2 n := fun h ↦ hω (Or.inl (Or.inl (Or.inl (Or.inr h))))
  have hnotE3 : ω ∉ E3 n := fun h ↦ hω (Or.inl (Or.inl (Or.inr h)))
  have hnotE4 : ω ∉ E4 n := fun h ↦ hω (Or.inl (Or.inr h))
  have hnotE5 : ω ∉ E5 n := fun h ↦ hω (Or.inr h)
  dsimp only [N0] at hnotN0
  change ¬ (δ < |(∑ k ∈ Finset.range (M n ω), θ n ω k) / a n - 1|) at hnotE1
  change ¬ (δ < |(∑ k ∈ Finset.range (M n ω),
    θ n ω k * (1 - @inner ℝ _ _ (v n ω k) (U n ω) ^ 2)) / a n - 0|) at hnotE2
  change ¬ (δ < |(B n ω).trace / a n - 0|) at hnotE3
  change ¬ (δ ^ 2 < |(B n ω * B n ω).trace / (a n ^ 2) - 0|) at hnotE4
  change ¬ (δ < |maxJumpMagnitude (M n ω) (θ n ω) / a n - 0|) at hnotE5
  obtain ⟨hBω, hθvω⟩ := not_not.mp hnotN0
  have h1ω : |(∑ k ∈ Finset.range (M n ω), θ n ω k) / a n - 1| ≤ δ := not_lt.mp hnotE1
  have h2ω : |(∑ k ∈ Finset.range (M n ω),
      θ n ω k * (1 - @inner ℝ _ _ (v n ω k) (U n ω) ^ 2)) / a n| ≤ δ := by
    simpa only [sub_zero] using not_lt.mp hnotE2
  have h3ω : |(B n ω).trace / a n| ≤ δ := by
    simpa only [sub_zero] using not_lt.mp hnotE3
  have h4ω : |(B n ω * B n ω).trace / a n ^ 2| ≤ δ ^ 2 := by
    simpa only [sub_zero] using not_lt.mp hnotE4
  have h5ω : |maxJumpMagnitude (M n ω) (θ n ω) / a n| ≤ δ := by
    simpa only [sub_zero] using not_lt.mp hnotE5
  have ha1 : 1 ≤ a n := le_trans (le_max_left _ _) (hN n hn)
  have haR : R ≤ a n := le_trans (le_max_right _ _) (hN n hn)
  have haω : 0 < a n := lt_of_lt_of_le zero_lt_one ha1
  have hmax_le : maxJumpMagnitude (M n ω) (θ n ω) ≤ δ * a n :=
    (div_le_iff₀ haω).mp (abs_le.mp h5ω).2
  have hbounds := nonasymptotic_spectral_collapse_bounds (hd n) hBω (M n ω) (θ n ω) (v n ω)
    hθvω (hUnorm n ω) haω hδ0.le hδ4 h1ω h2ω h3ω h4ω
  exact ⟨haR, hmax_le, hbounds.2.1, hbounds.2.2.1, hbounds.2.2.2.1⟩

private lemma eventually_nonasymptotic_bounds_at {Ω : Type*}
    {d : ℕ → ℕ} (hd : ∀ n, 0 < d n)
    {B : ∀ n, Ω → Matrix (Fin (d n)) (Fin (d n)) ℝ}
    {M : ℕ → Ω → ℕ} {θ : ℕ → Ω → ℕ → ℝ}
    {v : ∀ n, Ω → ℕ → EuclideanSpace ℝ (Fin (d n))}
    {U : ∀ n, Ω → EuclideanSpace ℝ (Fin (d n))}
    {a : ℕ → ℝ} (ha : Filter.Tendsto a Filter.atTop Filter.atTop)
    {ω : Ω}
    (hregω : ∀ n, (B n ω).PosSemidef ∧ (∀ k < M n ω, 0 ≤ θ n ω k ∧ ‖v n ω k‖ = 1))
    (hUnorm : ∀ n, ‖U n ω‖ = 1)
    (htotω : Filter.Tendsto
      (fun n ↦ (∑ k ∈ Finset.range (M n ω), θ n ω k) / a n) Filter.atTop (𝓝 1))
    (hmaxω : Filter.Tendsto
      (fun n ↦ maxJumpMagnitude (M n ω) (θ n ω) / a n) Filter.atTop (𝓝 0))
    (halignω : Filter.Tendsto
      (fun n ↦ (∑ k ∈ Finset.range (M n ω),
        θ n ω k * (1 - @inner ℝ _ _ (v n ω k) (U n ω) ^ 2)) / a n)
      Filter.atTop (𝓝 0))
    (htrω : Filter.Tendsto (fun n ↦ (B n ω).trace / a n) Filter.atTop (𝓝 0))
    (hmomω : Filter.Tendsto
      (fun n ↦ (B n ω * B n ω).trace / (a n ^ 2)) Filter.atTop (𝓝 0))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4) :
    ∀ᶠ n in Filter.atTop,
      let Q := B n ω + rangeJumpMatrix (M n ω) (θ n ω) (v n ω)
      maxJumpMagnitude (M n ω) (θ n ω) ≤ δ * a n ∧
        |topEigenvalue Q (hd n) / Q.trace - 1| ≤ 4 * δ ∧
        |effectiveRank Q - 1| ≤ 1 / (1 - 4 * δ) ^ 2 - 1 ∧
        (1 - 3 * δ) * a n ≤ topEigenvalue Q (hd n) := by
  obtain ⟨Na, hNa⟩ := Filter.eventually_atTop.mp ((Filter.tendsto_atTop.mp ha) 1)
  obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp htotω δ hδ0
  obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.mp halignω δ hδ0
  obtain ⟨N3, hN3⟩ := Metric.tendsto_atTop.mp htrω δ hδ0
  obtain ⟨N4, hN4⟩ := Metric.tendsto_atTop.mp hmomω (δ ^ 2) (sq_pos_of_pos hδ0)
  obtain ⟨N5, hN5⟩ := Metric.tendsto_atTop.mp hmaxω δ hδ0
  rw [Filter.eventually_atTop]
  refine ⟨max Na (max N1 (max N2 (max N3 (max N4 N5)))), fun n hn ↦ ?_⟩
  have hnNa : Na ≤ n := (le_max_left _ _).trans hn
  have hn1 : N1 ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn2 : N2 ≤ n :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have hn3 : N3 ≤ n := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))
  have hn4 : N4 ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn))))
  have hn5 : N5 ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn))))
  have haω : 0 < a n := lt_of_lt_of_le zero_lt_one (hNa n hnNa)
  have h1ω : |(∑ k ∈ Finset.range (M n ω), θ n ω k) / a n - 1| ≤ δ := by
    simpa only [Real.dist_eq] using (hN1 n hn1).le
  have h2ω : |(∑ k ∈ Finset.range (M n ω),
      θ n ω k * (1 - @inner ℝ _ _ (v n ω k) (U n ω) ^ 2)) / a n| ≤ δ := by
    simpa only [Real.dist_eq, sub_zero] using (hN2 n hn2).le
  have h3ω : |(B n ω).trace / a n| ≤ δ := by
    simpa only [Real.dist_eq, sub_zero] using (hN3 n hn3).le
  have h4ω : |(B n ω * B n ω).trace / a n ^ 2| ≤ δ ^ 2 := by
    simpa only [Real.dist_eq, sub_zero] using (hN4 n hn4).le
  have h5ω : |maxJumpMagnitude (M n ω) (θ n ω) / a n| ≤ δ := by
    simpa only [Real.dist_eq, sub_zero] using (hN5 n hn5).le
  have hmax_le : maxJumpMagnitude (M n ω) (θ n ω) ≤ δ * a n :=
    (div_le_iff₀ haω).mp (abs_le.mp h5ω).2
  have hbounds := nonasymptotic_spectral_collapse_bounds (hd n) (hregω n).1 (M n ω) (θ n ω)
    (v n ω) (hregω n).2 (hUnorm n) haω hδ0.le hδ4 h1ω h2ω h3ω h4ω
  exact ⟨hmax_le, hbounds.2.1, hbounds.2.2.1, hbounds.2.2.2.1⟩

private lemma collapse_delta_margin {ε : ℝ} (hε : 0 < ε) :
    let δ := min (1 / 8) (ε / 33)
    0 < δ ∧ δ < 1 / 4 ∧ 4 * δ < ε ∧ 1 / (1 - 4 * δ) ^ 2 - 1 < ε := by
  intro δ
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ8 : δ ≤ 1 / 8 := min_le_left _ _
  have hδ33 : δ ≤ ε / 33 := min_le_right _ _
  have hδ4 : δ < 1 / 4 := lt_of_le_of_lt hδ8 (by norm_num)
  have h4δ_lt : 4 * δ < ε := by linarith
  have herank_lt : 1 / (1 - 4 * δ) ^ 2 - 1 < ε := by
    have h14 : (1 / 2 : ℝ) ≤ 1 - 4 * δ := by linarith
    have hsq : (1 / 4 : ℝ) ≤ (1 - 4 * δ) ^ 2 := by nlinarith
    have hstep : 1 / (1 - 4 * δ) ^ 2 - 1 ≤ 32 * δ := by
      rw [div_sub_one (by positivity), div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg δ]
    linarith
  exact ⟨hδ0, hδ4, h4δ_lt, herank_lt⟩

/-- **Stochastic Spectral Collapse (Convergence in Probability)**: under almost-everywhere
positive semidefiniteness of `B n ω`, unit-norm jump directions, a deterministic normalizing
sequence `a n → ∞`, jump magnitude concentration, weighted geometric alignment in probability, and
background trace and second-moment negligibility in probability, both the top eigenvalue ratio
`topEigenvalue (Q n ω) (hd n) / (Q n ω).trace` and `effectiveRank (Q n ω)` converge in
probability to `1`. -/
theorem stochastic_spectral_collapse_in_prob {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω)
    (d : ℕ → ℕ) (hd : ∀ n, 0 < d n)
    (B : ∀ n, Ω → Matrix (Fin (d n)) (Fin (d n)) ℝ)
    (M : ℕ → Ω → ℕ)
    (θ : ℕ → Ω → ℕ → ℝ)
    (v : ∀ n, Ω → ℕ → EuclideanSpace ℝ (Fin (d n)))
    (hreg : ∀ n, ∀ᵐ ω ∂P,
      (B n ω).PosSemidef ∧ (∀ k < M n ω, 0 ≤ θ n ω k ∧ ‖v n ω k‖ = 1))
    (a : ℕ → ℝ) (ha : Filter.Tendsto a Filter.atTop Filter.atTop)
    (htotal : MeasureTheory.TendstoInMeasure P
      (fun n ω ↦ (∑ k ∈ Finset.range (M n ω), θ n ω k) / a n) Filter.atTop (fun _ ↦ (1 : ℝ)))
    (hmax : MeasureTheory.TendstoInMeasure P
      (fun n ω ↦ maxJumpMagnitude (M n ω) (θ n ω) / a n) Filter.atTop (fun _ ↦ (0 : ℝ)))
    (halign : ∃ U : ∀ n, Ω → EuclideanSpace ℝ (Fin (d n)),
      (∀ n ω, ‖U n ω‖ = 1) ∧
      MeasureTheory.TendstoInMeasure P
        (fun n ω ↦ (∑ k ∈ Finset.range (M n ω),
          θ n ω k * (1 - @inner ℝ _ _ (v n ω k) (U n ω) ^ 2)) / a n)
        Filter.atTop (fun _ ↦ (0 : ℝ)))
    (htraceB : MeasureTheory.TendstoInMeasure P
      (fun n ω ↦ (B n ω).trace / a n) Filter.atTop (fun _ ↦ (0 : ℝ)))
    (hmomentB : MeasureTheory.TendstoInMeasure P
      (fun n ω ↦ (B n ω * B n ω).trace / (a n ^ 2)) Filter.atTop (fun _ ↦ (0 : ℝ))) :
    let Q : ∀ n, Ω → Matrix (Fin (d n)) (Fin (d n)) ℝ :=
      fun n ω ↦ B n ω + rangeJumpMatrix (M n ω) (θ n ω) (v n ω)
    MeasureTheory.TendstoInMeasure P
      (fun n ω ↦ topEigenvalue (Q n ω) (hd n) / (Q n ω).trace) Filter.atTop (fun _ ↦ (1 : ℝ)) ∧
    MeasureTheory.TendstoInMeasure P
      (fun n ω ↦ effectiveRank (Q n ω)) Filter.atTop (fun _ ↦ (1 : ℝ)) := by
  intro Q
  obtain ⟨U, hUnorm, halign_lim⟩ := halign
  refine ⟨tendstoInMeasure_const_of_bad P _ 1 fun ε hε ↦ ?_,
    tendstoInMeasure_const_of_bad P _ 1 fun ε hε ↦ ?_⟩
  · obtain ⟨hδ0, hδ4, h4δ_lt, _⟩ := collapse_delta_margin hε
    obtain ⟨N, Bad, hBad, hbound⟩ := exists_bad_nonasymptotic_bounds P d hd B M θ v U hreg
      hUnorm a ha htotal hmax halign_lim htraceB hmomentB hδ0 hδ4 0
    exact ⟨N, Bad, hBad, fun n hn ω hω ↦ lt_of_le_of_lt (hbound n hn ω hω).2.2.1 h4δ_lt⟩
  · obtain ⟨hδ0, hδ4, _, herank_lt⟩ := collapse_delta_margin hε
    obtain ⟨N, Bad, hBad, hbound⟩ := exists_bad_nonasymptotic_bounds P d hd B M θ v U hreg
      hUnorm a ha htotal hmax halign_lim htraceB hmomentB hδ0 hδ4 0
    exact ⟨N, Bad, hBad, fun n hn ω hω ↦ lt_of_le_of_lt (hbound n hn ω hω).2.2.2.1 herank_lt⟩

/-- **Stochastic Spectral Collapse (Almost Sure Convergence)**: when the five asymptotic
assumptions hold almost surely rather than merely in probability, both
`topEigenvalue (Q n ω) (hd n) / (Q n ω).trace` and `effectiveRank (Q n ω)` converge almost surely
to `1`. -/
theorem stochastic_spectral_collapse_ae {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω)
    (d : ℕ → ℕ) (hd : ∀ n, 0 < d n)
    (B : ∀ n, Ω → Matrix (Fin (d n)) (Fin (d n)) ℝ)
    (M : ℕ → Ω → ℕ)
    (θ : ℕ → Ω → ℕ → ℝ)
    (v : ∀ n, Ω → ℕ → EuclideanSpace ℝ (Fin (d n)))
    (hreg : ∀ n, ∀ᵐ ω ∂P,
      (B n ω).PosSemidef ∧ (∀ k < M n ω, 0 ≤ θ n ω k ∧ ‖v n ω k‖ = 1))
    (a : ℕ → ℝ) (ha : Filter.Tendsto a Filter.atTop Filter.atTop)
    (htotal : ∀ᵐ ω ∂P, Filter.Tendsto
      (fun n ↦ (∑ k ∈ Finset.range (M n ω), θ n ω k) / a n) Filter.atTop (𝓝 1))
    (hmax : ∀ᵐ ω ∂P, Filter.Tendsto
      (fun n ↦ maxJumpMagnitude (M n ω) (θ n ω) / a n) Filter.atTop (𝓝 0))
    (halign : ∃ U : ∀ n, Ω → EuclideanSpace ℝ (Fin (d n)),
      (∀ n ω, ‖U n ω‖ = 1) ∧
      ∀ᵐ ω ∂P, Filter.Tendsto
        (fun n ↦ (∑ k ∈ Finset.range (M n ω),
          θ n ω k * (1 - @inner ℝ _ _ (v n ω k) (U n ω) ^ 2)) / a n)
        Filter.atTop (𝓝 0))
    (htraceB : ∀ᵐ ω ∂P, Filter.Tendsto
      (fun n ↦ (B n ω).trace / a n) Filter.atTop (𝓝 0))
    (hmomentB : ∀ᵐ ω ∂P, Filter.Tendsto
      (fun n ↦ (B n ω * B n ω).trace / (a n ^ 2)) Filter.atTop (𝓝 0)) :
    let Q : ∀ n, Ω → Matrix (Fin (d n)) (Fin (d n)) ℝ :=
      fun n ω ↦ B n ω + rangeJumpMatrix (M n ω) (θ n ω) (v n ω)
    ∀ᵐ ω ∂P,
      Filter.Tendsto
        (fun n ↦ topEigenvalue (Q n ω) (hd n) / (Q n ω).trace) Filter.atTop (𝓝 1) ∧
      Filter.Tendsto
        (fun n ↦ effectiveRank (Q n ω)) Filter.atTop (𝓝 1) := by
  intro Q
  obtain ⟨U, hUnorm, halign_ae⟩ := halign
  filter_upwards [MeasureTheory.ae_all_iff.mpr hreg, htotal, hmax, halign_ae, htraceB, hmomentB]
    with ω hregω htotω hmaxω halignω htrω hmomω
  rw [Metric.tendsto_atTop, Metric.tendsto_atTop]
  refine ⟨fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
  · obtain ⟨hδ0, hδ4, h4δ_lt, _⟩ := collapse_delta_margin hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (eventually_nonasymptotic_bounds_at hd ha hregω
      (fun n ↦ hUnorm n ω) htotω hmaxω halignω htrω hmomω hδ0 hδ4)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (hN n hn).2.1 h4δ_lt
  · obtain ⟨hδ0, hδ4, _, herank_lt⟩ := collapse_delta_margin hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (eventually_nonasymptotic_bounds_at hd ha hregω
      (fun n ↦ hUnorm n ω) htotω hmaxω halignω htrω hmomω hδ0 hδ4)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (hN n hn).2.2.1 herank_lt

end StochasticCollapse

/-! ### 4. Spectral Weight Collapse (Corollary 1) -/

section WeightCollapse

/-- **Spectral Weight Monotonicity Bound**: for any positive-semidefinite matrix `B` and
nonnegative-weight unit-direction jump matrix `J = rangeJumpMatrix m θ v` with `0 < J.trace`,
`matrixSpectralWeight (B + J) hd ≤ Real.exp (- (1 - (1 - topEigenvalue J hd / J.trace)) * J.trace)`.
-/
theorem matrixSpectralWeight_le_exp_sub_one_sub {d : ℕ} (hd : 0 < d)
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosSemidef) (m : ℕ) (θ : ℕ → ℝ)
    (v : ℕ → EuclideanSpace ℝ (Fin d)) (hθv : ∀ k < m, 0 ≤ θ k ∧ ‖v k‖ = 1)
    (hJtr : 0 < (rangeJumpMatrix m θ v).trace) :
    matrixSpectralWeight (B + rangeJumpMatrix m θ v) hd ≤
      Real.exp (- (1 - (1 - topEigenvalue (rangeJumpMatrix m θ v) hd /
        (rangeJumpMatrix m θ v).trace)) * (rangeJumpMatrix m θ v).trace) := by
  let J := rangeJumpMatrix m θ v
  have hJ : J.PosSemidef := posSemidef_rangeJumpMatrix (fun k hk ↦ (hθv k hk).1) v
  rw [matrixSpectralWeight_eq_exp]
  have htop_le : topEigenvalue J hd ≤ topEigenvalue (B + J) hd :=
    topEigenvalue_posSemidef_le_add hJ.isHermitian hB hd
  have hsub : 1 - (1 - topEigenvalue J hd / J.trace) = topEigenvalue J hd / J.trace := by ring
  rw [neg_mul, hsub, div_mul_cancel₀ _ hJtr.ne']
  exact Real.exp_le_exp.mpr (neg_le_neg htop_le)

/-- **Weight Collapse in Probability**: under the hypotheses of
`stochastic_spectral_collapse_in_prob`, `matrixSpectralWeight (Q n ω) (hd n)` converges in
probability to `0`. -/
theorem weight_collapse_in_prob {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω)
    (d : ℕ → ℕ) (hd : ∀ n, 0 < d n)
    (B : ∀ n, Ω → Matrix (Fin (d n)) (Fin (d n)) ℝ)
    (M : ℕ → Ω → ℕ)
    (θ : ℕ → Ω → ℕ → ℝ)
    (v : ∀ n, Ω → ℕ → EuclideanSpace ℝ (Fin (d n)))
    (hreg : ∀ n, ∀ᵐ ω ∂P,
      (B n ω).PosSemidef ∧ (∀ k < M n ω, 0 ≤ θ n ω k ∧ ‖v n ω k‖ = 1))
    (a : ℕ → ℝ) (ha : Filter.Tendsto a Filter.atTop Filter.atTop)
    (htotal : MeasureTheory.TendstoInMeasure P
      (fun n ω ↦ (∑ k ∈ Finset.range (M n ω), θ n ω k) / a n) Filter.atTop (fun _ ↦ (1 : ℝ)))
    (hmax : MeasureTheory.TendstoInMeasure P
      (fun n ω ↦ maxJumpMagnitude (M n ω) (θ n ω) / a n) Filter.atTop (fun _ ↦ (0 : ℝ)))
    (halign : ∃ U : ∀ n, Ω → EuclideanSpace ℝ (Fin (d n)),
      (∀ n ω, ‖U n ω‖ = 1) ∧
      MeasureTheory.TendstoInMeasure P
        (fun n ω ↦ (∑ k ∈ Finset.range (M n ω),
          θ n ω k * (1 - @inner ℝ _ _ (v n ω k) (U n ω) ^ 2)) / a n)
        Filter.atTop (fun _ ↦ (0 : ℝ)))
    (htraceB : MeasureTheory.TendstoInMeasure P
      (fun n ω ↦ (B n ω).trace / a n) Filter.atTop (fun _ ↦ (0 : ℝ)))
    (hmomentB : MeasureTheory.TendstoInMeasure P
      (fun n ω ↦ (B n ω * B n ω).trace / (a n ^ 2)) Filter.atTop (fun _ ↦ (0 : ℝ))) :
    let Q : ∀ n, Ω → Matrix (Fin (d n)) (Fin (d n)) ℝ :=
      fun n ω ↦ B n ω + rangeJumpMatrix (M n ω) (θ n ω) (v n ω)
    MeasureTheory.TendstoInMeasure P
      (fun n ω ↦ matrixSpectralWeight (Q n ω) (hd n)) Filter.atTop (fun _ ↦ (0 : ℝ)) := by
  intro Q
  obtain ⟨U, hUnorm, halign_lim⟩ := halign
  refine tendstoInMeasure_const_of_bad P _ 0 fun ε hε ↦ ?_
  obtain ⟨N, Bad, hBad, hbound⟩ := exists_bad_nonasymptotic_bounds P d hd B M θ v U hreg hUnorm
    a ha htotal hmax halign_lim htraceB hmomentB (by norm_num : (0 : ℝ) < 1 / 6)
    (by norm_num : (1 / 6 : ℝ) < 1 / 4) (- 2 * Real.log ε + 2)
  refine ⟨N, Bad, hBad, fun n hn ω hω ↦ ?_⟩
  obtain ⟨halog, _, _, _, htop_ge⟩ := hbound n hn ω hω
  have hcoeff : (1 / 2 : ℝ) * a n = (1 - 3 * (1 / 6 : ℝ)) * a n := by ring
  have htop_ge' : (1 / 2 : ℝ) * a n ≤ topEigenvalue (Q n ω) (hd n) := hcoeff ▸ htop_ge
  have hneg_lt : - topEigenvalue (Q n ω) (hd n) < Real.log ε := by linarith
  have hw_pos : 0 < matrixSpectralWeight (Q n ω) (hd n) := by
    rw [matrixSpectralWeight_eq_exp]
    exact Real.exp_pos _
  have hw_lt : matrixSpectralWeight (Q n ω) (hd n) < ε := by
    rw [matrixSpectralWeight_eq_exp, ← Real.exp_log hε]
    exact Real.exp_lt_exp.mpr hneg_lt
  rw [sub_zero, abs_of_pos hw_pos]
  exact hw_lt

/-- **Weight Collapse Almost Surely**: under the hypotheses of `stochastic_spectral_collapse_ae`,
`matrixSpectralWeight (Q n ω) (hd n)` converges almost surely to `0`. -/
theorem weight_collapse_ae {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω)
    (d : ℕ → ℕ) (hd : ∀ n, 0 < d n)
    (B : ∀ n, Ω → Matrix (Fin (d n)) (Fin (d n)) ℝ)
    (M : ℕ → Ω → ℕ)
    (θ : ℕ → Ω → ℕ → ℝ)
    (v : ∀ n, Ω → ℕ → EuclideanSpace ℝ (Fin (d n)))
    (hreg : ∀ n, ∀ᵐ ω ∂P,
      (B n ω).PosSemidef ∧ (∀ k < M n ω, 0 ≤ θ n ω k ∧ ‖v n ω k‖ = 1))
    (a : ℕ → ℝ) (ha : Filter.Tendsto a Filter.atTop Filter.atTop)
    (htotal : ∀ᵐ ω ∂P, Filter.Tendsto
      (fun n ↦ (∑ k ∈ Finset.range (M n ω), θ n ω k) / a n) Filter.atTop (𝓝 1))
    (hmax : ∀ᵐ ω ∂P, Filter.Tendsto
      (fun n ↦ maxJumpMagnitude (M n ω) (θ n ω) / a n) Filter.atTop (𝓝 0))
    (halign : ∃ U : ∀ n, Ω → EuclideanSpace ℝ (Fin (d n)),
      (∀ n ω, ‖U n ω‖ = 1) ∧
      ∀ᵐ ω ∂P, Filter.Tendsto
        (fun n ↦ (∑ k ∈ Finset.range (M n ω),
          θ n ω k * (1 - @inner ℝ _ _ (v n ω k) (U n ω) ^ 2)) / a n)
        Filter.atTop (𝓝 0))
    (htraceB : ∀ᵐ ω ∂P, Filter.Tendsto
      (fun n ↦ (B n ω).trace / a n) Filter.atTop (𝓝 0))
    (hmomentB : ∀ᵐ ω ∂P, Filter.Tendsto
      (fun n ↦ (B n ω * B n ω).trace / (a n ^ 2)) Filter.atTop (𝓝 0)) :
    let Q : ∀ n, Ω → Matrix (Fin (d n)) (Fin (d n)) ℝ :=
      fun n ω ↦ B n ω + rangeJumpMatrix (M n ω) (θ n ω) (v n ω)
    ∀ᵐ ω ∂P, Filter.Tendsto
      (fun n ↦ matrixSpectralWeight (Q n ω) (hd n)) Filter.atTop (𝓝 0) := by
  intro Q
  obtain ⟨U, hUnorm, halign_ae⟩ := halign
  filter_upwards [MeasureTheory.ae_all_iff.mpr hreg, htotal, hmax, halign_ae, htraceB, hmomentB]
    with ω hregω htotω hmaxω halignω htrω hmomω
  have hev := eventually_nonasymptotic_bounds_at hd ha hregω (fun n ↦ hUnorm n ω)
    htotω hmaxω halignω htrω hmomω (by norm_num : (0 : ℝ) < 1 / 6)
    (by norm_num : (1 / 6 : ℝ) < 1 / 4)
  have hev_top : ∀ᶠ n in Filter.atTop, (1 / 2 : ℝ) * a n ≤ topEigenvalue (Q n ω) (hd n) := by
    refine hev.mono fun n hn ↦ ?_
    have hcoeff : (1 / 2 : ℝ) * a n = (1 - 3 * (1 / 6 : ℝ)) * a n := by ring
    exact hcoeff ▸ hn.2.2.2
  have hhalf_atTop : Filter.Tendsto (fun n ↦ (1 / 2 : ℝ) * a n) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num) ha
  have htop_atTop : Filter.Tendsto
      (fun n ↦ topEigenvalue (Q n ω) (hd n)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono' Filter.atTop hev_top hhalf_atTop
  have hneg_atBot : Filter.Tendsto
      (fun n ↦ - topEigenvalue (Q n ω) (hd n)) Filter.atTop Filter.atBot :=
    Filter.tendsto_neg_atTop_atBot.comp htop_atTop
  simp_rw [matrixSpectralWeight_eq_exp]
  exact Real.tendsto_exp_atBot.comp hneg_atBot

end WeightCollapse

/-! ### 5. Jump-Diffusion Integral Specialization -/

section JumpDiffusionSpecialization

private lemma pathwiseQuadCov_eq_add_rangeJumpMatrix {Ω : Type*} {d : ℕ} (hd : 0 < d)
    (σ : ℝ → Ω → Matrix (Fin d) (Fin d) ℝ) (M : Ω → ℕ)
    (ΔY : Ω → ℕ → EuclideanSpace ℝ (Fin d)) (T : ℝ) (ω : Ω) :
    pathwiseQuadCov σ M ΔY T ω =
      pathwiseDiffusionCov σ T ω +
        rangeJumpMatrix (M ω) (fun k ↦ ‖ΔY ω k‖ ^ 2) (fun k ↦ normalizedDir hd (ΔY ω k)) := by
  have hquad : pathwiseQuadCov σ M ΔY T ω = pathwiseDiffusionCov σ T ω + pathwiseJumpCov M ΔY ω :=
    rfl
  rw [hquad, rangeJumpMatrix_eq_jumpMatrix, ← pathwiseJumpCov_eq_jumpMatrix hd M ΔY ω]

/-- **Jump-Diffusion Spectral Collapse (Convergence in Probability)**: specialization of
`stochastic_spectral_collapse_in_prob` to the pathwise jump-diffusion quadratic covariation
`Q n ω = pathwiseQuadCov (σ n) (M n) (ΔY n) T ω` over `[0, T]` (`0 ≤ T`). -/
theorem jumpDiffusion_spectral_collapse_in_prob {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω)
    (d : ℕ → ℕ) (hd : ∀ n, 0 < d n)
    (T : ℝ) (hT : 0 ≤ T)
    (σ : ∀ n, ℝ → Ω → Matrix (Fin (d n)) (Fin (d n)) ℝ)
    (M : ℕ → Ω → ℕ)
    (ΔY : ∀ n, Ω → ℕ → EuclideanSpace ℝ (Fin (d n)))
    (hint : ∀ n, ∀ᵐ ω ∂P, ∀ i j,
      IntervalIntegrable (fun t ↦ (σ n t ω * (σ n t ω)ᵀ) i j) MeasureTheory.volume 0 T)
    (a : ℕ → ℝ) (ha : Filter.Tendsto a Filter.atTop Filter.atTop)
    (htotal : MeasureTheory.TendstoInMeasure P
      (fun n ω ↦ (∑ k ∈ Finset.range (M n ω), ‖ΔY n ω k‖ ^ 2) / a n)
      Filter.atTop (fun _ ↦ (1 : ℝ)))
    (hmax : MeasureTheory.TendstoInMeasure P
      (fun n ω ↦ maxJumpMagnitude (M n ω) (fun k ↦ ‖ΔY n ω k‖ ^ 2) / a n)
      Filter.atTop (fun _ ↦ (0 : ℝ)))
    (halign : ∃ U : ∀ n, Ω → EuclideanSpace ℝ (Fin (d n)),
      (∀ n ω, ‖U n ω‖ = 1) ∧
      MeasureTheory.TendstoInMeasure P
        (fun n ω ↦ (∑ k ∈ Finset.range (M n ω),
          ‖ΔY n ω k‖ ^ 2 *
            (1 - @inner ℝ _ _ (normalizedDir (hd n) (ΔY n ω k)) (U n ω) ^ 2)) / a n)
        Filter.atTop (fun _ ↦ (0 : ℝ)))
    (htraceB : MeasureTheory.TendstoInMeasure P
      (fun n ω ↦ (pathwiseDiffusionCov (σ n) T ω).trace / a n) Filter.atTop (fun _ ↦ (0 : ℝ)))
    (hmomentB : MeasureTheory.TendstoInMeasure P
      (fun n ω ↦ (pathwiseDiffusionCov (σ n) T ω * pathwiseDiffusionCov (σ n) T ω).trace /
        (a n ^ 2))
      Filter.atTop (fun _ ↦ (0 : ℝ))) :
    let Q : ∀ n, Ω → Matrix (Fin (d n)) (Fin (d n)) ℝ :=
      fun n ω ↦ pathwiseQuadCov (σ n) (M n) (ΔY n) T ω
    MeasureTheory.TendstoInMeasure P
      (fun n ω ↦ topEigenvalue (Q n ω) (hd n) / (Q n ω).trace) Filter.atTop (fun _ ↦ (1 : ℝ)) ∧
    MeasureTheory.TendstoInMeasure P
      (fun n ω ↦ effectiveRank (Q n ω)) Filter.atTop (fun _ ↦ (1 : ℝ)) := by
  intro Q
  have hreg : ∀ n, ∀ᵐ ω ∂P,
      (pathwiseDiffusionCov (σ n) T ω).PosSemidef ∧
        (∀ k < M n ω, 0 ≤ ‖ΔY n ω k‖ ^ 2 ∧ ‖normalizedDir (hd n) (ΔY n ω k)‖ = 1) := by
    intro n
    filter_upwards [hint n] with ω hintω
    exact ⟨posSemidef_pathwiseDiffusionCov hT hintω,
      fun k _ ↦ ⟨sq_nonneg _, norm_normalizedDir (hd n) (ΔY n ω k)⟩⟩
  have hres := stochastic_spectral_collapse_in_prob P d hd
    (fun n ω ↦ pathwiseDiffusionCov (σ n) T ω) M
    (fun n ω k ↦ ‖ΔY n ω k‖ ^ 2) (fun n ω k ↦ normalizedDir (hd n) (ΔY n ω k))
    hreg a ha htotal hmax halign htraceB hmomentB
  have hQeq : (fun n ω ↦ pathwiseDiffusionCov (σ n) T ω +
      rangeJumpMatrix (M n ω) (fun k ↦ ‖ΔY n ω k‖ ^ 2)
        (fun k ↦ normalizedDir (hd n) (ΔY n ω k))) = Q := by
    ext n ω i j
    exact congrFun (congrFun (pathwiseQuadCov_eq_add_rangeJumpMatrix
      (hd n) (σ n) (M n) (ΔY n) T ω).symm i) j
  exact hQeq ▸ hres

/-- **Jump-Diffusion Spectral Collapse (Almost Sure Convergence)**: specialization of
`stochastic_spectral_collapse_ae` to the pathwise jump-diffusion quadratic covariation
`Q n ω = pathwiseQuadCov (σ n) (M n) (ΔY n) T ω` over `[0, T]` (`0 ≤ T`). -/
theorem jumpDiffusion_spectral_collapse_ae {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω)
    (d : ℕ → ℕ) (hd : ∀ n, 0 < d n)
    (T : ℝ) (hT : 0 ≤ T)
    (σ : ∀ n, ℝ → Ω → Matrix (Fin (d n)) (Fin (d n)) ℝ)
    (M : ℕ → Ω → ℕ)
    (ΔY : ∀ n, Ω → ℕ → EuclideanSpace ℝ (Fin (d n)))
    (hint : ∀ n, ∀ᵐ ω ∂P, ∀ i j,
      IntervalIntegrable (fun t ↦ (σ n t ω * (σ n t ω)ᵀ) i j) MeasureTheory.volume 0 T)
    (a : ℕ → ℝ) (ha : Filter.Tendsto a Filter.atTop Filter.atTop)
    (htotal : ∀ᵐ ω ∂P, Filter.Tendsto
      (fun n ↦ (∑ k ∈ Finset.range (M n ω), ‖ΔY n ω k‖ ^ 2) / a n)
      Filter.atTop (𝓝 1))
    (hmax : ∀ᵐ ω ∂P, Filter.Tendsto
      (fun n ↦ maxJumpMagnitude (M n ω) (fun k ↦ ‖ΔY n ω k‖ ^ 2) / a n)
      Filter.atTop (𝓝 0))
    (halign : ∃ U : ∀ n, Ω → EuclideanSpace ℝ (Fin (d n)),
      (∀ n ω, ‖U n ω‖ = 1) ∧
      ∀ᵐ ω ∂P, Filter.Tendsto
        (fun n ↦ (∑ k ∈ Finset.range (M n ω),
          ‖ΔY n ω k‖ ^ 2 *
            (1 - @inner ℝ _ _ (normalizedDir (hd n) (ΔY n ω k)) (U n ω) ^ 2)) / a n)
        Filter.atTop (𝓝 0))
    (htraceB : ∀ᵐ ω ∂P, Filter.Tendsto
      (fun n ↦ (pathwiseDiffusionCov (σ n) T ω).trace / a n) Filter.atTop (𝓝 0))
    (hmomentB : ∀ᵐ ω ∂P, Filter.Tendsto
      (fun n ↦ (pathwiseDiffusionCov (σ n) T ω * pathwiseDiffusionCov (σ n) T ω).trace /
        (a n ^ 2))
      Filter.atTop (𝓝 0)) :
    let Q : ∀ n, Ω → Matrix (Fin (d n)) (Fin (d n)) ℝ :=
      fun n ω ↦ pathwiseQuadCov (σ n) (M n) (ΔY n) T ω
    ∀ᵐ ω ∂P,
      Filter.Tendsto
        (fun n ↦ topEigenvalue (Q n ω) (hd n) / (Q n ω).trace) Filter.atTop (𝓝 1) ∧
      Filter.Tendsto
        (fun n ↦ effectiveRank (Q n ω)) Filter.atTop (𝓝 1) := by
  intro Q
  have hreg : ∀ n, ∀ᵐ ω ∂P,
      (pathwiseDiffusionCov (σ n) T ω).PosSemidef ∧
        (∀ k < M n ω, 0 ≤ ‖ΔY n ω k‖ ^ 2 ∧ ‖normalizedDir (hd n) (ΔY n ω k)‖ = 1) := by
    intro n
    filter_upwards [hint n] with ω hintω
    exact ⟨posSemidef_pathwiseDiffusionCov hT hintω,
      fun k _ ↦ ⟨sq_nonneg _, norm_normalizedDir (hd n) (ΔY n ω k)⟩⟩
  have hres := stochastic_spectral_collapse_ae P d hd
    (fun n ω ↦ pathwiseDiffusionCov (σ n) T ω) M
    (fun n ω k ↦ ‖ΔY n ω k‖ ^ 2) (fun n ω k ↦ normalizedDir (hd n) (ΔY n ω k))
    hreg a ha htotal hmax halign htraceB hmomentB
  have hQeq : (fun n ω ↦ pathwiseDiffusionCov (σ n) T ω +
      rangeJumpMatrix (M n ω) (fun k ↦ ‖ΔY n ω k‖ ^ 2)
        (fun k ↦ normalizedDir (hd n) (ΔY n ω k))) = Q := by
    ext n ω i j
    exact congrFun (congrFun (pathwiseQuadCov_eq_add_rangeJumpMatrix
      (hd n) (σ n) (M n) (ΔY n) T ω).symm i) j
  exact hQeq ▸ hres

end JumpDiffusionSpecialization

end Papers.arxiv_2606_25810
