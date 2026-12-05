module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Labouriau, "From Coefficients to
   Distributions: De~Moivre and the Operational View of Probability", arXiv:2605.25227 (v1),
   https://arxiv.org/abs/2605.25227v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_25227.BulkRiemann
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Schwartz
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Distributional De Moivre--Laplace Limit Theorem and Uniform Convergence on Schwartz Space

This module formalizes Section 3 ("De Moivre's theorem in distributional language"), Section 4
("Enlarging the probe family") convergence corollaries, Section 2 interval-indicator convergence
(Corollaries 3--5), and Appendix A Step 4 ("Conclusion") of R. Labouriau, *"From Coefficients to
Distributions: De Moivre and the Operational View of Probability"* (`arXiv:2605.25227v1`):

1. **Gaussian tail estimate** (`abs_standardGaussianPairing_sub_intervalIntegral_le`):
   `|standardGaussianPairing φ - (1 / √(2 * π)) * ∫ x in (-M)..M, φ x * exp (-x^2 / 2)| ≤
     SchwartzMap.seminorm ℝ 2 0 φ / M^2`.
2. **Master quantitative seminorm bound**
   (`abs_standardizedBinomialPairing_sub_standardGaussianPairing_le`): explicit non-asymptotic bound
   on `|⟨T_n, φ⟩ - ⟨T_𝓝, φ⟩|` in terms of `SchwartzMap.seminorm ℝ 0 0 φ`,
   `SchwartzMap.seminorm ℝ 0 1 φ`, and `SchwartzMap.seminorm ℝ 2 0 φ`.
3. **Proposition (De Moivre--Laplace, distributional form)** (`deMoivre_laplace_distributional`,
   `tendsto_standardizedBinomialCLM_apply`): for every `p ∈ (0, 1)` and `φ ∈ 𝓢(ℝ, ℝ)`,
   `⟨T_n, φ⟩ → ⟨T_𝓝, φ⟩` as `n → ∞`.
4. **Uniform convergence on von Neumann bounded subsets & strong-dual convergence**
   (`tendstoUniformlyOn_standardizedBinomialCLM_of_isVonNBounded`,
   `tendsto_standardizedBinomialCLM`): uniform convergence on every bounded subset `B ⊆ 𝓢(ℝ, ℝ)`
   and convergence `T_n → T_𝓝` in the strong dual `𝓢(ℝ, ℝ) →L[ℝ] ℝ`.
5. **Convergence in weak-* and complex tempered distributional topologies**
   (`tendsto_standardizedBinomialDist`, `tendsto_standardizedBinomialTemperedDist`): `T_n → T_𝓝` in
   `𝓢(ℝ, ℝ) →Lₚₜ[ℝ] ℝ` and in complex tempered distributions `𝓢'(ℝ, ℂ)`.
6. **De Moivre's interval-indicator and `s`-`σ` convergence** (`tendsto_intervalIndicatorProbe`,
   `tendsto_symmetricSigmaProbe`): convergence of `⟨T_n, 1_{[a, b]}⟩` and `⟨T_n, 1_{[-s, s]}⟩` to
   the Gaussian integral `(1 / √(2 * π)) * ∫ x in a..b, exp (-x^2 / 2)`.
7. **Weak-moment and regularized characteristic-function convergence**
   (`tendsto_weakMomentPairing_standardizedBinomial`,
   `tendsto_regularizedCharFun_standardizedBinomial`) and the symmetric `p = 1 / 2` non-vacuity
   witness on the nonzero Hermite Schwartz function `TauCeti.hermiteSchwartzMap 0`
   (`deMoivre_laplace_distributional_symmetric_witness`).
-/

public section

namespace Papers.arxiv_2605_25227

open Filter MeasureTheory ProbabilityTheory Real SchwartzMap Set
open scoped Complex ENNReal NNReal ProbabilityTheory PointwiseConvergenceCLM SchwartzMap Topology
  unitInterval

/-! ### Step 4a: Gaussian Tail Estimate -/

private theorem intervalIntegral_gaussian_eq_setIntegral_gaussianReal {M : ℝ} (hM : 0 < M)
    (φ : 𝓢(ℝ, ℝ)) :
    (1 / Real.sqrt (2 * Real.pi)) * ∫ x in (-M)..M, φ x * Real.exp (-x ^ 2 / 2) =
      ∫ x in Set.Ioc (-M) M, φ x ∂(gaussianReal 0 1) := by
  have hle : -M ≤ M := by linarith
  rw [intervalIntegral.integral_of_le hle, ← MeasureTheory.integral_indicator measurableSet_Ioc]
  have hind :
      (fun x : ℝ ↦ (Set.Ioc (-M) M).indicator (fun y ↦ φ y * Real.exp (-y ^ 2 / 2)) x) =
        fun x : ℝ ↦ ((Set.Ioc (-M) M).indicator φ x) * Real.exp (-x ^ 2 / 2) := by
    ext x
    by_cases hx : x ∈ Set.Ioc (-M) M <;> simp [hx]
  rw [hind, ← standardGaussianPairing_apply,
    standardGaussianPairing_eq_integral_gaussianReal,
    MeasureTheory.integral_indicator measurableSet_Ioc]

/-- **Gaussian tail estimate**: for every `M > 0` and `φ ∈ 𝓢(ℝ, ℝ)`,
`|standardGaussianPairing φ - (1 / √(2 * π)) * ∫ x in (-M)..M, φ x * exp (-x^2 / 2)| ≤
  SchwartzMap.seminorm ℝ 2 0 φ / M^2`. -/
theorem abs_standardGaussianPairing_sub_intervalIntegral_le {M : ℝ} (hM : 0 < M)
    (φ : 𝓢(ℝ, ℝ)) :
    |standardGaussianPairing φ -
        (1 / Real.sqrt (2 * Real.pi)) * ∫ x in (-M)..M, φ x * Real.exp (-x ^ 2 / 2)| ≤
      SchwartzMap.seminorm ℝ 2 0 φ / M ^ 2 := by
  have hM2_pos : 0 < M ^ 2 := sq_pos_of_pos hM
  rw [standardGaussianPairing_eq_integral_gaussianReal,
    intervalIntegral_gaussian_eq_setIntegral_gaussianReal hM φ]
  have hcompl :=
    MeasureTheory.integral_add_compl (s := Set.Ioc (-M) M) measurableSet_Ioc
      (φ.integrable (μ := gaussianReal 0 1))
  have hsub :
      (∫ x : ℝ, φ x ∂(gaussianReal 0 1)) - ∫ x in Set.Ioc (-M) M, φ x ∂(gaussianReal 0 1) =
        ∫ x in (Set.Ioc (-M) M)ᶜ, φ x ∂(gaussianReal 0 1) := by
    linarith
  rw [hsub, ← MeasureTheory.integral_indicator measurableSet_Ioc.compl]
  calc |∫ x : ℝ, ((Set.Ioc (-M) M)ᶜ).indicator (⇑φ) x ∂(gaussianReal 0 1)|
      ≤ ∫ x : ℝ, |((Set.Ioc (-M) M)ᶜ).indicator (⇑φ) x| ∂(gaussianReal 0 1) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _ : ℝ, (SchwartzMap.seminorm ℝ 2 0 φ / M ^ 2) ∂(gaussianReal 0 1) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
          (integrable_const _) (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp only
        by_cases hx : x ∈ (Set.Ioc (-M) M)ᶜ
        · rw [Set.indicator_of_mem hx]
          have hx_abs : M ≤ |x| := by
            rw [Set.mem_compl_iff, Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
            rcases hx with hx | hx
            · rw [abs_of_neg (by linarith)]
              linarith
            · rw [abs_of_pos (hM.trans hx)]
              exact hx.le
          have hx_sq : M ^ 2 ≤ |x| ^ 2 :=
            sq_le_sq.mpr (by rwa [abs_of_pos hM, abs_abs])
          have hsem : |x| ^ 2 * |φ x| ≤ SchwartzMap.seminorm ℝ 2 0 φ := by
            simpa [Real.norm_eq_abs] using SchwartzMap.norm_pow_mul_le_seminorm ℝ φ 2 x
          rw [le_div_iff₀ hM2_pos]
          calc |φ x| * M ^ 2 = M ^ 2 * |φ x| := mul_comm _ _
            _ ≤ |x| ^ 2 * |φ x| := mul_le_mul_of_nonneg_right hx_sq (abs_nonneg _)
            _ ≤ SchwartzMap.seminorm ℝ 2 0 φ := hsem
        · rw [Set.indicator_of_notMem hx, abs_zero]
          exact div_nonneg (apply_nonneg _ _) hM2_pos.le
    _ = SchwartzMap.seminorm ℝ 2 0 φ / M ^ 2 := by
        simp

/-! ### Step 4b: Master Quantitative Seminorm Bound -/

/-- **Master quantitative seminorm bound for the distributional De Moivre--Laplace approximation**:
whenever `max 1 M ≤ √(n * p * (1 - p))`, the pairing discrepancy
`|standardizedBinomialPairing n p φ - standardGaussianPairing φ|` is bounded explicitly by the
Schwartz seminorms `(0, 0)`, `(0, 1)`, and `(2, 0)`. -/
theorem abs_standardizedBinomialPairing_sub_standardGaussianPairing_le {n : ℕ}
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {M : ℝ} (hM : 0 < M)
    (hσ1 : 1 ≤ Real.sqrt ((n : ℝ) * (p : ℝ) * (1 - (p : ℝ))))
    (hσM : M ≤ Real.sqrt ((n : ℝ) * (p : ℝ) * (1 - (p : ℝ)))) (φ : 𝓢(ℝ, ℝ)) :
    |standardizedBinomialPairing n p φ - standardGaussianPairing φ| ≤
      (SchwartzMap.seminorm ℝ 0 0 φ + SchwartzMap.seminorm ℝ 2 0 φ) / M ^ 2 +
        ((10000 * (2 * M + 1) + 2 * M + 3) * SchwartzMap.seminorm ℝ 0 0 φ +
            (2 * M + 1) * SchwartzMap.seminorm ℝ 0 1 φ) /
          Real.sqrt ((n : ℝ) * (p : ℝ) * (1 - (p : ℝ))) := by
  have hn : 1 ≤ n := by
    by_contra hnot
    have hn0 : n = 0 := by omega
    simp [hn0] at hσ1
    linarith
  have hsplit := standardizedBinomialPairing_eq_bulk_add_tail n p M φ
  have htail := abs_sum_tail_binomialWeight_mul_le hn hp0 hp1 hM φ
  have hbulk :=
    abs_sum_bulk_binomialWeight_sub_intervalIntegral_le_div_sqrt hp0 hp1 hM hσ1 hσM φ
  have hgauss := abs_standardGaussianPairing_sub_intervalIntegral_le hM φ
  set S_bulk := ∑ k ∈ bulkIndices n p M, binomialWeight n p k * φ (standardizedArg n p k)
  set S_tail := ∑ k ∈ tailIndices n p M, binomialWeight n p k * φ (standardizedArg n p k)
  set I_M := (1 / Real.sqrt (2 * Real.pi)) * ∫ x in (-M)..M, φ x * Real.exp (-x ^ 2 / 2)
  have hdecomp :
      standardizedBinomialPairing n p φ - standardGaussianPairing φ =
        (S_tail + (I_M - standardGaussianPairing φ)) + (S_bulk - I_M) := by
    rw [hsplit]
    ring
  rw [hdecomp]
  calc |(S_tail + (I_M - standardGaussianPairing φ)) + (S_bulk - I_M)|
      ≤ |S_tail + (I_M - standardGaussianPairing φ)| + |S_bulk - I_M| :=
        abs_add_le _ _
    _ ≤ (|S_tail| + |standardGaussianPairing φ - I_M|) + |S_bulk - I_M| := by
        have h1 : |S_tail + (I_M - standardGaussianPairing φ)| ≤
            |S_tail| + |standardGaussianPairing φ - I_M| := by
          rw [abs_sub_comm (standardGaussianPairing φ) I_M]
          exact abs_add_le _ _
        linarith
    _ ≤ (SchwartzMap.seminorm ℝ 0 0 φ / M ^ 2 + SchwartzMap.seminorm ℝ 2 0 φ / M ^ 2) +
          ((10000 * (2 * M + 1) + 2 * M + 3) * SchwartzMap.seminorm ℝ 0 0 φ +
              (2 * M + 1) * SchwartzMap.seminorm ℝ 0 1 φ) /
            Real.sqrt ((n : ℝ) * (p : ℝ) * (1 - (p : ℝ))) :=
        add_le_add (add_le_add htail hgauss) hbulk
    _ = (SchwartzMap.seminorm ℝ 0 0 φ + SchwartzMap.seminorm ℝ 2 0 φ) / M ^ 2 +
          ((10000 * (2 * M + 1) + 2 * M + 3) * SchwartzMap.seminorm ℝ 0 0 φ +
              (2 * M + 1) * SchwartzMap.seminorm ℝ 0 1 φ) /
            Real.sqrt ((n : ℝ) * (p : ℝ) * (1 - (p : ℝ))) := by
        ring

private theorem exists_nat_abs_standardizedBinomialPairing_sub_lt {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {r00 r01 r20 : ℝ}
    (hr00 : 0 ≤ r00) (hr01 : 0 ≤ r01) (hr20 : 0 ≤ r20) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ φ : 𝓢(ℝ, ℝ),
      SchwartzMap.seminorm ℝ 0 0 φ ≤ r00 →
      SchwartzMap.seminorm ℝ 0 1 φ ≤ r01 →
      SchwartzMap.seminorm ℝ 2 0 φ ≤ r20 →
      |standardizedBinomialPairing n p φ - standardGaussianPairing φ| < ε := by
  have hε2 : 0 < ε / 2 := half_pos hε
  let A : ℝ := r00 + r20
  have hA_nonneg : 0 ≤ A := add_nonneg hr00 hr20
  let M : ℝ := Real.sqrt ((A + 1) / (ε / 2)) + 1
  have hM_ge_one : 1 ≤ M := by
    dsimp only [M]
    linarith [Real.sqrt_nonneg ((A + 1) / (ε / 2))]
  have hM_pos : 0 < M := zero_lt_one.trans_le hM_ge_one
  have hM_gt_sqrt : Real.sqrt ((A + 1) / (ε / 2)) < M := by
    dsimp only [M]
    linarith
  have hM2_gt : (A + 1) / (ε / 2) < M ^ 2 := by
    have hnonneg : 0 ≤ (A + 1) / (ε / 2) := by positivity
    calc (A + 1) / (ε / 2)
        = (Real.sqrt ((A + 1) / (ε / 2))) ^ 2 := (Real.sq_sqrt hnonneg).symm
      _ < M ^ 2 := sq_lt_sq.mpr (by
          rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hM_pos]
          exact hM_gt_sqrt)
  have htail_lt : A / M ^ 2 < ε / 2 := by
    have hM2_pos : 0 < M ^ 2 := sq_pos_of_pos hM_pos
    rw [div_lt_iff₀ hM2_pos]
    have h1 : A + 1 < M ^ 2 * (ε / 2) := (div_lt_iff₀ hε2).mp hM2_gt
    linarith
  let C : ℝ := (10000 * (2 * M + 1) + 2 * M + 3) * r00 + (2 * M + 1) * r01
  have hC_nonneg : 0 ≤ C := by
    dsimp only [C]
    positivity
  let K : ℝ := max M ((C + 1) / (ε / 2))
  have hKM : M ≤ K := le_max_left _ _
  have hK1 : 1 ≤ K := hM_ge_one.trans hKM
  have hK_pos : 0 < K := zero_lt_one.trans_le hK1
  have hKε : (C + 1) / (ε / 2) ≤ K := le_max_right _ _
  have hpq_pos : 0 < (p : ℝ) * (1 - (p : ℝ)) := mul_pos hp0 (sub_pos.mpr hp1)
  refine ⟨Nat.ceil (K ^ 2 / ((p : ℝ) * (1 - (p : ℝ)))) + 1,
    fun n hn φ hφ00 hφ01 hφ20 ↦ ?_⟩
  set sd : ℝ := Real.sqrt ((n : ℝ) * (p : ℝ) * (1 - (p : ℝ)))
  have hK_lt_sd : K < sd := by
    have h1 : K ^ 2 / ((p : ℝ) * (1 - (p : ℝ))) < (n : ℝ) := by
      calc K ^ 2 / ((p : ℝ) * (1 - (p : ℝ)))
          ≤ (Nat.ceil (K ^ 2 / ((p : ℝ) * (1 - (p : ℝ)))) : ℝ) := Nat.le_ceil _
        _ < (n : ℝ) := by exact_mod_cast (show Nat.ceil _ < n by omega)
    have h2 : K ^ 2 < (n : ℝ) * (p : ℝ) * (1 - (p : ℝ)) := by
      have := (div_lt_iff₀ hpq_pos).mp h1
      linarith
    rw [← Real.sqrt_sq hK_pos.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg K) h2
  have hσ1 : 1 ≤ sd := hK1.trans hK_lt_sd.le
  have hσM : M ≤ sd := hKM.trans hK_lt_sd.le
  have hmaster :=
    abs_standardizedBinomialPairing_sub_standardGaussianPairing_le hp0 hp1 hM_pos hσ1 hσM φ
  have hnum1 :
      (SchwartzMap.seminorm ℝ 0 0 φ + SchwartzMap.seminorm ℝ 2 0 φ) / M ^ 2 ≤ A / M ^ 2 := by
    dsimp only [A]
    exact div_le_div_of_nonneg_right (add_le_add hφ00 hφ20) (sq_nonneg M)
  have hnum2 :
      ((10000 * (2 * M + 1) + 2 * M + 3) * SchwartzMap.seminorm ℝ 0 0 φ +
          (2 * M + 1) * SchwartzMap.seminorm ℝ 0 1 φ) / sd ≤ C / sd := by
    dsimp only [C]
    refine div_le_div_of_nonneg_right ?_ (zero_lt_one.trans_le hσ1).le
    refine add_le_add
      (mul_le_mul_of_nonneg_left hφ00 (by positivity))
      (mul_le_mul_of_nonneg_left hφ01 (by positivity))
  have hbulk_lt : C / sd < ε / 2 := by
    calc C / sd
        ≤ C / K := div_le_div_of_nonneg_left hC_nonneg hK_pos hK_lt_sd.le
      _ < (C + 1) / K := div_lt_div_of_pos_right (by linarith) hK_pos
      _ ≤ ε / 2 := by
          rw [div_le_iff₀ hK_pos]
          have := (div_le_iff₀ hε2).mp hKε
          linarith
  calc |standardizedBinomialPairing n p φ - standardGaussianPairing φ|
      ≤ A / M ^ 2 + C / sd := hmaster.trans (add_le_add hnum1 hnum2)
    _ < ε / 2 + ε / 2 := add_lt_add htail_lt hbulk_lt
    _ = ε := add_halves ε

/-! ### Step 4c: Proposition (De Moivre--Laplace, Distributional Form) -/

/-- **Proposition (De Moivre--Laplace, distributional form)**: for every `p ∈ (0, 1)` and every
Schwartz test function `φ ∈ 𝓢(ℝ, ℝ)`,
`⟨T_n, φ⟩ = standardizedBinomialPairing n p φ → standardGaussianPairing φ = ⟨T_𝓝, φ⟩` as
`n → ∞`. -/
theorem deMoivre_laplace_distributional {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (φ : 𝓢(ℝ, ℝ)) :
    Tendsto (fun n : ℕ ↦ standardizedBinomialPairing n p φ)
      atTop (𝓝 (standardGaussianPairing φ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ :=
    exists_nat_abs_standardizedBinomialPairing_sub_lt hp0 hp1
      (apply_nonneg (SchwartzMap.seminorm ℝ 0 0) φ)
      (apply_nonneg (SchwartzMap.seminorm ℝ 0 1) φ)
      (apply_nonneg (SchwartzMap.seminorm ℝ 2 0) φ) hε
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq]
  exact hN n hn φ le_rfl le_rfl le_rfl

/-- Pointwise convergence of the continuous linear functionals `standardizedBinomialCLM n p` to
`standardGaussianCLM` on every `φ ∈ 𝓢(ℝ, ℝ)`. -/
theorem tendsto_standardizedBinomialCLM_apply {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (φ : 𝓢(ℝ, ℝ)) :
    Tendsto (fun n : ℕ ↦ standardizedBinomialCLM n p φ)
      atTop (𝓝 (standardGaussianCLM φ)) := by
  simpa using deMoivre_laplace_distributional hp0 hp1 φ

/-- **Uniform convergence on von Neumann bounded subsets of `𝓢(ℝ, ℝ)`**: for every `p ∈ (0, 1)` and
every von Neumann bounded subset `B ⊆ 𝓢(ℝ, ℝ)`, `standardizedBinomialCLM n p φ` converges to
`standardGaussianCLM φ` uniformly for `φ ∈ B` as `n → ∞`. -/
theorem tendstoUniformlyOn_standardizedBinomialCLM_of_isVonNBounded {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {B : Set 𝓢(ℝ, ℝ)}
    (hB : Bornology.IsVonNBounded ℝ B) :
    TendstoUniformlyOn (fun n : ℕ ↦ fun φ : 𝓢(ℝ, ℝ) ↦ standardizedBinomialCLM n p φ)
      (fun φ : 𝓢(ℝ, ℝ) ↦ standardGaussianCLM φ) atTop B := by
  have hsem := (schwartz_withSeminorms ℝ ℝ ℝ).isVonNBounded_iff_seminorm_bounded.mp hB
  obtain ⟨r00, hr00_pos, hr00⟩ := hsem (0, 0)
  obtain ⟨r01, hr01_pos, hr01⟩ := hsem (0, 1)
  obtain ⟨r20, hr20_pos, hr20⟩ := hsem (2, 0)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N, hN⟩ :=
    exists_nat_abs_standardizedBinomialPairing_sub_lt hp0 hp1
      hr00_pos.le hr01_pos.le hr20_pos.le hε
  rw [Filter.eventually_atTop]
  refine ⟨N, fun n hn φ hφ ↦ ?_⟩
  simp only [Real.dist_eq, standardizedBinomialCLM_apply, standardGaussianCLM_apply]
  rw [abs_sub_comm]
  exact hN n hn φ
    ((hr00 φ hφ).le)
    ((hr01 φ hφ).le)
    ((hr20 φ hφ).le)

/-- **Convergence in the strong dual topology of `𝓢(ℝ, ℝ)`**: since `standardizedBinomialCLM n p`
converges uniformly to `standardGaussianCLM` on every von Neumann bounded subset of `𝓢(ℝ, ℝ)`,
`T_n → T_𝓝` in the strong dual `𝓢(ℝ, ℝ) →L[ℝ] ℝ`. -/
theorem tendsto_standardizedBinomialCLM {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    Tendsto (fun n : ℕ ↦ standardizedBinomialCLM n p)
      atTop (𝓝 standardGaussianCLM) := by
  rw [← tendsto_sub_nhds_zero_iff]
  rw [(ContinuousLinearMap.hasBasis_nhds_zero_of_basis Metric.nhds_basis_ball).tendsto_right_iff]
  rintro ⟨B, ε⟩ ⟨hB, hε⟩
  have hmem := (Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_standardizedBinomialCLM_of_isVonNBounded hp0 hp1 hB)) ε hε
  filter_upwards [hmem] with n hn φ hφ
  simpa [Metric.mem_ball, dist_comm, Real.dist_eq] using hn φ hφ

/-! ### Step 4d: Convergence in Weak-* and Tempered Distributional Topologies -/

/-- **Weak-* distributional convergence in `𝓢(ℝ, ℝ) →Lₚₜ[ℝ] ℝ`**: for every `p ∈ (0, 1)`,
`standardizedBinomialDist n p → standardGaussianDist` as `n → ∞`. -/
theorem tendsto_standardizedBinomialDist {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    Tendsto (fun n : ℕ ↦ standardizedBinomialDist n p)
      atTop (𝓝 standardGaussianDist) := by
  rw [PointwiseConvergenceCLM.tendsto_iff_forall_tendsto]
  intro φ
  simpa using deMoivre_laplace_distributional hp0 hp1 φ

private theorem standardizedBinomialTemperedDist_eq_re_add_im (n : ℕ) (p : unitInterval)
    (φ : 𝓢(ℝ, ℂ)) :
    standardizedBinomialTemperedDist n p φ =
      (standardizedBinomialPairing n p
        (SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.reCLM φ) : ℂ) +
      Complex.I *
        (standardizedBinomialPairing n p
          (SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.imCLM φ) : ℂ) := by
  let φ_re : 𝓢(ℝ, ℝ) := SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.reCLM φ
  let φ_im : 𝓢(ℝ, ℝ) := SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.imCLM φ
  rw [standardizedBinomialTemperedDist_apply, standardizedBinomialPairing_apply,
    standardizedBinomialPairing_apply]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hre : φ_re (standardizedArg n p k) = (φ (standardizedArg n p k)).re := rfl
  have him : φ_im (standardizedArg n p k) = (φ (standardizedArg n p k)).im := rfl
  change (binomialWeight n p k : ℂ) * φ (standardizedArg n p k) =
    (binomialWeight n p k : ℂ) * (φ_re (standardizedArg n p k) : ℂ) +
      Complex.I * ((binomialWeight n p k : ℂ) * (φ_im (standardizedArg n p k) : ℂ))
  rw [hre, him]
  have hdecomp := Complex.re_add_im (φ (standardizedArg n p k))
  calc (binomialWeight n p k : ℂ) * φ (standardizedArg n p k)
      = (binomialWeight n p k : ℂ) *
          (((φ (standardizedArg n p k)).re : ℂ) +
            ((φ (standardizedArg n p k)).im : ℂ) * Complex.I) := by
        rw [hdecomp]
    _ = (binomialWeight n p k : ℂ) * ((φ (standardizedArg n p k)).re : ℂ) +
          Complex.I * ((binomialWeight n p k : ℂ) * ((φ (standardizedArg n p k)).im : ℂ)) := by
        ring

private theorem integrable_schwartz_mul_gaussianExp (ψ : 𝓢(ℝ, ℝ)) :
    Integrable (fun x : ℝ ↦ ψ x * Real.exp (-x ^ 2 / 2)) volume := by
  refine (ψ.integrable (μ := volume)).norm.mono' (by fun_prop)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc |ψ x| * Real.exp (-x ^ 2 / 2)
      ≤ |ψ x| * 1 :=
        mul_le_mul_of_nonneg_left
          (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x]))
          (abs_nonneg _)
    _ = ‖ψ x‖ := by rw [mul_one, Real.norm_eq_abs]

private theorem standardGaussianTemperedDist_eq_re_add_im (φ : 𝓢(ℝ, ℂ)) :
    standardGaussianTemperedDist φ =
      (standardGaussianPairing
        (SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.reCLM φ) : ℂ) +
      Complex.I *
        (standardGaussianPairing
          (SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.imCLM φ) : ℂ) := by
  let φ_re : 𝓢(ℝ, ℝ) := SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.reCLM φ
  let φ_im : 𝓢(ℝ, ℝ) := SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.imCLM φ
  rw [standardGaussianTemperedDist_apply, standardGaussianPairing_apply,
    standardGaussianPairing_apply]
  have hint_re :
      Integrable (fun x : ℝ ↦ ((φ_re x * Real.exp (-x ^ 2 / 2) : ℝ) : ℂ)) volume :=
    (integrable_schwartz_mul_gaussianExp φ_re).ofReal
  have hint_im :
      Integrable
        (fun x : ℝ ↦ Complex.I * ((φ_im x * Real.exp (-x ^ 2 / 2) : ℝ) : ℂ)) volume :=
    (integrable_schwartz_mul_gaussianExp φ_im).ofReal.const_mul Complex.I
  have hfun :
      (fun x : ℝ ↦ φ x * (Real.exp (-x ^ 2 / 2) : ℂ)) =
        fun x : ℝ ↦
          ((φ_re x * Real.exp (-x ^ 2 / 2) : ℝ) : ℂ) +
            Complex.I * ((φ_im x * Real.exp (-x ^ 2 / 2) : ℝ) : ℂ) := by
    ext x
    have hre : φ_re x = (φ x).re := rfl
    have him : φ_im x = (φ x).im := rfl
    have hdecomp := (Complex.re_add_im (φ x)).symm
    simp only [Complex.ofReal_mul, hre, him]
    calc φ x * (Real.exp (-x ^ 2 / 2) : ℂ)
        = (((φ x).re : ℂ) + ((φ x).im : ℂ) * Complex.I) * (Real.exp (-x ^ 2 / 2) : ℂ) := by
          rw [← hdecomp]
      _ = ((φ x).re : ℂ) * (Real.exp (-x ^ 2 / 2) : ℂ) +
            Complex.I * (((φ x).im : ℂ) * (Real.exp (-x ^ 2 / 2) : ℂ)) := by
          ring
  change (1 / (Real.sqrt (2 * Real.pi) : ℂ)) *
      ∫ x : ℝ, φ x * (Real.exp (-x ^ 2 / 2) : ℂ) =
    (((1 / Real.sqrt (2 * Real.pi)) * ∫ x : ℝ, φ_re x * Real.exp (-x ^ 2 / 2) : ℝ) : ℂ) +
      Complex.I *
        (((1 / Real.sqrt (2 * Real.pi)) * ∫ x : ℝ, φ_im x * Real.exp (-x ^ 2 / 2) : ℝ) : ℂ)
  rw [hfun, integral_add hint_re hint_im, integral_const_mul,
    integral_complex_ofReal, integral_complex_ofReal]
  push_cast
  ring

/-- **Convergence in the space of complex tempered distributions `𝓢'(ℝ, ℂ)`**: for every
`p ∈ (0, 1)`, `standardizedBinomialTemperedDist n p → standardGaussianTemperedDist` in `𝓢'(ℝ, ℂ)`
as `n → ∞`. -/
theorem tendsto_standardizedBinomialTemperedDist {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    Tendsto (fun n : ℕ ↦ standardizedBinomialTemperedDist n p)
      atTop (𝓝 standardGaussianTemperedDist) := by
  rw [PointwiseConvergenceCLM.tendsto_iff_forall_tendsto]
  intro φ
  let φ_re : 𝓢(ℝ, ℝ) := SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.reCLM φ
  let φ_im : 𝓢(ℝ, ℝ) := SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.imCLM φ
  have hre :
      Tendsto (fun n : ℕ ↦ (standardizedBinomialPairing n p φ_re : ℂ))
        atTop (𝓝 (standardGaussianPairing φ_re : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp (deMoivre_laplace_distributional hp0 hp1 φ_re)
  have him :
      Tendsto (fun n : ℕ ↦ Complex.I * (standardizedBinomialPairing n p φ_im : ℂ))
        atTop (𝓝 (Complex.I * (standardGaussianPairing φ_im : ℂ))) :=
    ((Complex.continuous_ofReal.tendsto _).comp
      (deMoivre_laplace_distributional hp0 hp1 φ_im)).const_mul Complex.I
  have hsum := hre.add him
  simpa only [φ_re, φ_im, ← standardizedBinomialTemperedDist_eq_re_add_im,
    ← standardGaussianTemperedDist_eq_re_add_im] using hsum

/-! ### Section 4 Corollaries and Non-Vacuity Witness -/

/-- **Convergence of weak (regularized) moments**: for every `p ∈ (0, 1)`, `φ ∈ 𝓢(ℝ, ℝ)`, and
moment order `r : ℕ`, the weak binomial moment `⟨T_n, x^r φ⟩` converges to the weak Gaussian
moment `⟨T_𝓝, x^r φ⟩` as `n → ∞`. -/
theorem tendsto_weakMomentPairing_standardizedBinomial {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (φ : 𝓢(ℝ, ℝ)) (r : ℕ) :
    Tendsto (fun n : ℕ ↦ weakMomentPairing (standardizedBinomialCLM n p) φ r)
      atTop (𝓝 (weakMomentPairing standardGaussianCLM φ r)) := by
  simp only [weakMomentPairing_apply, standardizedBinomialCLM_apply, standardGaussianCLM_apply]
  exact deMoivre_laplace_distributional hp0 hp1 (monomialSchwartzCLM r φ)

/-- **Convergence of regularized characteristic functions**: for every `p ∈ (0, 1)`,
`φ ∈ 𝓢(ℝ, ℂ)`, and frequency `t : ℝ`, `⟨T_n, e^{i t x} φ⟩ → ⟨T_𝓝, e^{i t x} φ⟩` as `n → ∞`. -/
theorem tendsto_regularizedCharFun_standardizedBinomial {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (φ : 𝓢(ℝ, ℂ)) (t : ℝ) :
    Tendsto (fun n : ℕ ↦ regularizedCharFun (standardizedBinomialTemperedDist n p) φ t)
      atTop (𝓝 (regularizedCharFun standardGaussianTemperedDist φ t)) := by
  simp only [regularizedCharFun_apply]
  exact PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mp
    (tendsto_standardizedBinomialTemperedDist hp0 hp1) (expModulationSchwartzCLM t φ)

private theorem abs_exp_neg_sq_div_two_sub_le (x y : ℝ) :
    |Real.exp (-y ^ 2 / 2) - Real.exp (-x ^ 2 / 2)| ≤ |y - x| := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (-t ^ 2 / 2)
  have hderiv : ∀ t : ℝ, HasDerivAt g (Real.exp (-t ^ 2 / 2) * (-t)) t := fun t ↦ by
    have hpow : HasDerivAt (fun u : ℝ ↦ -u ^ 2 / 2) (-t) t := by
      have h1 : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      convert (h1.neg.div_const 2) using 1
      ring
    exact hpow.exp
  have hbound : ∀ t ∈ (Set.univ : Set ℝ), ‖deriv g t‖ ≤ 1 := fun t _ ↦ by
    rw [(hderiv t).deriv, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_neg]
    have hexp_ge : t ^ 2 / 2 + 1 ≤ Real.exp (t ^ 2 / 2) := by
      linarith [Real.add_one_le_exp (t ^ 2 / 2)]
    have habs_le : |t| ≤ t ^ 2 / 2 + 1 := by
      nlinarith [sq_nonneg (|t| - 1), sq_abs t]
    have hle : |t| ≤ Real.exp (t ^ 2 / 2) := habs_le.trans hexp_ge
    have hneg : Real.exp (-t ^ 2 / 2) = (Real.exp (t ^ 2 / 2))⁻¹ := by
      rw [neg_div, Real.exp_neg]
    rw [hneg, mul_comm]
    calc |t| * (Real.exp (t ^ 2 / 2))⁻¹
        ≤ Real.exp (t ^ 2 / 2) * (Real.exp (t ^ 2 / 2))⁻¹ :=
          mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr (Real.exp_nonneg _))
      _ = 1 := mul_inv_cancel₀ (Real.exp_pos _).ne'
  have hmvt :=
    Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ)
      (fun t _ ↦ (hderiv t).differentiableAt) hbound convex_univ (Set.mem_univ x) (Set.mem_univ y)
  simpa [g, Real.norm_eq_abs] using hmvt

/-- **De Moivre's interval indicator convergence** (Section "Coefficients as probes",
Corollaries 3--5): for every `p ∈ (0, 1)` and `a ≤ b`, the interval indicator pairing
`⟨T_n, 1_{[a, b]}⟩ = ∑_{k=0}^n w_k 1_{[a, b]}(x_k)` converges to the Gaussian integral
`(1 / √(2 * π)) * ∫ x in a..b, exp (-x^2 / 2)` as `n → ∞`. -/
theorem tendsto_intervalIndicatorProbe {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun n : ℕ ↦ intervalIndicatorProbe n p a b)
      atTop (𝓝 ((1 / Real.sqrt (2 * Real.pi)) * ∫ x in a..b, Real.exp (-x ^ 2 / 2))) := by
  let g : ℝ → ℝ := fun x ↦ Real.exp (-x ^ 2 / 2)
  have hg_cont : Continuous g := by fun_prop
  have hg_int : ∀ u v : ℝ, IntervalIntegrable g volume u v := fun u v ↦
    hg_cont.intervalIntegrable u v
  have hg_abs_le : ∀ x : ℝ, |g x| ≤ 1 := fun x ↦ by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
  let M : ℝ := max (max |a| |b|) 1
  have hM1 : 1 ≤ M := le_max_right _ _
  have hMa : |a| ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hMb : |b| ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  let C : ℝ := 10000 * (b - a + 1) + (b - a + 3)
  have hC_nonneg : 0 ≤ C := by
    dsimp only [C]
    linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  let K : ℝ := max M ((C + 1) / ε)
  have hKM : M ≤ K := le_max_left _ _
  have hK1 : 1 ≤ K := hM1.trans hKM
  have hK_pos : 0 < K := zero_lt_one.trans_le hK1
  have hKε : (C + 1) / ε ≤ K := le_max_right _ _
  have hpq_pos : 0 < (p : ℝ) * (1 - (p : ℝ)) := mul_pos hp0 (sub_pos.mpr hp1)
  refine ⟨Nat.ceil (K ^ 2 / ((p : ℝ) * (1 - (p : ℝ)))) + 1, fun n hn ↦ ?_⟩
  set var : ℝ := (n : ℝ) * (p : ℝ) * (1 - (p : ℝ))
  set sd : ℝ := Real.sqrt var
  set Δx : ℝ := gridSpacing n p
  have hK_lt_sd : K < sd := by
    have h1 : K ^ 2 / ((p : ℝ) * (1 - (p : ℝ))) < (n : ℝ) := by
      calc K ^ 2 / ((p : ℝ) * (1 - (p : ℝ)))
          ≤ (Nat.ceil (K ^ 2 / ((p : ℝ) * (1 - (p : ℝ)))) : ℝ) := Nat.le_ceil _
        _ < (n : ℝ) := by exact_mod_cast (show Nat.ceil _ < n by omega)
    have h2 : K ^ 2 < var := by
      have := (div_lt_iff₀ hpq_pos).mp h1
      dsimp only [var]; linarith
    rw [← Real.sqrt_sq hK_pos.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg K) h2
  have hsd1 : 1 ≤ sd := hK1.trans hK_lt_sd.le
  have hsdM : M ≤ sd := hKM.trans hK_lt_sd.le
  have hsd_pos : 0 < sd := zero_lt_one.trans_le hsd1
  have hn1 : 1 ≤ n := by
    by_contra hnot
    have hn0 : n = 0 := by omega
    simp [var, sd, hn0] at hsd_pos
  have hvar_pos : 0 < var := mul_pos (mul_pos (Nat.cast_pos.mpr hn1) hp0) (sub_pos.mpr hp1)
  have hvar_eq : sd * sd = var := Real.mul_self_sqrt hvar_pos.le
  have hΔx_eq : Δx = 1 / sd := gridSpacing_apply n p
  have hΔx_pos : 0 < Δx := by rw [hΔx_eq]; positivity
  have hΔx_le_one : Δx ≤ 1 := by rw [hΔx_eq]; exact div_le_one_of_le₀ hsd1 hsd_pos.le
  have ha_lo : 0 ≤ (n : ℝ) * (p : ℝ) + a * sd := by
    have h1 : |a| * sd ≤ var := by
      calc |a| * sd ≤ M * sd := mul_le_mul_of_nonneg_right hMa hsd_pos.le
        _ ≤ sd * sd := mul_le_mul_of_nonneg_right hsdM hsd_pos.le
        _ = var := hvar_eq
    have h2 : var ≤ (n : ℝ) * (p : ℝ) := by
      dsimp only [var]; nlinarith [show 0 ≤ (n : ℝ) * (p : ℝ) by positivity]
    have h3 : -a ≤ |a| := neg_le_abs a
    nlinarith [mul_le_mul_of_nonneg_right h3 hsd_pos.le]
  have hb_hi : (n : ℝ) * (p : ℝ) + b * sd ≤ (n : ℝ) := by
    have h1 : |b| * sd ≤ var := by
      calc |b| * sd ≤ M * sd := mul_le_mul_of_nonneg_right hMb hsd_pos.le
        _ ≤ sd * sd := mul_le_mul_of_nonneg_right hsdM hsd_pos.le
        _ = var := hvar_eq
    have h2 : var ≤ (n : ℝ) * (1 - (p : ℝ)) := by
      dsimp only [var]; nlinarith [show 0 ≤ (n : ℝ) * (1 - (p : ℝ)) by positivity]
    have h3 : b ≤ |b| := le_abs_self b
    nlinarith [mul_le_mul_of_nonneg_right h3 hsd_pos.le]
  have hb_lo : 0 ≤ (n : ℝ) * (p : ℝ) + b * sd := by
    nlinarith [mul_le_mul_of_nonneg_right hab hsd_pos.le]
  classical
  let S : Finset ℕ :=
    (Finset.Iic n).filter (fun k ↦ a ≤ standardizedArg n p k ∧ standardizedArg n p k ≤ b)
  let k₀ : ℕ := Nat.ceil ((n : ℝ) * (p : ℝ) + a * sd)
  let k₁ : ℕ := Nat.floor ((n : ℝ) * (p : ℝ) + b * sd)
  have hk_le : k₀ ≤ k₁ + 1 := by
    refine Nat.ceil_le.mpr ?_
    have hlt : (n : ℝ) * (p : ℝ) + b * sd < (k₁ : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [Nat.cast_add, Nat.cast_one]
    nlinarith [mul_le_mul_of_nonneg_right hab hsd_pos.le]
  have hS_eq : S = Finset.Ico k₀ (k₁ + 1) := by
    ext k
    simp only [S, Finset.mem_filter, Finset.mem_Iic, Finset.mem_Ico]
    constructor
    · rintro ⟨_, hk_lo, hk_hi⟩
      rw [standardizedArg_apply, le_div_iff₀ hsd_pos] at hk_lo
      rw [standardizedArg_apply, div_le_iff₀ hsd_pos] at hk_hi
      exact ⟨Nat.ceil_le.mpr (by linarith),
        Nat.lt_succ_of_le ((Nat.le_floor_iff hb_lo).mpr (by linarith))⟩
    · rintro ⟨h0, h1⟩
      have h1' : k ≤ k₁ := Nat.le_of_lt_succ h1
      have hlo : (n : ℝ) * (p : ℝ) + a * sd ≤ (k : ℝ) := Nat.ceil_le.mp h0
      have hhi : (k : ℝ) ≤ (n : ℝ) * (p : ℝ) + b * sd := (Nat.le_floor_iff hb_lo).mp h1'
      have hkn : k ≤ n := by exact_mod_cast (show (k : ℝ) ≤ (n : ℝ) by linarith)
      refine ⟨hkn, ?_, ?_⟩
      · rw [standardizedArg_apply, le_div_iff₀ hsd_pos]; linarith
      · rw [standardizedArg_apply, div_le_iff₀ hsd_pos]; linarith
  have hprobe_eq : intervalIndicatorProbe n p a b = ∑ k ∈ S, binomialWeight n p k := by
    rw [intervalIndicatorProbe_apply, standardizedBinomialPairing_apply, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hk
    · rw [Set.indicator_of_mem (Set.mem_Icc.mpr hk), mul_one]
    · rw [Set.indicator_of_notMem (by simpa [Set.mem_Icc] using hk), mul_zero]
  have hx0_ge : a ≤ standardizedArg n p k₀ := by
    have h1 : (n : ℝ) * (p : ℝ) + a * sd ≤ (k₀ : ℝ) := Nat.le_ceil _
    rw [standardizedArg_apply, le_div_iff₀ hsd_pos]; linarith
  have hx0_le : standardizedArg n p k₀ ≤ a + Δx := by
    have h1 : (k₀ : ℝ) < (n : ℝ) * (p : ℝ) + a * sd + 1 := Nat.ceil_lt_add_one ha_lo
    rw [standardizedArg_apply, hΔx_eq, div_le_iff₀ hsd_pos]
    have hmul : (a + 1 / sd) * sd = a * sd + 1 := by field_simp [hsd_pos.ne']
    linarith
  have hx1_ge : b ≤ standardizedArg n p (k₁ + 1) := by
    have h1 : (n : ℝ) * (p : ℝ) + b * sd < (k₁ : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [standardizedArg_apply, Nat.cast_add, Nat.cast_one, le_div_iff₀ hsd_pos]; linarith
  have hx1_le : standardizedArg n p (k₁ + 1) ≤ b + Δx := by
    have h1 : (k₁ : ℝ) ≤ (n : ℝ) * (p : ℝ) + b * sd := Nat.floor_le hb_lo
    rw [standardizedArg_apply, Nat.cast_add, Nat.cast_one, hΔx_eq, div_le_iff₀ hsd_pos]
    have hmul : (b + 1 / sd) * sd = b * sd + 1 := by field_simp [hsd_pos.ne']
    linarith
  have hcard_mul : ((k₁ + 1 - k₀ : ℕ) : ℝ) * Δx ≤ b - a + 1 := by
    have hdiff : ((k₁ + 1 - k₀ : ℕ) : ℝ) * Δx =
        standardizedArg n p (k₁ + 1) - standardizedArg n p k₀ := by
      rw [Nat.cast_sub hk_le, standardizedArg_apply, standardizedArg_apply,
        Nat.cast_add, Nat.cast_one, hΔx_eq]
      ring
    linarith
  have hcard_le : (S.card : ℝ) ≤ (b - a + 1) * sd := by
    rw [hS_eq, Nat.card_Ico]
    have := mul_le_mul_of_nonneg_right hcard_mul hsd_pos.le
    rw [hΔx_eq] at this
    have hsimp : ((k₁ + 1 - k₀ : ℕ) : ℝ) * (1 / sd) * sd = ((k₁ + 1 - k₀ : ℕ) : ℝ) := by
      field_simp [hsd_pos.ne']
    linarith
  have hlocal :
      |(∑ k ∈ S, binomialWeight n p k) - (∑ k ∈ S, gaussianTerm n p k)| ≤
        10000 * (b - a + 1) / sd := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ k ∈ S, (binomialWeight n p k - gaussianTerm n p k)|
        ≤ ∑ k ∈ S, |binomialWeight n p k - gaussianTerm n p k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ S, (10000 / var) :=
          Finset.sum_le_sum fun k _ ↦ abs_binomialWeight_sub_gaussianTerm_le hn1 hp0 hp1 k
      _ = (S.card : ℝ) * (10000 / var) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((b - a + 1) * sd) * (10000 / var) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = 10000 * (b - a + 1) / sd := by
          rw [← hvar_eq]; field_simp [hsd_pos.ne']
  have hstep : ∀ k : ℕ,
      |g (standardizedArg n p k) * Δx -
          ∫ x in (standardizedArg n p k)..(standardizedArg n p (k + 1)), g x| ≤ Δx * Δx := by
    intro k
    have hsucc : standardizedArg n p (k + 1) - standardizedArg n p k = Δx :=
      standardizedArg_succ_sub n p k
    have hle : standardizedArg n p k ≤ standardizedArg n p (k + 1) := by linarith
    have hconst : g (standardizedArg n p k) * Δx =
        ∫ _x in (standardizedArg n p k)..(standardizedArg n p (k + 1)),
          g (standardizedArg n p k) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, hsucc, mul_comm]
    rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const (hg_int _ _)]
    have hnorm :=
      intervalIntegral.norm_integral_le_of_norm_le_const
        (a := standardizedArg n p k) (b := standardizedArg n p (k + 1))
        (C := Δx) (f := fun x ↦ g (standardizedArg n p k) - g x) fun x hx ↦ by
          rw [Set.uIoc_of_le hle, Set.mem_Ioc] at hx
          rw [Real.norm_eq_abs]
          calc |g (standardizedArg n p k) - g x|
              ≤ |standardizedArg n p k - x| :=
                abs_exp_neg_sq_div_two_sub_le x (standardizedArg n p k)
            _ ≤ Δx := by
                rw [abs_sub_comm, abs_of_nonneg (by linarith [hx.1])]
                linarith [hx.2]
    rw [Real.norm_eq_abs, hsucc, abs_of_pos hΔx_pos] at hnorm
    exact hnorm
  have hriem :
      |(∑ k ∈ S, gaussianTerm n p k) -
          (1 / Real.sqrt (2 * Real.pi)) * ∫ x in a..b, g x| ≤ (b - a + 3) / sd := by
    have hadj :
        ∑ k ∈ Finset.Ico k₀ (k₁ + 1),
            ∫ x in (standardizedArg n p k)..(standardizedArg n p (k + 1)), g x =
          ∫ x in (standardizedArg n p k₀)..(standardizedArg n p (k₁ + 1)), g x :=
      intervalIntegral.sum_integral_adjacent_intervals_Ico hk_le fun k _ ↦ hg_int _ _
    have hmid :
        |(∑ k ∈ Finset.Ico k₀ (k₁ + 1), g (standardizedArg n p k) * Δx) -
            ∫ x in (standardizedArg n p k₀)..(standardizedArg n p (k₁ + 1)), g x| ≤
          (b - a + 1) * Δx := by
      rw [← hadj, ← Finset.sum_sub_distrib]
      calc |∑ k ∈ Finset.Ico k₀ (k₁ + 1),
              (g (standardizedArg n p k) * Δx -
                ∫ x in (standardizedArg n p k)..(standardizedArg n p (k + 1)), g x)|
          ≤ ∑ k ∈ Finset.Ico k₀ (k₁ + 1),
              |g (standardizedArg n p k) * Δx -
                ∫ x in (standardizedArg n p k)..(standardizedArg n p (k + 1)), g x| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ Finset.Ico k₀ (k₁ + 1), (Δx * Δx) :=
            Finset.sum_le_sum fun k _ ↦ hstep k
        _ = (((k₁ + 1 - k₀ : ℕ) : ℝ) * Δx) * Δx := by
            simp [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; ring
        _ ≤ (b - a + 1) * Δx := mul_le_mul_of_nonneg_right hcard_mul hΔx_pos.le
    have hl : |∫ x in a..(standardizedArg n p k₀), g x| ≤ Δx := by
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := a) (b := standardizedArg n p k₀) (C := 1) (f := g) fun x _ ↦ by
          simpa [Real.norm_eq_abs] using hg_abs_le x
      rw [Real.norm_eq_abs, one_mul] at hnorm
      have habs : |standardizedArg n p k₀ - a| ≤ Δx := by
        rw [abs_of_nonneg (by linarith)]
        linarith
      exact hnorm.trans habs
    have hr : |∫ x in (standardizedArg n p (k₁ + 1))..b, g x| ≤ Δx := by
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := standardizedArg n p (k₁ + 1)) (b := b) (C := 1) (f := g) fun x _ ↦ by
          simpa [Real.norm_eq_abs] using hg_abs_le x
      rw [Real.norm_eq_abs, one_mul] at hnorm
      have habs : |b - standardizedArg n p (k₁ + 1)| ≤ Δx := by
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        linarith
      exact hnorm.trans habs
    have hsplit : ∫ x in a..b, g x =
        (∫ x in a..(standardizedArg n p k₀), g x) +
          (∫ x in (standardizedArg n p k₀)..(standardizedArg n p (k₁ + 1)), g x) +
          (∫ x in (standardizedArg n p (k₁ + 1))..b, g x) := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hg_int a (standardizedArg n p k₀))
        (hg_int (standardizedArg n p k₀) (standardizedArg n p (k₁ + 1)))
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (hg_int a (standardizedArg n p (k₁ + 1)))
        (hg_int (standardizedArg n p (k₁ + 1)) b)
      linarith
    have hunscaled :
        |(∑ k ∈ S, g (standardizedArg n p k) * Δx) - ∫ x in a..b, g x| ≤
          (b - a + 3) * Δx := by
      rw [hS_eq, hsplit]
      set I_m := ∫ x in (standardizedArg n p k₀)..(standardizedArg n p (k₁ + 1)), g x
      set I_l := ∫ x in a..(standardizedArg n p k₀), g x
      set I_r := ∫ x in (standardizedArg n p (k₁ + 1))..b, g x
      set Sum := ∑ k ∈ Finset.Ico k₀ (k₁ + 1), g (standardizedArg n p k) * Δx
      have hd : Sum - (I_l + I_m + I_r) = (Sum - I_m) + (-I_l) + (-I_r) := by ring
      rw [hd]
      have htri : |(Sum - I_m) + (-I_l) + (-I_r)| ≤ |Sum - I_m| + |I_l| + |I_r| := by
        have h1 := abs_add_le ((Sum - I_m) + (-I_l)) (-I_r)
        have h2 := abs_add_le (Sum - I_m) (-I_l)
        rw [abs_neg] at h1
        rw [abs_neg] at h2
        linarith
      linarith
    have hfactor :
        (∑ k ∈ S, gaussianTerm n p k) - (1 / Real.sqrt (2 * Real.pi)) * ∫ x in a..b, g x =
          (1 / Real.sqrt (2 * Real.pi)) *
            ((∑ k ∈ S, g (standardizedArg n p k) * Δx) - ∫ x in a..b, g x) := by
      rw [mul_sub, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [gaussianTerm_apply, g, Δx]
      ring
    have h2pi_ge_one : 1 ≤ Real.sqrt (2 * Real.pi) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      linarith [Real.two_le_pi]
    have hinv_le_one : 1 / Real.sqrt (2 * Real.pi) ≤ 1 :=
      div_le_one_of_le₀ h2pi_ge_one (by positivity)
    rw [hfactor, abs_mul, abs_of_pos (by positivity)]
    calc (1 / Real.sqrt (2 * Real.pi)) *
          |(∑ k ∈ S, g (standardizedArg n p k) * Δx) - ∫ x in a..b, g x|
        ≤ 1 * ((b - a + 3) * Δx) :=
          mul_le_mul hinv_le_one hunscaled (abs_nonneg _) zero_le_one
      _ = (b - a + 3) / sd := by rw [one_mul, hΔx_eq]; ring
  rw [Real.dist_eq, hprobe_eq]
  calc |(∑ k ∈ S, binomialWeight n p k) - (1 / Real.sqrt (2 * Real.pi)) * ∫ x in a..b, g x|
      ≤ |(∑ k ∈ S, binomialWeight n p k) - (∑ k ∈ S, gaussianTerm n p k)| +
          |(∑ k ∈ S, gaussianTerm n p k) - (1 / Real.sqrt (2 * Real.pi)) * ∫ x in a..b, g x| :=
        abs_sub_le _ _ _
    _ ≤ 10000 * (b - a + 1) / sd + (b - a + 3) / sd := add_le_add hlocal hriem
    _ = C / sd := by dsimp only [C]; ring
    _ ≤ C / K := div_le_div_of_nonneg_left hC_nonneg hK_pos hK_lt_sd.le
    _ < (C + 1) / K := div_lt_div_of_pos_right (by linarith) hK_pos
    _ ≤ ε := by
        rw [div_le_iff₀ hK_pos]
        have := (div_le_iff₀ hε).mp hKε
        linarith

/-- **De Moivre's symmetric `s`-`σ` interval convergence** (Corollaries 3--5 for `s = 1, 2, 3`):
for every `p ∈ (0, 1)` and `0 ≤ s`, `⟨T_n, 1_{[-s, s]}⟩` converges to
`(1 / √(2 * π)) * ∫ x in (-s)..s, exp (-x^2 / 2)` as `n → ∞`. -/
theorem tendsto_symmetricSigmaProbe {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun n : ℕ ↦ symmetricSigmaProbe n p s)
      atTop (𝓝 ((1 / Real.sqrt (2 * Real.pi)) * ∫ x in (-s)..s, Real.exp (-x ^ 2 / 2))) := by
  simpa only [symmetricSigmaProbe_apply] using tendsto_intervalIndicatorProbe hp0 hp1 (by linarith)

/-- Concrete non-vacuity witness at De Moivre's symmetric parameter `p = 1 / 2` using the nonzero
Hermite Schwartz function `φ₀ = TauCeti.hermiteSchwartzMap 0`, verifying that all hypotheses and
conclusions of the distributional, strong-dual, weak-*, tempered, and interval-indicator
De Moivre--Laplace theorems hold simultaneously with `φ₀ 0 ≠ 0` and `0 < standardGaussianCLM φ₀`.
-/
theorem deMoivre_laplace_distributional_symmetric_witness :
    let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let φ₀ : 𝓢(ℝ, ℝ) := TauCeti.hermiteSchwartzMap 0
    let B : Set 𝓢(ℝ, ℝ) := {φ₀}
    0 < (p : ℝ) ∧ (p : ℝ) < 1 ∧
    φ₀ 0 ≠ 0 ∧
    0 < standardGaussianCLM φ₀ ∧
    Bornology.IsVonNBounded ℝ B ∧
    TendstoUniformlyOn (fun n : ℕ ↦ fun φ : 𝓢(ℝ, ℝ) ↦ standardizedBinomialCLM n p φ)
      (fun φ : 𝓢(ℝ, ℝ) ↦ standardGaussianCLM φ) atTop B ∧
    Tendsto (fun n : ℕ ↦ standardizedBinomialCLM n p) atTop (𝓝 standardGaussianCLM) ∧
    Tendsto (fun n : ℕ ↦ standardizedBinomialDist n p) atTop (𝓝 standardGaussianDist) ∧
    Tendsto (fun n : ℕ ↦ standardizedBinomialTemperedDist n p)
      atTop (𝓝 standardGaussianTemperedDist) ∧
    Tendsto (fun n : ℕ ↦ symmetricSigmaProbe n p 1) atTop
      (𝓝 ((1 / Real.sqrt (2 * Real.pi)) * ∫ x in (-1 : ℝ)..1, Real.exp (-x ^ 2 / 2))) := by
  let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let φ₀ : 𝓢(ℝ, ℝ) := TauCeti.hermiteSchwartzMap 0
  let B : Set 𝓢(ℝ, ℝ) := {φ₀}
  have hp0 : 0 < (p : ℝ) := by norm_num [p]
  have hp1 : (p : ℝ) < 1 := by norm_num [p]
  have hφ₀_ne : φ₀ 0 ≠ 0 := by
    simp only [φ₀, TauCeti.hermiteSchwartzMap_apply, TauCeti.hermiteFunction_zero]
    positivity
  have hgauss_pos : 0 < standardGaussianCLM φ₀ := by
    rw [standardGaussianCLM_apply, standardGaussianPairing_apply]
    have hint : ∫ x : ℝ, φ₀ x * Real.exp (-x ^ 2 / 2) =
        (1 / Real.sqrt (Real.sqrt Real.pi)) * Real.sqrt (Real.pi / 1) := by
      have hfun : (fun x : ℝ ↦ φ₀ x * Real.exp (-x ^ 2 / 2)) =
          fun x : ℝ ↦ (1 / Real.sqrt (Real.sqrt Real.pi)) * Real.exp (-(1 : ℝ) * x ^ 2) := by
        ext x
        simp only [φ₀, TauCeti.hermiteSchwartzMap_apply, TauCeti.hermiteFunction_zero]
        rw [div_eq_mul_inv, mul_assoc, mul_comm (Real.sqrt (Real.sqrt Real.pi))⁻¹, ← mul_assoc,
          ← Real.exp_add]
        have hexp : -(x ^ 2 / 2) + -x ^ 2 / 2 = -(1 : ℝ) * x ^ 2 := by ring
        rw [hexp, one_div]
        ring
      rw [hfun, integral_const_mul, integral_gaussian (1 : ℝ)]
    rw [hint]
    positivity
  have hB : Bornology.IsVonNBounded ℝ B := Bornology.isVonNBounded_singleton φ₀
  exact ⟨hp0, hp1, hφ₀_ne, hgauss_pos, hB,
    tendstoUniformlyOn_standardizedBinomialCLM_of_isVonNBounded hp0 hp1 hB,
    tendsto_standardizedBinomialCLM hp0 hp1,
    tendsto_standardizedBinomialDist hp0 hp1,
    tendsto_standardizedBinomialTemperedDist hp0 hp1,
    tendsto_symmetricSigmaProbe hp0 hp1 zero_le_one⟩

end Papers.arxiv_2605_25227
