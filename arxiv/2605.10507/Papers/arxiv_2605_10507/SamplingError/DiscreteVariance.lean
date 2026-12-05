module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noe Blassel, Louis Carillo, Shiva Darshan,
   Raphael Gastaldello, Alessandra Iacobucci, Elisa Marini, Regis Santet, Xiaocheng Shang,
   Gabriel Stoltz, Urbain Vaes, "Mathematical analysis and numerical methods for the computation
   of transport coefficients in molecular dynamics", arXiv:2605.10507v1,
   https://arxiv.org/abs/2605.10507v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_10507.SamplingError.Continuous
public import Papers.arxiv_2605_10507.SamplingError.DiscreteAndVR
public import Mathlib.Analysis.Asymptotics.Defs

/-!
# Discrete-vs-Continuous Asymptotic Variance Comparison (§2.4.2)

This module proves the $O(\Delta t)$ asymptotic variance comparison
`discreteAsymptoticVar_isBigO_sub` (`\label{eq:scaling_asymptotic_variance}`, L501 of
`noneq_review.tex`) between `discreteAsymptoticVar` and `continuousAsymptoticVar` under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.«arxiv-2605.10507».discreteAsymptoticVar_isBigO_sub`.

## Source correspondence

* `noneq_review.tex` §2.4.2 (`\label{eq:scaling_asymptotic_variance}`, L501):
  `discreteAsymptoticVar_isBigO_sub`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology Asymptotics Matrix InnerProductSpace

namespace Papers.arxiv_2605_10507

section DiscreteVarianceComparison

private lemma abs_integral_mul_le_sqrt_sq {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {f g : E → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, f x * g x ∂μ| ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  have hcs : |⟪hf.toLp f, hg.toLp g⟫_ℝ| ≤ ‖hf.toLp f‖ * ‖hg.toLp g‖ :=
    abs_real_inner_le_norm _ _
  have hinner : ⟪hf.toLp f, hg.toLp g⟫_ℝ = ∫ x, f x * g x ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
    rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
  have hnorm_eq : ∀ {h : E → ℝ} (hh : MemLp h 2 μ),
      ‖hh.toLp h‖ = Real.sqrt (∫ x, h x ^ 2 ∂μ) := by
    intro h hh
    have hsq : ‖hh.toLp h‖ ^ 2 = ∫ x, h x ^ 2 ∂μ := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hh.coeFn_toLp] with x hx
      rw [hx, RCLike.inner_apply, conj_trivial, sq]
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  rwa [hinner, hnorm_eq hf, hnorm_eq hg] at hcs

private lemma integralOp_pow_integralOp {E : Type*} [MeasurableSpace E]
    (κ : Kernel E E) [IsMarkovKernel κ] {f : E → ℝ} {M : ℝ} (hf : Measurable f)
    (hf_bdd : ∀ y, |f y| ≤ M) (n : ℕ) (x : E) :
    (κ ^ n).integralOp (κ.integralOp f) x = (κ ^ (n + 1)).integralOp f x := by
  rw [show (κ ^ (n + 1) : Kernel E E) = κ ∘ₖ (κ ^ n) by rw [Nat.add_comm, Kernel.pow_add, pow_one]]
  exact (Kernel.integralOp_comp κ (κ ^ n) hf hf_bdd x).symm

private lemma mul_inv_one_sub_exp_le {γ Δt Δt₀ : ℝ} (hγ : 0 < γ) (hΔt : 0 < Δt)
    (hle : Δt ≤ Δt₀) :
    Δt * (1 - Real.exp (-γ * Δt))⁻¹ ≤ (1 + γ * Δt₀) / γ := by
  have hu : 0 < γ * Δt := mul_pos hγ hΔt
  have hexp_ge : 1 + γ * Δt ≤ Real.exp (γ * Δt) := by linarith [Real.add_one_le_exp (γ * Δt)]
  have hexp_neg_le : Real.exp (-γ * Δt) ≤ (1 + γ * Δt)⁻¹ := by
    rw [neg_mul, Real.exp_neg]
    exact inv_anti₀ (by linarith) hexp_ge
  have hlow : (γ * Δt) / (1 + γ * Δt₀) ≤ 1 - Real.exp (-γ * Δt) := by
    have hstep1 : (γ * Δt) / (1 + γ * Δt) ≤ 1 - Real.exp (-γ * Δt) := by
      have h1 : 1 - (1 + γ * Δt)⁻¹ = (γ * Δt) / (1 + γ * Δt) := by
        field_simp [show (1 + γ * Δt) ≠ 0 by linarith]; ring
      linarith
    have hstep2 : (γ * Δt) / (1 + γ * Δt₀) ≤ (γ * Δt) / (1 + γ * Δt) :=
      div_le_div_of_nonneg_left hu.le (by linarith) (by nlinarith)
    exact hstep2.trans hstep1
  have hinv_le : (1 - Real.exp (-γ * Δt))⁻¹ ≤ (1 + γ * Δt₀) / (γ * Δt) := by
    have h := inv_anti₀ (div_pos hu (by nlinarith)) hlow
    rwa [inv_div] at h
  calc Δt * (1 - Real.exp (-γ * Δt))⁻¹
      ≤ Δt * ((1 + γ * Δt₀) / (γ * Δt)) := mul_le_mul_of_nonneg_left hinv_le hΔt.le
    _ = (1 + γ * Δt₀) / γ := by field_simp [hγ.ne', hΔt.ne']

private lemma integrable_of_bounded' {E : Type*} [MeasurableSpace E] {μ : Measure E}
    [IsFiniteMeasure μ] {f : E → ℝ} {M : ℝ} (hf : Measurable f) (hf_bdd : ∀ y, |f y| ≤ M) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable M
    (.of_forall fun y ↦ by simpa only [Real.norm_eq_abs] using hf_bdd y)

/-- **`O(Δt)` comparison between discrete and continuous asymptotic variances**: for a family of
Doeblin-minorized Markov transition kernels `κ Δt` with invariant probability measures `π_dt Δt`
satisfying a weak-order-1 one-step expansion on the continuous Poisson solution `Φ`, uniform
`L²(π_dt Δt)` remainder bounds and exponential decay, and `O(Δt)` invariant-measure bias on
`Φ * Π_π φ`, we have `v_{φ, Δt} - v_φ = O(Δt)` as `Δt → 0⁺`. -/
theorem discreteAsymptoticVar_isBigO_sub {d m : ℕ}
    {b : (Fin d → ℝ) → Fin d → ℝ} {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ}
    {π : Measure (Fin d → ℝ)}
    {κ : ℝ → Kernel (Fin d → ℝ) (Fin d → ℝ)} {π_dt : ℝ → Measure (Fin d → ℝ)}
    {n₀ : ℝ → ℕ} {ε : ℝ → ℝ} {ν : ℝ → Measure (Fin d → ℝ)}
    {φ Φ : (Fin d → ℝ) → ℝ} {ρ : ℝ → (Fin d → ℝ) → ℝ}
    {Mφ MΦ C_ρ C₀ γ C₁ Δt₀ : ℝ}
    (hΔt₀ : 0 < Δt₀) (hγ : 0 < γ)
    (hΦ : ContDiff ℝ 2 Φ) (hΦ_bdd : ∀ x, |Φ x| ≤ MΦ)
    (hφ_meas : Measurable φ) (hφ_bdd : ∀ x, |φ x| ≤ Mφ)
    (hpoisson : ∀ x,
      -multivariateDiffusionGenerator b (fun y ↦ σ y * (σ y)ᵀ) Φ x = centeringProj π φ x)
    (hinv_sq : ∫ x, multivariateDiffusionGenerator b (fun y ↦ σ y * (σ y)ᵀ) (Φ ^ 2) x ∂π = 0)
    (hint1 : Integrable (fun x ↦ Φ x *
      (-multivariateDiffusionGenerator b (fun y ↦ σ y * (σ y)ᵀ) Φ x)) π)
    (hint2 : Integrable (fun x ↦
      ∑ k : Fin m, (∑ i : Fin d, σ x i k * coordPartial i Φ x) ^ 2) π)
    (hκ : ∀ Δt, 0 < Δt → Δt ≤ Δt₀ → IsMarkovKernel (κ Δt))
    (hπ_dt : ∀ Δt, 0 < Δt → Δt ≤ Δt₀ → IsProbabilityMeasure (π_dt Δt))
    (hinv : ∀ Δt, 0 < Δt → Δt ≤ Δt₀ → (κ Δt).Invariant (π_dt Δt))
    (hD : ∀ Δt, 0 < Δt → Δt ≤ Δt₀ → IsDoeblinMinorized (κ Δt ^ n₀ Δt) (ε Δt) (ν Δt))
    (hn₀ : ∀ Δt, 0 < Δt → Δt ≤ Δt₀ → 0 < n₀ Δt)
    (hε : ∀ Δt, 0 < Δt → Δt ≤ Δt₀ → 0 < ε Δt)
    (hop_exp : ∀ Δt, 0 < Δt → Δt ≤ Δt₀ → ∀ x,
      (κ Δt).integralOp Φ x =
        Φ x + Δt * multivariateDiffusionGenerator b (fun y ↦ σ y * (σ y)ᵀ) Φ x +
          Δt ^ 2 * ρ Δt x)
    (hρ_L2 : ∀ Δt, 0 < Δt → Δt ≤ Δt₀ → Real.sqrt (∫ x, (ρ Δt x) ^ 2 ∂(π_dt Δt)) ≤ C_ρ)
    (hρ_decay : ∀ Δt, 0 < Δt → Δt ≤ Δt₀ → ∀ n : ℕ,
      Real.sqrt (∫ x, (((κ Δt) ^ n).integralOp (centeringProj (π_dt Δt) (ρ Δt)) x) ^ 2
        ∂(π_dt Δt)) ≤
        C₀ * Real.exp (-γ * (n : ℝ) * Δt) *
          Real.sqrt (∫ x, (centeringProj (π_dt Δt) (ρ Δt) x) ^ 2 ∂(π_dt Δt)))
    (hbias : ∀ Δt, 0 < Δt → Δt ≤ Δt₀ →
      |(∫ x, Φ x * centeringProj π φ x ∂(π_dt Δt)) -
        ∫ x, Φ x * centeringProj π φ x ∂π| ≤ C₁ * Δt) :
    (fun Δt : ℝ ↦ discreteAsymptoticVar Δt (κ Δt) (π_dt Δt) φ -
        continuousAsymptoticVar π σ Φ) =O[𝓝[>] (0 : ℝ)] fun Δt : ℝ ↦ Δt := by
  have hMφ : 0 ≤ Mφ := (abs_nonneg (φ 0)).trans (hφ_bdd 0)
  have hMΦ : 0 ≤ MΦ := (abs_nonneg (Φ 0)).trans (hΦ_bdd 0)
  have hC_ρ : 0 ≤ C_ρ := (Real.sqrt_nonneg _).trans (hρ_L2 Δt₀ hΔt₀ le_rfl)
  have hΦ_meas : Measurable Φ := hΦ.continuous.measurable
  have hv_cont : continuousAsymptoticVar π σ Φ = 2 * ∫ x, Φ x * centeringProj π φ x ∂π := by
    rw [continuousAsymptoticVar_eq_two_mul_integral_neg_generator hΦ hinv_sq hint1 hint2]
    simp_rw [hpoisson]
  let C₀' : ℝ := max C₀ 0
  let C_tot : ℝ :=
    2 * (MΦ * C_ρ + C₁) + 4 * Mφ * C₀' * C_ρ * ((1 + γ * Δt₀) / γ) + (2 * Mφ) ^ 2
  refine Asymptotics.isBigO_iff.mpr ⟨C_tot, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hΔt₀] with Δt ⟨hΔt, hlt⟩
  have hle : Δt ≤ Δt₀ := hlt.le
  have : IsMarkovKernel (κ Δt) := hκ Δt hΔt hle
  have : IsProbabilityMeasure (π_dt Δt) := hπ_dt Δt hΔt hle
  have hinv_dt := hinv Δt hΔt hle
  have hD_dt := hD Δt hΔt hle
  have hn₀_dt := hn₀ Δt hΔt hle
  have hε_dt := hε Δt hΔt hle
  set K := κ Δt
  set μ := π_dt Δt
  let φ₀ : (Fin d → ℝ) → ℝ := centeringProj μ φ
  let Φ₀ : (Fin d → ℝ) → ℝ := centeringProj μ Φ
  let ρ₀ : (Fin d → ℝ) → ℝ := centeringProj μ (ρ Δt)
  have hφ₀_eq : φ₀ = fun x ↦ φ x - ∫ y, φ y ∂μ := funext fun x ↦ centeringProj_apply μ φ x
  have hΦ₀_eq : Φ₀ = fun x ↦ Φ x - ∫ y, Φ y ∂μ := funext fun x ↦ centeringProj_apply μ Φ x
  have hρ₀_eq : ρ₀ = fun x ↦ ρ Δt x - ∫ y, ρ Δt y ∂μ :=
    funext fun x ↦ centeringProj_apply μ (ρ Δt) x
  have hφ_int : Integrable φ μ := integrable_of_bounded' hφ_meas hφ_bdd
  have hΦ_int : Integrable Φ μ := integrable_of_bounded' hΦ_meas hΦ_bdd
  have hmean_φ_bdd : |∫ y, φ y ∂μ| ≤ Mφ := by
    calc |∫ y, φ y ∂μ| ≤ ∫ y, |φ y| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _ : Fin d → ℝ, Mφ ∂μ := integral_mono hφ_int.abs (integrable_const Mφ) hφ_bdd
      _ = Mφ := by simp [probReal_univ]
  have hmean_Φ_bdd : |∫ y, Φ y ∂μ| ≤ MΦ := by
    calc |∫ y, Φ y ∂μ| ≤ ∫ y, |Φ y| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _ : Fin d → ℝ, MΦ ∂μ := integral_mono hΦ_int.abs (integrable_const MΦ) hΦ_bdd
      _ = MΦ := by simp [probReal_univ]
  have hφ₀_meas : Measurable φ₀ := by rw [hφ₀_eq]; exact hφ_meas.sub measurable_const
  have hφ₀_bdd : ∀ x, |φ₀ x| ≤ 2 * Mφ := fun x ↦ by
    rw [hφ₀_eq]; exact (abs_sub _ _).trans (by linarith [hφ_bdd x, hmean_φ_bdd])
  have hΦ₀_meas : Measurable Φ₀ := by rw [hΦ₀_eq]; exact hΦ_meas.sub measurable_const
  have hΦ₀_bdd : ∀ x, |Φ₀ x| ≤ 2 * MΦ := fun x ↦ by
    rw [hΦ₀_eq]; exact (abs_sub _ _).trans (by linarith [hΦ_bdd x, hmean_Φ_bdd])
  have hKΦ_meas : Measurable (K.integralOp Φ) := K.measurable_integralOp hΦ_meas
  have hKΦ_bdd : ∀ x, |K.integralOp Φ x| ≤ MΦ := K.abs_integralOp_le hMΦ hΦ_bdd
  have hρ_formula : ∀ x, ρ Δt x =
      (Δt ^ 2)⁻¹ * (K.integralOp Φ x - Φ x + Δt * centeringProj π φ x) := fun x ↦ by
    have h1 : K.integralOp Φ x =
        Φ x + Δt * multivariateDiffusionGenerator b (fun y ↦ σ y * (σ y)ᵀ) Φ x +
          Δt ^ 2 * ρ Δt x := hop_exp Δt hΔt hle x
    have h2 : multivariateDiffusionGenerator b (fun y ↦ σ y * (σ y)ᵀ) Φ x =
        -centeringProj π φ x := by linarith [hpoisson x]
    have hΔt2 : Δt ^ 2 ≠ 0 := pow_ne_zero 2 hΔt.ne'
    have h3 : Δt ^ 2 * ρ Δt x = K.integralOp Φ x - Φ x + Δt * centeringProj π φ x := by
      rw [h2] at h1; linarith [h1]
    rw [← h3, inv_mul_cancel_left₀ hΔt2]
  have hρ_meas : Measurable (ρ Δt) := by
    have heq : ρ Δt = fun x ↦
        (Δt ^ 2)⁻¹ * (K.integralOp Φ x - Φ x + Δt * (φ x - ∫ y, φ y ∂π)) := by
      ext x; rw [hρ_formula x, centeringProj_apply]
    rw [heq]
    exact measurable_const.mul
      ((hKΦ_meas.sub hΦ_meas).add (measurable_const.mul (hφ_meas.sub measurable_const)))
  let Mρ : ℝ := (Δt ^ 2)⁻¹ * (2 * MΦ + Δt * (Mφ + |∫ y, φ y ∂π|))
  have hρ_bdd : ∀ x, |ρ Δt x| ≤ Mρ := fun x ↦ by
    rw [hρ_formula x, centeringProj_apply, abs_mul, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hΔt))]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr (sq_pos_of_pos hΔt)).le
    calc |K.integralOp Φ x - Φ x + Δt * (φ x - ∫ y, φ y ∂π)|
        ≤ |K.integralOp Φ x - Φ x| + |Δt * (φ x - ∫ y, φ y ∂π)| := abs_add_le _ _
      _ ≤ (|K.integralOp Φ x| + |Φ x|) + Δt * (|φ x| + |∫ y, φ y ∂π|) := by
          rw [abs_mul, abs_of_pos hΔt]
          exact add_le_add (abs_sub _ _) (mul_le_mul_of_nonneg_left (abs_sub _ _) hΔt.le)
      _ ≤ 2 * MΦ + Δt * (Mφ + |∫ y, φ y ∂π|) := by
          have h1 : |K.integralOp Φ x| + |Φ x| ≤ 2 * MΦ := by linarith [hKΦ_bdd x, hΦ_bdd x]
          have h2 : |φ x| + |∫ y, φ y ∂π| ≤ Mφ + |∫ y, φ y ∂π| := by linarith [hφ_bdd x]
          exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 hΔt.le)
  have hρ_mem : MemLp (ρ Δt) 2 μ :=
    MemLp.of_bound hρ_meas.aestronglyMeasurable Mρ
      (.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using hρ_bdd x)
  have hρ_int : Integrable (ρ Δt) μ := hρ_mem.integrable one_le_two
  have hρ₀_meas : Measurable ρ₀ := by rw [hρ₀_eq]; exact hρ_meas.sub measurable_const
  let Mρ₀ : ℝ := Mρ + |∫ y, ρ Δt y ∂μ|
  have hρ₀_bdd : ∀ x, |ρ₀ x| ≤ Mρ₀ := fun x ↦ by
    rw [hρ₀_eq]; exact (abs_sub _ _).trans (add_le_add (hρ_bdd x) le_rfl)
  -- Step 1: Mean bias from one-step expansion and invariance of μ = π_dt Δt
  have hmean_diff : (∫ x, φ x ∂μ) - ∫ y, φ y ∂π = Δt * ∫ x, ρ Δt x ∂μ := by
    have hK_int : ∫ x, K.integralOp Φ x ∂μ = ∫ x, Φ x ∂μ :=
      Kernel.integral_integralOp_eq_of_invariant hinv_dt hΦ_meas hΦ_bdd
    have hexp_fn : K.integralOp Φ = fun x ↦
        (Φ x - Δt * (φ x - ∫ y, φ y ∂π)) + Δt ^ 2 * ρ Δt x := by
      ext x
      have h1 : K.integralOp Φ x =
          Φ x + Δt * multivariateDiffusionGenerator b (fun y ↦ σ y * (σ y)ᵀ) Φ x +
            Δt ^ 2 * ρ Δt x := hop_exp Δt hΔt hle x
      have h2 : multivariateDiffusionGenerator b (fun y ↦ σ y * (σ y)ᵀ) Φ x =
          -(φ x - ∫ y, φ y ∂π) := by
        have hp := hpoisson x
        rw [centeringProj_apply] at hp
        linarith [hp]
      rw [h2] at h1
      linarith [h1]
    have hint_rhs : ∫ x, K.integralOp Φ x ∂μ =
        ∫ x, Φ x ∂μ - Δt * ((∫ x, φ x ∂μ) - ∫ y, φ y ∂π) + Δt ^ 2 * ∫ x, ρ Δt x ∂μ := by
      have hsub_φ : Integrable (fun x ↦ Δt * (φ x - ∫ y, φ y ∂π)) μ :=
        (hφ_int.sub (integrable_const _)).const_mul Δt
      rw [hexp_fn,
        integral_add (f := fun x ↦ Φ x - Δt * (φ x - ∫ y, φ y ∂π))
          (g := fun x ↦ Δt ^ 2 * ρ Δt x) (hΦ_int.sub hsub_φ) (hρ_int.const_mul (Δt ^ 2)),
        integral_sub (f := Φ) (g := fun x ↦ Δt * (φ x - ∫ y, φ y ∂π)) hΦ_int hsub_φ,
        integral_const_mul, integral_const_mul,
        integral_sub (f := φ) (g := fun _ ↦ ∫ y, φ y ∂π) hφ_int (integrable_const _),
        integral_const, probReal_univ, one_smul]
    have hmul : Δt * ((∫ x, φ x ∂μ) - ∫ y, φ y ∂π) = Δt * (Δt * ∫ x, ρ Δt x ∂μ) := by
      linarith [hK_int, hint_rhs]
    exact mul_left_cancel₀ hΔt.ne' hmul
  have hρ_mean_le : |∫ x, ρ Δt x ∂μ| ≤ C_ρ := by
    have hcs := abs_integral_mul_le_sqrt_sq (memLp_const (1 : ℝ)) hρ_mem
    simp only [one_mul, one_pow, integral_const, probReal_univ, smul_eq_mul, mul_one,
      Real.sqrt_one] at hcs
    exact hcs.trans (hρ_L2 Δt hΔt hle)
  have hmean_diff_le : |(∫ x, φ x ∂μ) - ∫ y, φ y ∂π| ≤ C_ρ * Δt := by
    rw [hmean_diff, abs_mul, abs_of_pos hΔt, mul_comm]
    exact mul_le_mul_of_nonneg_right hρ_mean_le hΔt.le
  -- Step 2: Pointwise identity Δt * φ₀ = (Φ₀ - K Φ₀) + Δt² * ρ₀
  have hstep_pt : ∀ x, Δt * φ₀ x = (Φ₀ x - K.integralOp Φ₀ x) + Δt ^ 2 * ρ₀ x := fun x ↦ by
    have hKΦ₀ : K.integralOp Φ₀ x = K.integralOp Φ x - ∫ y, Φ y ∂μ := by
      rw [Kernel.integralOp_apply, hΦ₀_eq,
        integral_sub (integrable_of_bounded' hΦ_meas hΦ_bdd) (integrable_const _),
        integral_const, probReal_univ, one_smul, Kernel.integralOp_apply]
    have h1 : K.integralOp Φ x =
        Φ x + Δt * multivariateDiffusionGenerator b (fun y ↦ σ y * (σ y)ᵀ) Φ x +
          Δt ^ 2 * ρ Δt x := hop_exp Δt hΔt hle x
    have h2 : multivariateDiffusionGenerator b (fun y ↦ σ y * (σ y)ᵀ) Φ x =
        -(φ x - ∫ y, φ y ∂π) := by
      have hp := hpoisson x
      rw [centeringProj_apply] at hp
      linarith [hp]
    rw [h2] at h1
    have h3 : φ₀ x = φ x - ∫ y, φ y ∂μ := congrFun hφ₀_eq x
    have h4 : Φ₀ x = Φ x - ∫ y, Φ y ∂μ := congrFun hΦ₀_eq x
    have h5 : ρ₀ x = ρ Δt x - ∫ y, ρ Δt y ∂μ := congrFun hρ₀_eq x
    rw [hKΦ₀, h3, h4, h5]
    nlinarith [hmean_diff, h1]
  -- Step 3: Autocorrelation sequences a, b_seq, c and telescoping identity
  let a : ℕ → ℝ := fun n ↦ ∫ x, φ₀ x * (K ^ n).integralOp φ₀ x ∂μ
  let b_seq : ℕ → ℝ := fun n ↦ ∫ x, φ₀ x * (K ^ n).integralOp Φ₀ x ∂μ
  let c : ℕ → ℝ := fun n ↦ ∫ x, φ₀ x * (K ^ n).integralOp ρ₀ x ∂μ
  have hφ₀_L2 : Real.sqrt (∫ x, φ₀ x ^ 2 ∂μ) ≤ 2 * Mφ := by
    have hsq : ∫ x, φ₀ x ^ 2 ∂μ ≤ (2 * Mφ) ^ 2 := by
      have h1 : Integrable (fun x ↦ φ₀ x ^ 2) μ :=
        integrable_of_bounded' (hφ₀_meas.pow_const 2) fun x ↦ by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hφ₀_bdd x) 2
      exact (integral_mono h1 (integrable_const _) fun x ↦ by
        rw [← sq_abs (φ₀ x)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hφ₀_bdd x) 2).trans_eq (by simp [probReal_univ])
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by linarith))
  have hρ₀_L2 : Real.sqrt (∫ x, ρ₀ x ^ 2 ∂μ) ≤ C_ρ := by
    have hvar : ∫ x, ρ₀ x ^ 2 ∂μ ≤ ∫ x, ρ Δt x ^ 2 ∂μ := by
      let mρ : ℝ := ∫ y, ρ Δt y ∂μ
      have hrew : (fun x ↦ ρ₀ x ^ 2) = fun x ↦ (ρ Δt x ^ 2 - 2 * mρ * ρ Δt x) + mρ ^ 2 := by
        ext x; rw [hρ₀_eq]; ring
      rw [hrew,
        integral_add (f := fun x ↦ ρ Δt x ^ 2 - 2 * mρ * ρ Δt x) (g := fun _ ↦ mρ ^ 2)
          (hρ_mem.integrable_sq.sub (hρ_int.const_mul (2 * mρ))) (integrable_const _),
        integral_sub (f := fun x ↦ ρ Δt x ^ 2) (g := fun x ↦ 2 * mρ * ρ Δt x)
          hρ_mem.integrable_sq (hρ_int.const_mul (2 * mρ)),
        integral_const_mul, integral_const, probReal_univ, one_smul]
      nlinarith [sq_nonneg mρ]
    exact (Real.sqrt_le_sqrt hvar).trans (hρ_L2 Δt hΔt hle)
  have hφ₀_mem : MemLp φ₀ 2 μ :=
    MemLp.of_bound hφ₀_meas.aestronglyMeasurable (2 * Mφ)
      (.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using hφ₀_bdd x)
  have hMρ₀_nn : 0 ≤ Mρ₀ := (abs_nonneg (ρ₀ 0)).trans (hρ₀_bdd 0)
  have hc_bdd : ∀ n : ℕ, |c n| ≤ (2 * Mφ * C₀' * C_ρ) * (Real.exp (-γ * Δt)) ^ n := fun n ↦ by
    have hKnρ_mem : MemLp ((K ^ n).integralOp ρ₀) 2 μ :=
      MemLp.of_bound ((K ^ n).measurable_integralOp hρ₀_meas).aestronglyMeasurable Mρ₀
        (.of_forall fun x ↦ by
          simpa only [Real.norm_eq_abs] using (K ^ n).abs_integralOp_le hMρ₀_nn hρ₀_bdd x)
    have hcs := abs_integral_mul_le_sqrt_sq hφ₀_mem hKnρ_mem
    have hdec := hρ_decay Δt hΔt hle n
    have hdec' : Real.sqrt (∫ x, ((K ^ n).integralOp ρ₀ x) ^ 2 ∂μ) ≤
        C₀' * Real.exp (-γ * (n : ℝ) * Δt) * C_ρ := by
      calc Real.sqrt (∫ x, ((K ^ n).integralOp ρ₀ x) ^ 2 ∂μ)
          ≤ C₀ * Real.exp (-γ * (n : ℝ) * Δt) * Real.sqrt (∫ x, ρ₀ x ^ 2 ∂μ) := hdec
        _ ≤ C₀' * Real.exp (-γ * (n : ℝ) * Δt) * Real.sqrt (∫ x, ρ₀ x ^ 2 ∂μ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_left C₀ 0) (Real.exp_pos _).le)
              (Real.sqrt_nonneg _)
        _ ≤ C₀' * Real.exp (-γ * (n : ℝ) * Δt) * C_ρ :=
            mul_le_mul_of_nonneg_left hρ₀_L2
              (mul_nonneg (le_max_right C₀ 0) (Real.exp_pos _).le)
    have hexp_pow : Real.exp (-γ * (n : ℝ) * Δt) = (Real.exp (-γ * Δt)) ^ n := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hexp_pow] at hdec'
    calc |c n|
        ≤ Real.sqrt (∫ x, φ₀ x ^ 2 ∂μ) *
            Real.sqrt (∫ x, ((K ^ n).integralOp ρ₀ x) ^ 2 ∂μ) := hcs
      _ ≤ (2 * Mφ) * (C₀' * (Real.exp (-γ * Δt)) ^ n * C_ρ) :=
          mul_le_mul hφ₀_L2 hdec' (Real.sqrt_nonneg _) (by linarith)
      _ = (2 * Mφ * C₀' * C_ρ) * (Real.exp (-γ * Δt)) ^ n := by ring
  have hq0 : 0 ≤ Real.exp (-γ * Δt) := (Real.exp_pos _).le
  have hq1 : Real.exp (-γ * Δt) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hc_norm_sum : Summable fun n : ℕ ↦ ‖c n‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ by simpa only [Real.norm_eq_abs] using hc_bdd n)
      ((summable_geometric_of_lt_one hq0 hq1).mul_left (2 * Mφ * C₀' * C_ρ))
  have hc_sum : Summable c := hc_norm_sum.of_norm
  have hc_tsum_le : |∑' n : ℕ, c n| ≤ (2 * Mφ * C₀' * C_ρ) * (1 - Real.exp (-γ * Δt))⁻¹ := by
    calc |∑' n : ℕ, c n|
        = ‖∑' n : ℕ, c n‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' n : ℕ, ‖c n‖ := norm_tsum_le_tsum_norm hc_norm_sum
      _ ≤ ∑' n : ℕ, (2 * Mφ * C₀' * C_ρ) * (Real.exp (-γ * Δt)) ^ n :=
          hc_norm_sum.tsum_le_tsum (fun n ↦ by simpa only [Real.norm_eq_abs] using hc_bdd n)
            ((summable_geometric_of_lt_one hq0 hq1).mul_left _)
      _ = (2 * Mφ * C₀' * C_ρ) * (1 - Real.exp (-γ * Δt))⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
  have ha_sum : Summable a := by
    obtain ⟨C_φ, _, r, hr0, hr1, hgeom⟩ :=
      Kernel.exists_geom_bound_integralOp_pow_sub_integral hD_dt hn₀_dt hε_dt hinv_dt
        hφ_meas hφ_bdd
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hr0 hr1).mul_left
      (2 * Mφ * C_φ)) fun n ↦ ?_
    rw [Real.norm_eq_abs]
    have hKn_bdd : ∀ x, |φ₀ x * (K ^ n).integralOp φ₀ x| ≤ (2 * Mφ) * (C_φ * r ^ n) := fun x ↦ by
      rw [abs_mul]
      have hg := hgeom n x
      rw [← hφ₀_eq] at hg
      exact mul_le_mul (hφ₀_bdd x) hg (abs_nonneg _) (by linarith)
    have hKn_int : Integrable (fun x ↦ φ₀ x * (K ^ n).integralOp φ₀ x) μ :=
      integrable_of_bounded' (hφ₀_meas.mul ((K ^ n).measurable_integralOp hφ₀_meas)) hKn_bdd
    calc |a n| ≤ ∫ x, |φ₀ x * (K ^ n).integralOp φ₀ x| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _ : Fin d → ℝ, (2 * Mφ) * (C_φ * r ^ n) ∂μ :=
          integral_mono hKn_int.abs (integrable_const _) hKn_bdd
      _ = (2 * Mφ * C_φ) * r ^ n := by simp [probReal_univ, mul_assoc]
  have hb_tendsto : Tendsto b_seq atTop (𝓝 0) := by
    obtain ⟨C_Φ, _, r, hr0, hr1, hgeom⟩ :=
      Kernel.exists_geom_bound_integralOp_pow_sub_integral hD_dt hn₀_dt hε_dt hinv_dt
        hΦ_meas hΦ_bdd
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul (2 * Mφ * C_Φ))
    rw [Real.norm_eq_abs]
    have hKn_bdd : ∀ x, |φ₀ x * (K ^ n).integralOp Φ₀ x| ≤ (2 * Mφ) * (C_Φ * r ^ n) := fun x ↦ by
      rw [abs_mul]
      have hg := hgeom n x
      rw [← hΦ₀_eq] at hg
      exact mul_le_mul (hφ₀_bdd x) hg (abs_nonneg _) (by linarith)
    have hKn_int : Integrable (fun x ↦ φ₀ x * (K ^ n).integralOp Φ₀ x) μ :=
      integrable_of_bounded' (hφ₀_meas.mul ((K ^ n).measurable_integralOp hΦ₀_meas)) hKn_bdd
    calc |b_seq n| ≤ ∫ x, |φ₀ x * (K ^ n).integralOp Φ₀ x| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _ : Fin d → ℝ, (2 * Mφ) * (C_Φ * r ^ n) ∂μ :=
          integral_mono hKn_int.abs (integrable_const _) hKn_bdd
      _ = (2 * Mφ * C_Φ) * r ^ n := by simp [probReal_univ, mul_assoc]
  have hrel : ∀ n : ℕ, Δt * a n = (b_seq n - b_seq (n + 1)) + Δt ^ 2 * c n := fun n ↦ by
    have hpt : ∀ x, Δt * (K ^ n).integralOp φ₀ x =
        ((K ^ n).integralOp Φ₀ x - (K ^ (n + 1)).integralOp Φ₀ x) +
          Δt ^ 2 * (K ^ n).integralOp ρ₀ x := fun x ↦ by
      have hKΦ₀_meas : Measurable (K.integralOp Φ₀) := K.measurable_integralOp hΦ₀_meas
      have hKΦ₀_bdd : ∀ y, |K.integralOp Φ₀ y| ≤ 2 * MΦ := K.abs_integralOp_le (by linarith) hΦ₀_bdd
      have h1 : (K ^ n).integralOp (fun y ↦ Δt * φ₀ y) x = Δt * (K ^ n).integralOp φ₀ x :=
        (K ^ n).integralOp_const_mul Δt φ₀ x
      rw [← h1]
      have hfn : (fun y ↦ Δt * φ₀ y) =
          fun y ↦ (Φ₀ y - K.integralOp Φ₀ y) + Δt ^ 2 * ρ₀ y := funext hstep_pt
      rw [hfn,
        Kernel.integralOp_add (f := fun y ↦ Φ₀ y - K.integralOp Φ₀ y)
          (g := fun y ↦ Δt ^ 2 * ρ₀ y)
          ((integrable_of_bounded' hΦ₀_meas hΦ₀_bdd).sub
            (integrable_of_bounded' hKΦ₀_meas hKΦ₀_bdd))
          ((integrable_of_bounded' hρ₀_meas hρ₀_bdd).const_mul (Δt ^ 2)),
        Kernel.integralOp_sub (integrable_of_bounded' hΦ₀_meas hΦ₀_bdd)
          (integrable_of_bounded' hKΦ₀_meas hKΦ₀_bdd),
        Kernel.integralOp_const_mul,
        integralOp_pow_integralOp K hΦ₀_meas hΦ₀_bdd n x]
    have hmul_int (f : (Fin d → ℝ) → ℝ) {Mf : ℝ} (hf : Measurable f) (hf_bdd : ∀ y, |f y| ≤ Mf) :
        Integrable (fun x ↦ φ₀ x * f x) μ :=
      integrable_of_bounded' (hφ₀_meas.mul hf) fun x ↦ by
        rw [abs_mul]
        exact mul_le_mul (hφ₀_bdd x) ((hf_bdd x).trans (le_max_left Mf 0)) (abs_nonneg _)
          (by linarith)
    have hI1 : Integrable (fun x ↦ φ₀ x * (K ^ n).integralOp Φ₀ x) μ :=
      hmul_int _ ((K ^ n).measurable_integralOp hΦ₀_meas)
        ((K ^ n).abs_integralOp_le (by linarith) hΦ₀_bdd)
    have hI2 : Integrable (fun x ↦ φ₀ x * (K ^ (n + 1)).integralOp Φ₀ x) μ :=
      hmul_int _ ((K ^ (n + 1)).measurable_integralOp hΦ₀_meas)
        ((K ^ (n + 1)).abs_integralOp_le (by linarith) hΦ₀_bdd)
    have hI3 : Integrable (fun x ↦ φ₀ x * (K ^ n).integralOp ρ₀ x) μ :=
      hmul_int _ ((K ^ n).measurable_integralOp hρ₀_meas)
        ((K ^ n).abs_integralOp_le hMρ₀_nn hρ₀_bdd)
    have hfn2 : (fun x ↦ Δt * (φ₀ x * (K ^ n).integralOp φ₀ x)) =
        fun x ↦ (φ₀ x * (K ^ n).integralOp Φ₀ x - φ₀ x * (K ^ (n + 1)).integralOp Φ₀ x) +
          Δt ^ 2 * (φ₀ x * (K ^ n).integralOp ρ₀ x) := by
      ext x
      have hx := hpt x
      calc Δt * (φ₀ x * (K ^ n).integralOp φ₀ x)
          = φ₀ x * (Δt * (K ^ n).integralOp φ₀ x) := by ring
        _ = φ₀ x * (((K ^ n).integralOp Φ₀ x - (K ^ (n + 1)).integralOp Φ₀ x) +
              Δt ^ 2 * (K ^ n).integralOp ρ₀ x) := by rw [hx]
        _ = (φ₀ x * (K ^ n).integralOp Φ₀ x - φ₀ x * (K ^ (n + 1)).integralOp Φ₀ x) +
              Δt ^ 2 * (φ₀ x * (K ^ n).integralOp ρ₀ x) := by ring
    dsimp only [a, b_seq, c]
    rw [← integral_const_mul, hfn2,
      integral_add (f := fun x ↦ φ₀ x * (K ^ n).integralOp Φ₀ x -
          φ₀ x * (K ^ (n + 1)).integralOp Φ₀ x)
        (g := fun x ↦ Δt ^ 2 * (φ₀ x * (K ^ n).integralOp ρ₀ x))
        (hI1.sub hI2) (hI3.const_mul (Δt ^ 2)),
      integral_sub (f := fun x ↦ φ₀ x * (K ^ n).integralOp Φ₀ x)
        (g := fun x ↦ φ₀ x * (K ^ (n + 1)).integralOp Φ₀ x) hI1 hI2,
      integral_const_mul]
  have htsum_eq : ∑' n : ℕ, Δt * a n = b_seq 0 + Δt ^ 2 * ∑' n : ℕ, c n := by
    have hL : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, Δt * a n) atTop
        (𝓝 (∑' n : ℕ, Δt * a n)) := (ha_sum.mul_left Δt).hasSum.tendsto_sum_nat
    have hR : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, Δt * a n) atTop
        (𝓝 (b_seq 0 + Δt ^ 2 * ∑' n : ℕ, c n)) := by
      have hpartial : ∀ N : ℕ, ∑ n ∈ Finset.range N, Δt * a n =
          (b_seq 0 - b_seq N) + Δt ^ 2 * ∑ n ∈ Finset.range N, c n := fun N ↦ by
        simp_rw [hrel, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_range_sub' b_seq N]
      simp_rw [hpartial]
      simpa only [sub_zero] using
        (tendsto_const_nhds.sub hb_tendsto).add (hc_sum.hasSum.tendsto_sum_nat.const_mul (Δt ^ 2))
    exact tendsto_nhds_unique hL hR
  -- Step 4: Express discreteAsymptoticVar via b_seq 0, c, and a 0
  have ha0 : a 0 = ∫ x, φ₀ x ^ 2 ∂μ := by
    dsimp only [a]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [Kernel.integralOp_pow_zero K hφ₀_meas x, sq]
  have hvar_eq : discreteAsymptoticVar Δt K μ φ =
      2 * b_seq 0 + 2 * (Δt ^ 2 * ∑' n : ℕ, c n) - Δt * a 0 := by
    rw [discreteAsymptoticVar_eq_autocorr_tsum Δt hD_dt hn₀_dt hε_dt hinv_dt hφ_meas hφ_bdd]
    have hsplit := ha_sum.tsum_eq_zero_add
    have htsum_mul : ∑' n : ℕ, Δt * a n = Δt * ∑' n : ℕ, a n := tsum_mul_left
    have hmul_split : Δt * ∑' n : ℕ, a n = Δt * a 0 + Δt * ∑' n : ℕ, a (n + 1) := by
      rw [hsplit, mul_add]
    change Δt * ∫ x, φ₀ x ^ 2 ∂μ + 2 * Δt * ∑' n : ℕ, a (n + 1) = _
    rw [← ha0]
    linarith [htsum_mul, hmul_split, htsum_eq]
  -- Step 5: Compare b_seq 0 with ∫ Φ (Π_π φ) dπ
  have hb0_eq : b_seq 0 = ∫ x, Φ x * φ₀ x ∂μ := by
    dsimp only [b_seq]
    have hfn : (fun x ↦ φ₀ x * (K ^ 0).integralOp Φ₀ x) =
        fun x ↦ Φ x * φ₀ x - (∫ y, Φ y ∂μ) * φ₀ x := by
      ext x; rw [Kernel.integralOp_pow_zero K hΦ₀_meas x, hΦ₀_eq]; ring
    have hφ₀_int : Integrable φ₀ μ := integrable_of_bounded' hφ₀_meas hφ₀_bdd
    have hΦφ₀_int : Integrable (fun x ↦ Φ x * φ₀ x) μ :=
      integrable_of_bounded' (hΦ_meas.mul hφ₀_meas) fun x ↦ by
        rw [abs_mul]; exact mul_le_mul (hΦ_bdd x) (hφ₀_bdd x) (abs_nonneg _) hMΦ
    have hφ₀_zero : ∫ x, φ₀ x ∂μ = 0 := by
      rw [hφ₀_eq, integral_sub hφ_int (integrable_const _), integral_const, probReal_univ,
        one_smul, sub_self]
    rw [hfn, integral_sub hΦφ₀_int (hφ₀_int.const_mul _), integral_const_mul, hφ₀_zero,
      mul_zero, sub_zero]
  have hb0_diff : |b_seq 0 - ∫ x, Φ x * centeringProj π φ x ∂π| ≤ (MΦ * C_ρ + C₁) * Δt := by
    have hstep_μ : b_seq 0 - ∫ x, Φ x * centeringProj π φ x ∂μ =
        ((∫ y, φ y ∂π) - ∫ y, φ y ∂μ) * ∫ x, Φ x ∂μ := by
      rw [hb0_eq]
      have hI1 : Integrable (fun x ↦ Φ x * φ₀ x) μ :=
        integrable_of_bounded' (hΦ_meas.mul hφ₀_meas) fun x ↦ by
          rw [abs_mul]; exact mul_le_mul (hΦ_bdd x) (hφ₀_bdd x) (abs_nonneg _) hMΦ
      have hI2 : Integrable (fun x ↦ Φ x * centeringProj π φ x) μ :=
        integrable_of_bounded' (hΦ_meas.mul (hφ_meas.sub measurable_const)) fun x ↦ by
          rw [abs_mul, centeringProj_apply]
          exact mul_le_mul (hΦ_bdd x) ((abs_sub _ _).trans (add_le_add (hφ_bdd x) le_rfl))
            (abs_nonneg _) hMΦ
      rw [← integral_sub hI1 hI2, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      rw [hφ₀_eq, centeringProj_apply]; ring
    have hpart1 : |b_seq 0 - ∫ x, Φ x * centeringProj π φ x ∂μ| ≤ MΦ * C_ρ * Δt := by
      rw [hstep_μ, abs_mul, abs_sub_comm]
      calc |(∫ y, φ y ∂μ) - ∫ y, φ y ∂π| * |∫ x, Φ x ∂μ|
          ≤ (C_ρ * Δt) * MΦ :=
            mul_le_mul hmean_diff_le hmean_Φ_bdd (abs_nonneg _) (mul_nonneg hC_ρ hΔt.le)
        _ = MΦ * C_ρ * Δt := by ring
    calc |b_seq 0 - ∫ x, Φ x * centeringProj π φ x ∂π|
        = |(b_seq 0 - ∫ x, Φ x * centeringProj π φ x ∂μ) +
            ((∫ x, Φ x * centeringProj π φ x ∂μ) - ∫ x, Φ x * centeringProj π φ x ∂π)| := by
          congr 1; ring
      _ ≤ |b_seq 0 - ∫ x, Φ x * centeringProj π φ x ∂μ| +
            |(∫ x, Φ x * centeringProj π φ x ∂μ) - ∫ x, Φ x * centeringProj π φ x ∂π| :=
          abs_add_le _ _
      _ ≤ MΦ * C_ρ * Δt + C₁ * Δt := add_le_add hpart1 (hbias Δt hΔt hle)
      _ = (MΦ * C_ρ + C₁) * Δt := by ring
  -- Step 6: Combine all three O(Δt) bounds
  have hrem_bd : |Δt ^ 2 * ∑' n : ℕ, c n| ≤
      (2 * Mφ * C₀' * C_ρ * ((1 + γ * Δt₀) / γ)) * Δt := by
    rw [abs_mul, abs_of_pos (sq_pos_of_pos hΔt)]
    have hcoeff_nn : 0 ≤ 2 * Mφ * C₀' * C_ρ :=
      mul_nonneg (mul_nonneg (by linarith) (le_max_right C₀ 0)) hC_ρ
    calc Δt ^ 2 * |∑' n : ℕ, c n|
        ≤ Δt ^ 2 * ((2 * Mφ * C₀' * C_ρ) * (1 - Real.exp (-γ * Δt))⁻¹) :=
          mul_le_mul_of_nonneg_left hc_tsum_le (sq_pos_of_pos hΔt).le
      _ = (2 * Mφ * C₀' * C_ρ) * (Δt * (1 - Real.exp (-γ * Δt))⁻¹) * Δt := by ring
      _ ≤ (2 * Mφ * C₀' * C_ρ) * ((1 + γ * Δt₀) / γ) * Δt :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (mul_inv_one_sub_exp_le hγ hΔt hle) hcoeff_nn) hΔt.le
  have hdiag_bd : |Δt * a 0| ≤ (2 * Mφ) ^ 2 * Δt := by
    have ha0_nn : 0 ≤ a 0 := by rw [ha0]; exact integral_nonneg fun _ ↦ sq_nonneg _
    have ha0_le : a 0 ≤ (2 * Mφ) ^ 2 := by
      rw [ha0, ← Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg (φ₀ _))]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hφ₀_L2 2
    rw [abs_mul, abs_of_pos hΔt, abs_of_nonneg ha0_nn, mul_comm]
    exact mul_le_mul_of_nonneg_right ha0_le hΔt.le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hΔt]
  have hdiff_eq : discreteAsymptoticVar Δt K μ φ - continuousAsymptoticVar π σ Φ =
      (2 * (b_seq 0 - ∫ x, Φ x * centeringProj π φ x ∂π) + 2 * (Δt ^ 2 * ∑' n : ℕ, c n)) -
        Δt * a 0 := by
    rw [hvar_eq, hv_cont]; ring
  rw [hdiff_eq]
  calc |(2 * (b_seq 0 - ∫ x, Φ x * centeringProj π φ x ∂π) +
          2 * (Δt ^ 2 * ∑' n : ℕ, c n)) - Δt * a 0|
      ≤ |2 * (b_seq 0 - ∫ x, Φ x * centeringProj π φ x ∂π) +
          2 * (Δt ^ 2 * ∑' n : ℕ, c n)| + |Δt * a 0| := abs_sub _ _
    _ ≤ (|2 * (b_seq 0 - ∫ x, Φ x * centeringProj π φ x ∂π)| +
          |2 * (Δt ^ 2 * ∑' n : ℕ, c n)|) + |Δt * a 0| := add_le_add (abs_add_le _ _) le_rfl
    _ = 2 * |b_seq 0 - ∫ x, Φ x * centeringProj π φ x ∂π| +
          2 * |Δt ^ 2 * ∑' n : ℕ, c n| + |Δt * a 0| := by
        rw [abs_mul, abs_mul, abs_of_nonneg zero_le_two]
    _ ≤ 2 * ((MΦ * C_ρ + C₁) * Δt) +
          2 * ((2 * Mφ * C₀' * C_ρ * ((1 + γ * Δt₀) / γ)) * Δt) + (2 * Mφ) ^ 2 * Δt :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left hb0_diff zero_le_two)
          (mul_le_mul_of_nonneg_left hrem_bd zero_le_two)) hdiag_bd
    _ = C_tot * Δt := by dsimp only [C_tot]; ring

end DiscreteVarianceComparison

end Papers.arxiv_2605_10507
