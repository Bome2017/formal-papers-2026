module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhankun Luo, M. Berk Sahin, Antesh
   Upadhyay, Behzad Sharif, Abolfazl Hashemi, "RAMPAGE: RAndomized Mid-Point for debiAsed
   Gradient Extrapolation", arXiv:2603.22155 (v2), https://arxiv.org/abs/2603.22155. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_22155.MinMaxSfoTools

import Mathlib.Tactic.Positivity

/-!
# Stochastic Smooth Convex-Concave Min-Max Games

Formalization of Section 3.3.2 (`sec:games`, lines 401–421), Appendix E.3.2
(`thm:sfo_ergodic_rampage`, lines 724–731), Appendix F.7 (`sec:sfo_ergodic_rampage_plus`,
lines 1093–1155), and Appendix G.7 (`sec:sfo_ergodic_rampage`, lines 1493–1553) of
`arXiv:2603.22155v2` on `WithLp 2 (E₁ × E₂)` with `Optimization.saddleGradOp` under an unbiased,
bounded-variance Stochastic First-Order Oracle (`IsStochasticFirstOrderOracle`).

## Main declarations

- `sfo_ergodic_rampage`: `O(1/k) + O(η σ²)` expected saddle-gap rate for SFO RAMPAGE with
  `C_R = 22 / 5` (`4.4`).
- `sfo_ergodic_rampage_plus`: `O(1/k) + O(η σ²)` expected saddle-gap rate with variance-reduced
  `(3 / 4) η σ²` dominant noise floor (`3/2` numerator) for SFO RAMPAGE+ with `C_{R+} = 22 / 3`.

## Source correspondence

Read against `arXiv.tex` (`arXiv:2603.22155v2`):
- Theorem 6 (`thm:sfo_ergodic_rampage_plus`, Section 3.3.2, lines 411–420; Appendix F.7,
  `sec:sfo_ergodic_rampage_plus`, lines 1093–1155): `sfo_ergodic_rampage_plus`.
- Theorem 12 (`thm:sfo_ergodic_rampage`, Appendix E.3.2, lines 726–731; Appendix G.7,
  `sec:sfo_ergodic_rampage`, lines 1493–1553): `sfo_ergodic_rampage`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace RealInnerProductSpace ENNReal

namespace Papers.arxiv_2603_22155

section StochasticGames

private lemma sfo_rampage_pointwise {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → E} {L : ℝ} (hF : IsLipschitzOp L F) {η u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (θ w Fhat_θ : E) :
    let y := θ - (2 * η * u) • Fhat_θ
    η ^ 2 * ‖F y‖ ^ 2 - 2 * η * ⟪F y, θ - w⟫_ℝ + 2 * η * ⟪y - w, F y⟫_ℝ ≤
      η ^ 2 * (3 / 2 - 2 * u) * ‖F θ‖ ^ 2 +
        η ^ 2 * (-2 * u + 4 * η ^ 2 * L ^ 2 * u ^ 2 * (3 - 6 * u + 8 * u ^ 2)) * ‖Fhat_θ‖ ^ 2 +
        4 * η ^ 2 * u * ‖F θ - Fhat_θ‖ ^ 2 := by
  intro y; let A := F y - F θ; let N := F θ - Fhat_θ
  have hcomb : η ^ 2 * ‖F y‖ ^ 2 - 2 * η * ⟪F y, θ - w⟫_ℝ + 2 * η * ⟪y - w, F y⟫_ℝ =
      η ^ 2 * (1 - 2 * u) * ‖F y‖ ^ 2 - 2 * η ^ 2 * u * ‖Fhat_θ‖ ^ 2 +
        2 * η ^ 2 * u * ‖F y - Fhat_θ‖ ^ 2 := by
    have hsplit : -2 * η * ⟪F y, θ - w⟫_ℝ + 2 * η * ⟪y - w, F y⟫_ℝ =
        -4 * η ^ 2 * u * ⟪F y, Fhat_θ⟫_ℝ := by
      rw [show θ - w = (y - w) + (2 * η * u) • Fhat_θ by simp only [y]; abel, inner_add_right,
        inner_smul_right, real_inner_comm (F y) (y - w)]; ring
    have hre : η ^ 2 * ‖F y‖ ^ 2 - 2 * η * ⟪F y, θ - w⟫_ℝ + 2 * η * ⟪y - w, F y⟫_ℝ =
        η ^ 2 * ‖F y‖ ^ 2 + (-2 * η * ⟪F y, θ - w⟫_ℝ + 2 * η * ⟪y - w, F y⟫_ℝ) := by ring
    rw [hre, hsplit, norm_sub_sq_real (F y) Fhat_θ]; ring
  have hFy_exp : ‖F y‖ ^ 2 = ‖F θ‖ ^ 2 + 2 * ⟪F θ, A⟫_ℝ + ‖A‖ ^ 2 := by
    have h1 := norm_add_sq_real (F θ) A; rwa [show F θ + A = F y by simp only [A]; abel] at h1
  have hyoung : 2 * (1 - 2 * u) * ⟪F θ, A⟫_ℝ ≤
      (1 / 2 : ℝ) * ‖F θ‖ ^ 2 + 2 * (1 - 2 * u) ^ 2 * ‖A‖ ^ 2 := by
    have hsq := sq_nonneg ‖F θ - (2 * (1 - 2 * u)) • A‖
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs] at hsq
    linarith only [hsq]
  have hAN : ‖F y - Fhat_θ‖ ^ 2 ≤ 2 * ‖A‖ ^ 2 + 2 * ‖N‖ ^ 2 := by
    have htri := pow_le_pow_left₀ (norm_nonneg _)
      (by simpa only [show A + N = F y - Fhat_θ by simp only [A, N]; abel] using norm_add_le A N) 2
    nlinarith only [sq_nonneg (‖A‖ - ‖N‖), htri]
  have hA_lip : ‖A‖ ^ 2 ≤ 4 * η ^ 2 * L ^ 2 * u ^ 2 * ‖Fhat_θ‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (hF.norm_sub_le y θ) 2
    rw [show y - θ = -(2 * η * u) • Fhat_θ by simp only [y]; module, norm_smul, Real.norm_eq_abs,
      abs_neg, mul_pow, mul_pow, sq_abs] at h1; linarith only [h1]
  have h1 := mul_le_mul_of_nonneg_left hAN (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg η)) hu.1)
  have h2 := mul_le_mul_of_nonneg_left hyoung (sq_nonneg η)
  have h3 := mul_le_mul_of_nonneg_left hA_lip (mul_nonneg (sq_nonneg η)
    (by nlinarith only [sq_nonneg (1 - u), sq_nonneg u] : 0 ≤ 3 - 6 * u + 8 * u ^ 2))
  rw [hcomb, hFy_exp]; linarith only [h1, h2, h3]

private lemma sfo_rampagePlus_pointwise {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → E} {L : ℝ} (hF : IsLipschitzOp L F) {η u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (θ w Fhat_θ : E) :
    let y := θ - (2 * η * u) • Fhat_θ
    let yTilde := θ - (2 * η * (1 - u)) • Fhat_θ
    let Fbar := (1 / 2 : ℝ) • (F y + F yTilde)
    η ^ 2 * ‖Fbar‖ ^ 2 - 2 * η * ⟪Fbar, θ - w⟫_ℝ +
        η * (⟪y - w, F y⟫_ℝ + ⟪yTilde - w, F yTilde⟫_ℝ) ≤
      -(3 / 4 : ℝ) * η ^ 2 * ‖F θ‖ ^ 2 + 2 * η ^ 2 * ⟪F θ, F θ - Fhat_θ⟫_ℝ +
        η ^ 2 * ‖F θ - Fhat_θ‖ ^ 2 +
        η ^ 4 * L ^ 2 * (4 * (3 - 7 * u + 7 * u ^ 2)) * ‖Fhat_θ‖ ^ 2 := by
  intro y yTilde Fbar; let A := F y - F θ; let B := F yTilde - F θ; let N := F θ - Fhat_θ
  have hi : ∀ c : ℝ, ⟪F (θ - (2 * η * c) • Fhat_θ), θ - w⟫_ℝ =
      ⟪(θ - (2 * η * c) • Fhat_θ) - w, F (θ - (2 * η * c) • Fhat_θ)⟫_ℝ +
        2 * η * c * ⟪F (θ - (2 * η * c) • Fhat_θ), Fhat_θ⟫_ℝ := fun c ↦ by
    rw [show θ - w = (θ - (2 * η * c) • Fhat_θ - w) + (2 * η * c) • Fhat_θ by abel,
      inner_add_right, inner_smul_right, real_inner_comm (F _)]
  have hsplit : η * (⟪y - w, F y⟫_ℝ + ⟪yTilde - w, F yTilde⟫_ℝ) - 2 * η * ⟪Fbar, θ - w⟫_ℝ =
      -2 * η ^ 2 * u * ⟪F y, Fhat_θ⟫_ℝ - 2 * η ^ 2 * (1 - u) * ⟪F yTilde, Fhat_θ⟫_ℝ := by
    rw [show Fbar = (1 / 2 : ℝ) • (F y + F yTilde) from rfl, real_inner_smul_left,
      inner_add_left, hi u, hi (1 - u)]; ring
  have hFbar_sq : η ^ 2 * ‖Fbar‖ ^ 2 = (η ^ 2 / 2) * ‖F y‖ ^ 2 +
      (η ^ 2 / 2) * ‖F yTilde‖ ^ 2 - (η ^ 2 / 4) * ‖F y - F yTilde‖ ^ 2 := by
    simp only [Fbar, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow]
    rw [norm_add_sq_real (F y) (F yTilde), norm_sub_sq_real (F y) (F yTilde)]; ring
  have hRt : η ^ 2 * ‖Fbar‖ ^ 2 - 2 * η * ⟪Fbar, θ - w⟫_ℝ +
      η * (⟪y - w, F y⟫_ℝ + ⟪yTilde - w, F yTilde⟫_ℝ) = -η ^ 2 * ‖Fhat_θ‖ ^ 2 +
      η ^ 2 * (1 / 2 - u) * (‖F y‖ ^ 2 - ‖F yTilde‖ ^ 2) - (η ^ 2 / 4) * ‖F y - F yTilde‖ ^ 2 +
      η ^ 2 * u * ‖F y - Fhat_θ‖ ^ 2 + η ^ 2 * (1 - u) * ‖F yTilde - Fhat_θ‖ ^ 2 := by
    have hre : η ^ 2 * ‖Fbar‖ ^ 2 - 2 * η * ⟪Fbar, θ - w⟫_ℝ +
        η * (⟪y - w, F y⟫_ℝ + ⟪yTilde - w, F yTilde⟫_ℝ) = η ^ 2 * ‖Fbar‖ ^ 2 +
        (η * (⟪y - w, F y⟫_ℝ + ⟪yTilde - w, F yTilde⟫_ℝ) - 2 * η * ⟪Fbar, θ - w⟫_ℝ) := by ring
    rw [hre, hsplit, hFbar_sq, norm_sub_sq_real (F y) Fhat_θ,
      norm_sub_sq_real (F yTilde) Fhat_θ]; ring
  have hFh_eq : -η ^ 2 * ‖Fhat_θ‖ ^ 2 =
      -η ^ 2 * ‖F θ‖ ^ 2 + 2 * η ^ 2 * ⟪F θ, N⟫_ℝ - η ^ 2 * ‖N‖ ^ 2 := by
    have h1 := norm_sub_sq_real (F θ) N
    rw [show F θ - N = Fhat_θ by simp only [N]; abel] at h1; rw [h1]; ring
  have hdiff_eq : ‖F y‖ ^ 2 - ‖F yTilde‖ ^ 2 = 2 * ⟪F θ, A - B⟫_ℝ + ‖A‖ ^ 2 - ‖B‖ ^ 2 := by
    have h1 := norm_add_sq_real (F θ) A; have h2 := norm_add_sq_real (F θ) B
    rw [show F θ + A = F y by simp only [A]; abel] at h1
    rw [show F θ + B = F yTilde by simp only [B]; abel] at h2
    linarith only [h1, h2, show ⟪F θ, A - B⟫_ℝ = ⟪F θ, A⟫_ℝ - ⟪F θ, B⟫_ℝ from inner_sub_right _ _ _]
  have hyoung : (1 - 2 * u) * ⟪F θ, A - B⟫_ℝ ≤
      (1 / 4 : ℝ) * ‖F θ‖ ^ 2 + (1 - 2 * u) ^ 2 * ‖A - B‖ ^ 2 := by
    have hsq := sq_nonneg ‖(1 / 2 : ℝ) • F θ - (1 - 2 * u) • (A - B)‖
    rw [norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs] at hsq
    linarith only [hsq]
  have hAB_bd : ((1 - 2 * u) ^ 2 - 1 / 4) * ‖A - B‖ ^ 2 ≤
      (3 / 2 : ℝ) * ‖A‖ ^ 2 + (3 / 2 : ℝ) * ‖B‖ ^ 2 := by
    have hu1 : (1 - 2 * u) ^ 2 ≤ 1 := by nlinarith only [hu.1, hu.2]
    nlinarith only [sq_nonneg (‖A‖ - ‖B‖), sq_nonneg ‖A - B‖,
      pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le A B) 2, hu1]
  have htri2 : ∀ X Y : E, ‖X + Y‖ ^ 2 ≤ 2 * ‖X‖ ^ 2 + 2 * ‖Y‖ ^ 2 := fun X Y ↦ by
    nlinarith only [sq_nonneg (‖X‖ - ‖Y‖), pow_le_pow_left₀ (norm_nonneg _) (norm_add_le X Y) 2]
  have h1 : ‖F y - Fhat_θ‖ ^ 2 ≤ 2 * ‖A‖ ^ 2 + 2 * ‖N‖ ^ 2 := by
    simpa only [show A + N = F y - Fhat_θ by simp only [A, N]; abel] using htri2 A N
  have h2 : ‖F yTilde - Fhat_θ‖ ^ 2 ≤ 2 * ‖B‖ ^ 2 + 2 * ‖N‖ ^ 2 := by
    simpa only [show B + N = F yTilde - Fhat_θ by simp only [B, N]; abel] using htri2 B N
  have hlip : ∀ c : ℝ, ‖F (θ - (2 * η * c) • Fhat_θ) - F θ‖ ^ 2 ≤
      4 * η ^ 2 * L ^ 2 * c ^ 2 * ‖Fhat_θ‖ ^ 2 := fun c ↦ by
    have hL := pow_le_pow_left₀ (norm_nonneg _) (hF.norm_sub_le (θ - (2 * η * c) • Fhat_θ) θ) 2
    rw [show (θ - (2 * η * c) • Fhat_θ) - θ = -(2 * η * c) • Fhat_θ by module, norm_smul,
      Real.norm_eq_abs, abs_neg, mul_pow, mul_pow, sq_abs] at hL; linarith only [hL]
  have hm1 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (sq_nonneg η) hu.1)
  have hm2 := mul_le_mul_of_nonneg_left h2
    (mul_nonneg (sq_nonneg η) (by linarith [hu.2] : 0 ≤ 1 - u))
  have hmA := mul_le_mul_of_nonneg_left (hlip u)
    (mul_nonneg (sq_nonneg η) (by linarith [hu.1] : 0 ≤ 2 + u))
  have hmB := mul_le_mul_of_nonneg_left (hlip (1 - u))
    (mul_nonneg (sq_nonneg η) (by linarith [hu.2] : 0 ≤ 3 - u))
  have hmY := mul_le_mul_of_nonneg_left hyoung (sq_nonneg η)
  have hmAB := mul_le_mul_of_nonneg_left hAB_bd (sq_nonneg η)
  have hpoly : η ^ 2 * (2 + u) * (4 * η ^ 2 * L ^ 2 * u ^ 2 * ‖Fhat_θ‖ ^ 2) +
      η ^ 2 * (3 - u) * (4 * η ^ 2 * L ^ 2 * (1 - u) ^ 2 * ‖Fhat_θ‖ ^ 2) =
      η ^ 4 * L ^ 2 * (4 * (3 - 7 * u + 7 * u ^ 2)) * ‖Fhat_θ‖ ^ 2 := by ring
  rw [hRt, hFh_eq, hdiff_eq, show F y - F yTilde = A - B by simp only [A, B]; abel]
  linarith only [hm1, hm2, hmA, hmB, hmY, hmAB, hpoly]

/-- `O(1 / k) + O(η σ²)` expected ergodic saddle-gap convergence for stochastic first-order
oracle RAMPAGE on smooth convex-concave games with `C_R = 22 / 5` and step size
`0 < η ≤ 1 / (L √(2 C_R))`. -/
theorem sfo_ergodic_rampage {E₁ E₂ Ω Ξ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [MeasurableSpace E₁] [BorelSpace E₁] [SecondCountableTopology E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    [MeasurableSpace E₂] [BorelSpace E₂] [SecondCountableTopology E₂]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ξ] {D : Measure Ξ} [IsProbabilityMeasure D]
    {f : E₁ → E₂ → ℝ} {gx : E₁ → E₂ → E₁} {gy : E₁ → E₂ → E₂}
    (hconv : ∀ y, ConvexOn ℝ Set.univ (fun x ↦ f x y))
    (hconc : ∀ x, ConcaveOn ℝ Set.univ (fun y ↦ f x y))
    (hdx : ∀ x y, HasFDerivAt (fun x' ↦ f x' y) (innerSL ℝ (gx x y)) x)
    (hdy : ∀ x y, HasFDerivAt (fun y' ↦ f x y') (innerSL ℝ (gy x y)) y)
    {L σ η : ℝ} (hF : IsLipschitzOp L (Optimization.saddleGradOp gx gy))
    {Fhat : WithLp 2 (E₁ × E₂) → Ξ → WithLp 2 (E₁ × E₂)}
    (hSFO : IsStochasticFirstOrderOracle Fhat (Optimization.saddleGradOp gx gy) D σ)
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / (L * Real.sqrt (2 * (22 / 5))))
    {u : ℕ → Ω → ℝ} {ξ ζ : ℕ → Ω → Ξ}
    (hindep : iIndepFun (fun t ω ↦ (u t ω, ξ t ω, ζ t ω)) P)
    (hlaw : ∀ i, HasLaw (fun ω ↦ (u i ω, ξ i ω, ζ i ω))
      ((TauCeti.Probability.uniformMeasure 0 1).prod (D.prod D)) P)
    (θ₀ w : WithLp 2 (E₁ × E₂)) (k : ℕ) :
    let θ := fun t ω ↦ sfoRampageSeq Fhat η (fun i ↦ u i ω) (fun i ↦ ξ i ω) (fun i ↦ ζ i ω) θ₀ t
    let y := fun t ω ↦ sfoRampageMid Fhat η (u t ω) (ξ t ω) (θ t ω)
    let yBar := fun ω ↦ Optimization.ergodicAvg (fun t ↦ y t ω) (k + 1)
    Integrable (fun ω ↦ f (yBar ω).fst w.snd - f w.fst (yBar ω).snd) P ∧
      ∫ ω, (f (yBar ω).fst w.snd - f w.fst (yBar ω).snd) ∂P ≤
        ‖θ₀ - w‖ ^ 2 / (2 * η * ((k : ℝ) + 1)) +
          η * (2 + η ^ 2 * L ^ 2 * (22 / 5)) / 2 * σ ^ 2 := by
  intro θ y yBar
  let F := Optimization.saddleGradOp gx gy
  let U := TauCeti.Probability.uniformMeasure 0 1
  let E := WithLp 2 (E₁ × E₂)
  let step : (ℝ × Ξ × Ξ) → E → E := fun a q ↦ sfoRampageStep Fhat η a.1 a.2.1 a.2.2 q
  let Y_d : E × ℝ × Ξ → E := fun q ↦ q.1 - (2 * η * q.2.1) • Fhat q.1 q.2.2
  have hYd_m : Measurable Y_d :=
    measurable_fst.sub ((measurable_snd.fst.const_mul (2 * η)).smul
      (hSFO.2.1.measurable.comp (measurable_fst.prodMk measurable_snd.snd)))
  have hstep_m : Measurable (Function.uncurry step) := by
    have hY_p : Measurable (fun p : (ℝ × Ξ × Ξ) × E ↦
        p.2 - (2 * η * p.1.1) • Fhat p.2 p.1.2.1) :=
      measurable_snd.sub ((measurable_fst.fst.const_mul (2 * η)).smul
        (hSFO.2.1.measurable.comp (measurable_snd.prodMk measurable_fst.snd.fst)))
    exact measurable_snd.sub
      ((hSFO.2.1.measurable.comp (hY_p.prodMk measurable_fst.snd.snd)).const_smul η)
  obtain ⟨r, θr, hr_meas, hr_ae, _, hθr_meas, hθ_ae, hθr0, hθr_succ, hmap⟩ :=
    sfo_indep_step hindep hlaw θ₀ hstep_m θ (fun _ ↦ rfl) (fun _ _ ↦ rfl)
  let yr : ℕ → Ω → E := fun t ω ↦ Y_d (θr t ω, (r t ω).1, (r t ω).2.1)
  have hyr_m : ∀ t, Measurable (yr t) := fun t ↦
    hYd_m.comp ((hθr_meas t).prodMk ((hr_meas t).fst.prodMk (hr_meas t).snd.fst))
  have hy_ae : ∀ t, y t =ᵐ[P] yr t := fun t ↦ by
    filter_upwards [hθ_ae t, hr_ae t] with ω h1 h2
    have hu : u t ω = (r t ω).1 := congrArg Prod.fst h2
    have hξ : ξ t ω = (r t ω).2.1 := congrArg (fun p ↦ p.2.1) h2
    simp only [y, yr, Y_d, sfoRampageMid_apply, h1, hu, hξ]
  have mid_l2_of_θ : ∀ t, Integrable (fun ω ↦ ‖θr t ω‖ ^ 2) P →
      Integrable (fun ω ↦ ‖yr t ω‖ ^ 2) P := fun t hθt ↦ by
    have hμ : IsProbabilityMeasure (P.map (θr t)) :=
      (Measure.isProbabilityMeasure_map_iff (hθr_meas t).aemeasurable).mpr inferInstance
    have hμ_int : Integrable (fun q : E ↦ ‖q‖ ^ 2) (P.map (θr t)) :=
      (integrable_comp_iff_map (hθr_meas t) (measurable_norm.pow_const 2)).mpr hθt
    have hy_p := (sfo_lift_fst (ν := D) (sfo_mid_l2_id hF hSFO hμ_int η)).1
    exact sfo_integrable_of_map_prod (hθr_meas t) (hr_meas t) (hmap t)
      (g := fun p : E × ℝ × Ξ × Ξ ↦ ‖Y_d (p.1, p.2.1, p.2.2.1)‖ ^ 2)
      ((hYd_m.comp (measurable_fst.prodMk (measurable_snd.fst.prodMk
        measurable_snd.snd.fst))).norm.pow_const 2) hy_p
  have hl2 : ∀ t, Integrable (fun ω ↦ ‖θr t ω‖ ^ 2) P ∧ Integrable (fun ω ↦ ‖yr t ω‖ ^ 2) P := by
    intro t; induction t with
    | zero =>
      have h0 : Integrable (fun ω ↦ ‖θr 0 ω‖ ^ 2) P := by
        simpa only [hθr0] using integrable_const (‖θ₀‖ ^ 2)
      exact ⟨h0, mid_l2_of_θ 0 h0⟩
    | succ t ih =>
      have hμ : IsProbabilityMeasure (P.map (θr t)) :=
             (Measure.isProbabilityMeasure_map_iff (hθr_meas t).aemeasurable).mpr inferInstance
      have hμ_int : Integrable (fun q : E ↦ ‖q‖ ^ 2) (P.map (θr t)) :=
        (integrable_comp_iff_map (hθr_meas t) (measurable_norm.pow_const 2)).mpr ih.1
      have hθ1_q := (sfo_prod_step_le hF hSFO measurable_fst hYd_m
        (integrable_fst_prod (ν := U.prod D) hμ_int) (sfo_mid_l2_id hF hSFO hμ_int η) η w).1
      have hθ1_p := ((eSfoProd_mp (P.map (θr t)) U D D).symm.integrable_comp_emb
        (eSfoProd E Ξ Ξ).symm.measurableEmbedding).mpr hθ1_q
      have hθ1_m : Measurable (fun p : E × ℝ × Ξ × Ξ ↦
          ‖(eSfoProd E Ξ Ξ).symm p |>.1.1 -
            η • Fhat (Y_d ((eSfoProd E Ξ Ξ).symm p).1) ((eSfoProd E Ξ Ξ).symm p).2‖ ^ 2) :=
        ((measurable_fst.comp (eSfoProd E Ξ Ξ).symm.measurable).fst.sub
          ((hSFO.2.1.measurable.comp ((hYd_m.comp
            (measurable_fst.comp (eSfoProd E Ξ Ξ).symm.measurable)).prodMk
            (measurable_snd.comp (eSfoProd E Ξ Ξ).symm.measurable))).const_smul
            η)).norm.pow_const 2
      have hθ1_int : Integrable (fun ω ↦ ‖θr (t + 1) ω‖ ^ 2) P :=
        (sfo_integrable_of_map_prod (hθr_meas t) (hr_meas t) (hmap t) hθ1_m hθ1_p).congr
          (ae_of_all P fun ω ↦ by
            simp only [eSfoProd_symm_apply, hθr_succ t ω, step, sfoRampageStep_apply, Y_d,
              sfoRampageMid_apply])
      exact ⟨hθ1_int, mid_l2_of_θ (t + 1) hθ1_int⟩
  have hy2 : ∀ t, Integrable (fun ω ↦ ‖y t ω‖ ^ 2) P := fun t ↦
    (hl2 t).2.congr ((hy_ae t).symm.mono fun _ h ↦ by dsimp only; rw [h])
  have hgap_int := integrable_saddle_gap_ergodicAvg hconv hconc hdx hdy hF hyr_m hy_ae hy2 w k
  have hstep_rate : ∀ t : ℕ, Integrable (fun ω ↦ ⟪y t ω - w, F (y t ω)⟫_ℝ) P ∧
      2 * η * ∫ ω, ⟪y t ω - w, F (y t ω)⟫_ℝ ∂P ≤
        ∫ ω, ‖θ t ω - w‖ ^ 2 ∂P - ∫ ω, ‖θ (t + 1) ω - w‖ ^ 2 ∂P +
          η ^ 2 * (2 + η ^ 2 * L ^ 2 * (22 / 5)) * σ ^ 2 := fun t ↦ by
    let μ := P.map (θr t)
    have hμ : IsProbabilityMeasure μ :=
      (Measure.isProbabilityMeasure_map_iff (hθr_meas t).aemeasurable).mpr inferInstance
    have hμ_int : Integrable (fun q : E ↦ ‖q‖ ^ 2) μ :=
      (integrable_comp_iff_map (hθr_meas t) (measurable_norm.pow_const 2)).mpr (hl2 t).1
    have hYd2 := sfo_mid_l2_id hF hSFO hμ_int η
    let μ' := μ.prod (U.prod D)
    have hs_step := sfo_prod_step_le hF hSFO measurable_fst hYd_m
      (integrable_fst_prod (ν := U.prod D) hμ_int) hYd2 η w
    have hstats : Integrable (fun a ↦ ‖F a‖ ^ 2) μ ∧
        Integrable (fun p : E × Ξ ↦ ‖Fhat p.1 p.2 - F p.1‖ ^ 2) (μ.prod D) ∧
        ∫ p : E × Ξ, ‖Fhat p.1 p.2 - F p.1‖ ^ 2 ∂(μ.prod D) ≤ σ ^ 2 ∧
        Integrable (fun p : E × Ξ ↦ ‖Fhat p.1 p.2‖ ^ 2) (μ.prod D) ∧
        ∫ p : E × Ξ, ‖Fhat p.1 p.2‖ ^ 2 ∂(μ.prod D) =
          (∫ a, ‖F a‖ ^ 2 ∂μ) + ∫ p : E × Ξ, ‖Fhat p.1 p.2 - F p.1‖ ^ 2 ∂(μ.prod D) :=
      sfo_prod_stats hF hSFO measurable_id hμ_int
    let σt2 : ℝ := ∫ p : E × Ξ, ‖Fhat p.1 p.2 - F p.1‖ ^ 2 ∂(μ.prod D)
    have hθ_w_eq := sfo_integral_theta_sub_eq (D := D) (hθr_meas t) (hθ_ae t) (hl2 t).1 w
    have hθ1_w_eq : ∫ ω, ‖θ (t + 1) ω - w‖ ^ 2 ∂P =
        ∫ p : (E × ℝ × Ξ) × Ξ, ‖p.1.1 - η • Fhat (Y_d p.1) p.2 - w‖ ^ 2 ∂(μ'.prod D) := by
      have h1 : ∫ ω, ‖θ (t + 1) ω - w‖ ^ 2 ∂P = ∫ ω, ‖θr (t + 1) ω - w‖ ^ 2 ∂P :=
        integral_congr_ae ((hθ_ae (t + 1)).mono fun _ h ↦ by dsimp only; rw [h])
      have h1' : ∫ ω, ‖θr (t + 1) ω - w‖ ^ 2 ∂P =
          ∫ ω, ‖((eSfoProd E Ξ Ξ).symm (θr t ω, r t ω)).1.1 -
            η • Fhat (Y_d ((eSfoProd E Ξ Ξ).symm (θr t ω, r t ω)).1)
              ((eSfoProd E Ξ Ξ).symm (θr t ω, r t ω)).2 - w‖ ^ 2 ∂P :=
        integral_congr_ae (ae_of_all P fun ω ↦ by
          simp only [eSfoProd_symm_apply, hθr_succ t ω, step, sfoRampageStep_apply, Y_d,
            sfoRampageMid_apply])
      have h2 := sfo_integral_of_map_prod (hθr_meas t) (hr_meas t) (hmap t)
        (g := fun p : E × ℝ × Ξ × Ξ ↦
          ‖(eSfoProd E Ξ Ξ).symm p |>.1.1 - η • Fhat (Y_d ((eSfoProd E Ξ Ξ).symm p).1)
            ((eSfoProd E Ξ Ξ).symm p).2 - w‖ ^ 2)
        ((((measurable_fst.comp (eSfoProd E Ξ Ξ).symm.measurable).fst.sub
          ((hSFO.2.1.measurable.comp ((hYd_m.comp
            (measurable_fst.comp (eSfoProd E Ξ Ξ).symm.measurable)).prodMk
            (measurable_snd.comp (eSfoProd E Ξ Ξ).symm.measurable))).const_smul
            η)).sub measurable_const).norm.pow_const 2)
      have h3 := (eSfoProd_mp (E := E) μ U D D).integral_comp'
        (fun p : E × ℝ × Ξ × Ξ ↦
          ‖(eSfoProd E Ξ Ξ).symm p |>.1.1 - η • Fhat (Y_d ((eSfoProd E Ξ Ξ).symm p).1)
            ((eSfoProd E Ξ Ξ).symm p).2 - w‖ ^ 2)
      refine h1.trans (h1'.trans (h2.trans (h3.symm.trans ?_)))
      exact integral_congr_ae
        (ae_of_all _ fun p ↦ by dsimp only; rw [MeasurableEquiv.symm_apply_apply])
    have hyF_m : Measurable (fun q : E × ℝ × Ξ ↦ ⟪Y_d q - w, F (Y_d q)⟫_ℝ) :=
      continuous_inner.measurable.comp
        ((hYd_m.sub measurable_const).prodMk (hF.continuous.measurable.comp hYd_m))
    have hyF_int_q : Integrable (fun q : E × ℝ × Ξ ↦ ⟪Y_d q - w, F (Y_d q)⟫_ℝ) μ' :=
      integrable_inner_l2 (hYd_m.sub measurable_const) (hF.continuous.measurable.comp hYd_m)
        (integrable_sub_const_l2 hYd_m hYd2 w) (integrable_lipschitz_l2 hF hYd_m hYd2)
    have hyF_lift := sfo_lift_fst (ν := D) hyF_int_q
    have hyrF_int : Integrable (fun ω ↦ ⟪yr t ω - w, F (yr t ω)⟫_ℝ) P :=
      sfo_integrable_of_map_prod (hθr_meas t) (hr_meas t) (hmap t)
        (g := fun p : E × ℝ × Ξ × Ξ ↦ ⟪Y_d (p.1, p.2.1, p.2.2.1) - w,
          F (Y_d (p.1, p.2.1, p.2.2.1))⟫_ℝ)
        (hyF_m.comp (measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.fst)))
        hyF_lift.1
    have hyF_int : Integrable (fun ω ↦ ⟪y t ω - w, F (y t ω)⟫_ℝ) P :=
      hyrF_int.congr ((hy_ae t).symm.mono fun _ h ↦ by dsimp only; rw [h])
    have hyF_eq : ∫ ω, ⟪y t ω - w, F (y t ω)⟫_ℝ ∂P =
        ∫ q : E × ℝ × Ξ, ⟪Y_d q - w, F (Y_d q)⟫_ℝ ∂μ' := by
      have h1 : ∫ ω, ⟪y t ω - w, F (y t ω)⟫_ℝ ∂P = ∫ ω, ⟪yr t ω - w, F (yr t ω)⟫_ℝ ∂P :=
        integral_congr_ae ((hy_ae t).mono fun _ h ↦ by dsimp only; rw [h])
      have h2 := sfo_integral_of_map_prod (hθr_meas t) (hr_meas t) (hmap t)
        (g := fun p : E × ℝ × Ξ × Ξ ↦ ⟪Y_d (p.1, p.2.1, p.2.2.1) - w,
          F (Y_d (p.1, p.2.1, p.2.2.1))⟫_ℝ)
        (hyF_m.comp (measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.fst)))
      exact h1.trans (h2.trans hyF_lift.2)
    let lhs_q : E × ℝ × Ξ → ℝ := fun q ↦
      η ^ 2 * ‖F (Y_d q)‖ ^ 2 - 2 * η * ⟪F (Y_d q), q.1 - w⟫_ℝ + 2 * η * ⟪Y_d q - w, F (Y_d q)⟫_ℝ
    have hlhs_q_int : Integrable lhs_q μ' := by
      have hsub := hs_step.2.2.1.sub (integrable_fst_prod (ν := U.prod D)
        (integrable_sub_const_l2 measurable_id hμ_int w))
      have heq_f : (fun q : E × ℝ × Ξ ↦
          (‖q.1 - w‖ ^ 2 - 2 * η * ⟪F (Y_d q), q.1 - w⟫_ℝ + η ^ 2 * ‖F (Y_d q)‖ ^ 2) -
            ‖q.1 - w‖ ^ 2 + 2 * η * ⟪Y_d q - w, F (Y_d q)⟫_ℝ) = lhs_q := by
        ext q; dsimp only [lhs_q]; ring
      rw [← heq_f]; exact hsub.add (hyF_int_q.const_mul (2 * η))
    let c₁ : ℝ → ℝ := fun s ↦ η ^ 2 * (3 / 2 - 2 * s)
    let c₂ : ℝ → ℝ := fun s ↦ η ^ 2 * (-2 * s + 4 * η ^ 2 * L ^ 2 * s ^ 2 * (3 - 6 * s + 8 * s ^ 2))
    let c₃ : ℝ → ℝ := fun s ↦ 4 * η ^ 2 * s
    have hc1_eq : c₁ = fun s ↦
        (3 / 2 * η ^ 2) + (-2 * η ^ 2) * s + 0 * s ^ 2 + 0 * s ^ 3 + 0 * s ^ 4 := by
      ext s; dsimp only [c₁]; ring
    have hc2_eq : c₂ = fun s ↦ 0 + (-2 * η ^ 2) * s + (12 * η ^ 4 * L ^ 2) * s ^ 2 +
        (-24 * η ^ 4 * L ^ 2) * s ^ 3 + (32 * η ^ 4 * L ^ 2) * s ^ 4 := by
      ext s; dsimp only [c₂]; ring
    have hc3_eq : c₃ = fun s ↦ 0 + (4 * η ^ 2) * s + 0 * s ^ 2 + 0 * s ^ 3 + 0 * s ^ 4 := by
      ext s; dsimp only [c₃]; ring
    have hc₁_c : Continuous c₁ :=
      continuous_const.mul (continuous_const.sub (continuous_const.mul continuous_id))
    have hc₂_c : Continuous c₂ := by
      rw [hc2_eq]
      exact (((continuous_const.add (continuous_const.mul continuous_id)).add
        (continuous_const.mul (continuous_pow 2))).add
        (continuous_const.mul (continuous_pow 3))).add (continuous_const.mul (continuous_pow 4))
    have hc₃_c : Continuous c₃ := continuous_const.mul continuous_id
    have hF_prod : Integrable (fun p : E × Ξ ↦ ‖F p.1‖ ^ 2) (μ.prod D) :=
      integrable_fst_prod hstats.1
    have hstats_id : ∫ p : E × Ξ, ‖Fhat p.1 p.2‖ ^ 2 ∂(μ.prod D) =
        (∫ p : E × Ξ, ‖F p.1‖ ^ 2 ∂(μ.prod D)) + σt2 := by
      rw [integral_prod _ (integrable_fst_prod hstats.1)]
      simp only [integral_const, probReal_univ, one_smul]
      exact hstats.2.2.2.2
    have hT1 := sfo_prod_uniform_term hc₁_c hF_prod
    have hT2 := sfo_prod_uniform_term hc₂_c hstats.2.2.2.1
    have hT3 := sfo_prod_uniform_term hc₃_c hstats.2.1
    have hc1_int : ∫ s, c₁ s ∂U = (1 / 2 : ℝ) * η ^ 2 := by
      rw [hc1_eq, integral_uniform_poly4]; ring
    have hc2_int : ∫ s, c₂ s ∂U = η ^ 2 * (-1 + η ^ 2 * L ^ 2 * (22 / 5)) := by
      rw [hc2_eq, integral_uniform_poly4]; ring
    have hc3_int : ∫ s, c₃ s ∂U = 2 * η ^ 2 := by
      rw [hc3_eq, integral_uniform_poly4]; ring
    have hpt_q : ∀ᵐ q : E × ℝ × Ξ ∂μ',
        lhs_q q ≤ c₁ q.2.1 * ‖F q.1‖ ^ 2 + c₂ q.2.1 * ‖Fhat q.1 q.2.2‖ ^ 2 +
          c₃ q.2.1 * ‖Fhat q.1 q.2.2 - F q.1‖ ^ 2 :=
      (ae_prod_uniform_mem_Icc μ D).mono fun q hq ↦ by
        have hpw := sfo_rampage_pointwise hF hq (η := η) q.1 w (Fhat q.1 q.2.2)
        dsimp only [F, lhs_q, Y_d, c₁, c₂, c₃]
        rw [norm_sub_rev (Fhat q.1 q.2.2) (Optimization.saddleGradOp gx gy q.1)]
        exact hpw
    have hmono_q := integral_mono_ae hlhs_q_int ((hT1.1.add hT2.1).add hT3.1) hpt_q
    have hadd1 := integral_add (hT1.1.add hT2.1) hT3.1
    have hadd2 := integral_add hT1.1 hT2.1
    dsimp only [μ', U] at hT1 hT2 hT3 hc1_int hc2_int hc3_int hmono_q hadd1 hadd2
    simp only [Pi.add_apply] at hmono_q hadd1 hadd2
    rw [hadd1, hadd2,
      hT1.2, hT2.2, hT3.2, hc1_int, hc2_int, hc3_int, hstats_id] at hmono_q
    have hF_coef : (1 / 2 : ℝ) - η ^ 2 * L ^ 2 * (22 / 5) ≥ 0 := by
      have h1 : η * (L * Real.sqrt (2 * (22 / 5))) ≤ 1 :=
        (le_div_iff₀ (mul_pos hF.pos (Real.sqrt_pos.mpr (by norm_num)))).mp hη_le
      have hsq := pow_le_pow_left₀
        (mul_nonneg hη_pos.le (mul_nonneg hF.pos.le (Real.sqrt_nonneg _))) h1 2
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), one_pow] at hsq; linarith only [hsq]
    have hF_np : -(η ^ 2 * (1 / 2 - η ^ 2 * L ^ 2 * (22 / 5))) *
        ∫ p : E × Ξ, ‖F p.1‖ ^ 2 ∂(μ.prod D) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg (sq_nonneg η) hF_coef))
        (integral_nonneg fun _ ↦ sq_nonneg _)
    have hlhs_eval : ∫ q : E × ℝ × Ξ, lhs_q q ∂μ' =
        (∫ q : E × ℝ × Ξ, (‖q.1 - w‖ ^ 2 - 2 * η * ⟪F (Y_d q), q.1 - w⟫_ℝ +
          η ^ 2 * ‖F (Y_d q)‖ ^ 2) ∂μ') -
          ∫ q : E × ℝ × Ξ, ‖q.1 - w‖ ^ 2 ∂μ' +
          2 * η * ∫ q : E × ℝ × Ξ, ⟪Y_d q - w, F (Y_d q)⟫_ℝ ∂μ' := by
      have hq1w : Integrable (fun q : E × ℝ × Ξ ↦ ‖q.1 - w‖ ^ 2) μ' :=
        integrable_fst_prod (ν := U.prod D) (integrable_sub_const_l2 measurable_id hμ_int w)
      have hF_int : Integrable (fun q : E × ℝ × Ξ ↦
          ‖q.1 - w‖ ^ 2 - 2 * η * ⟪F (Y_d q), q.1 - w⟫_ℝ + η ^ 2 * ‖F (Y_d q)‖ ^ 2) μ' :=
        hs_step.2.2.1
      have hsub_int : Integrable (fun q : E × ℝ × Ξ ↦
          (‖q.1 - w‖ ^ 2 - 2 * η * ⟪F (Y_d q), q.1 - w⟫_ℝ + η ^ 2 * ‖F (Y_d q)‖ ^ 2) -
            ‖q.1 - w‖ ^ 2) μ' :=
        hF_int.sub hq1w
      have hmul_int : Integrable (fun q : E × ℝ × Ξ ↦ (2 * η) * ⟪Y_d q - w, F (Y_d q)⟫_ℝ) μ' :=
        hyF_int_q.const_mul (2 * η)
      have heq_fn : lhs_q = fun q ↦
          ((‖q.1 - w‖ ^ 2 - 2 * η * ⟪F (Y_d q), q.1 - w⟫_ℝ + η ^ 2 * ‖F (Y_d q)‖ ^ 2) -
            ‖q.1 - w‖ ^ 2) + 2 * η * ⟪Y_d q - w, F (Y_d q)⟫_ℝ := by
        ext q; dsimp only [lhs_q]; ring
      rw [heq_fn, integral_add hsub_int hmul_int, integral_sub hF_int hq1w, integral_const_mul]
    have hfinal_q : ∫ q : E × ℝ × Ξ, lhs_q q ∂μ' ≤
        η ^ 2 * (1 + η ^ 2 * L ^ 2 * (22 / 5)) * σ ^ 2 := by
      have hring : (1 / 2 : ℝ) * η ^ 2 * ∫ p : E × Ξ, ‖F p.1‖ ^ 2 ∂(μ.prod D) +
          η ^ 2 * (-1 + η ^ 2 * L ^ 2 * (22 / 5)) *
            ((∫ p : E × Ξ, ‖F p.1‖ ^ 2 ∂(μ.prod D)) + σt2) + 2 * η ^ 2 * σt2 =
          -(η ^ 2 * (1 / 2 - η ^ 2 * L ^ 2 * (22 / 5))) *
            (∫ p : E × Ξ, ‖F p.1‖ ^ 2 ∂(μ.prod D)) +
          η ^ 2 * (1 + η ^ 2 * L ^ 2 * (22 / 5)) * σt2 := by ring
      have hbd1 : η ^ 2 * (1 + η ^ 2 * L ^ 2 * (22 / 5)) * σt2 ≤
          η ^ 2 * (1 + η ^ 2 * L ^ 2 * (22 / 5)) * σ ^ 2 :=
        mul_le_mul_of_nonneg_left hstats.2.2.1 (by positivity)
      linarith only [hmono_q, hring, hF_np, hbd1]
    refine ⟨hyF_int, ?_⟩
    have hnoise : η ^ 2 * (1 + η ^ 2 * L ^ 2 * (22 / 5)) * σ ^ 2 + η ^ 2 * σ ^ 2 =
        η ^ 2 * (2 + η ^ 2 * L ^ 2 * (22 / 5)) * σ ^ 2 := by ring
    have hsub_eq : ∫ ω, ‖θ (t + 1) ω - w‖ ^ 2 ∂P ≤
        ∫ q : E × ℝ × Ξ, (‖q.1 - w‖ ^ 2 - 2 * η * ⟪F (Y_d q), q.1 - w⟫_ℝ +
          η ^ 2 * ‖F (Y_d q)‖ ^ 2) ∂μ' + η ^ 2 * σ ^ 2 := by
      rw [hθ1_w_eq]
      exact hs_step.2.2.2
    have hcomb : 2 * η * ∫ ω, ⟪y t ω - w, F (y t ω)⟫_ℝ ∂P =
        ∫ q : E × ℝ × Ξ, lhs_q q ∂μ' + ∫ ω, ‖θ t ω - w‖ ^ 2 ∂P -
          ∫ q : E × ℝ × Ξ, (‖q.1 - w‖ ^ 2 - 2 * η * ⟪F (Y_d q), q.1 - w⟫_ℝ +
            η ^ 2 * ‖F (Y_d q)‖ ^ 2) ∂μ' := by
      rw [hyF_eq, hθ_w_eq, hlhs_eval]; ring
    linarith only [hcomb, hsub_eq, hfinal_q, hnoise]
  have hpoint : ∀ ω, f (yBar ω).fst w.snd - f w.fst (yBar ω).snd ≤
      ((k + 1 : ℕ) : ℝ)⁻¹ * ∑ t ∈ Finset.range (k + 1), ⟪y t ω - w, F (y t ω)⟫_ℝ := fun ω ↦
    Optimization.saddle_gap_ergodicAvg_le (X := Set.univ) (Y := Set.univ)
      (fun y _ ↦ hconv y) (fun x _ ↦ hconc x) (fun x _ y _ ↦ hdx x y) (fun x _ y _ ↦ hdy x y)
      (Nat.succ_pos k) (fun _ _ ↦ ⟨mem_univ _, mem_univ _⟩) ⟨mem_univ _, mem_univ _⟩
  have hint_sum := (integrable_finsetSum (Finset.range (k + 1)) fun t _ ↦
    (hstep_rate t).1).const_mul ((k + 1 : ℕ) : ℝ)⁻¹
  have hint_mono : ∫ ω, (f (yBar ω).fst w.snd - f w.fst (yBar ω).snd) ∂P ≤
      ((k + 1 : ℕ) : ℝ)⁻¹ * ∑ t ∈ Finset.range (k + 1), ∫ ω, ⟪y t ω - w, F (y t ω)⟫_ℝ ∂P := by
    refine (integral_mono hgap_int hint_sum hpoint).trans_eq ?_
    rw [integral_const_mul, integral_finsetSum (Finset.range (k + 1)) fun t _ ↦ (hstep_rate t).1]
  have htel := telescope_expectation_rate (θ := θ) (θ₀ := θ₀) (w := w)
    (g := fun t ↦ ∫ ω, ⟪y t ω - w, F (y t ω)⟫_ℝ ∂P)
    (err := η ^ 2 * (2 + η ^ 2 * L ^ 2 * (22 / 5)) * σ ^ 2)
    (fun _ ↦ rfl) hη_pos k (fun t ↦ (hstep_rate t).2)
  exact ⟨hgap_int, hint_mono.trans (htel.trans_eq (by
    rw [show η ^ 2 * (2 + η ^ 2 * L ^ 2 * (22 / 5)) * σ ^ 2 / (2 * η) =
      η * (2 + η ^ 2 * L ^ 2 * (22 / 5)) / 2 * σ ^ 2 by field_simp [hη_pos.ne']]))⟩

/-- `O(1 / k) + O(η σ²)` expected ergodic saddle-gap convergence for stochastic first-order
oracle RAMPAGE+ on smooth convex-concave games with `C_{R+} = 22 / 3` and step size
`0 < η ≤ √3 / (2 L √(C_{R+}))`, improving the dominant noise floor from `η σ²` to
`(3 / 4) η σ²`. -/
theorem sfo_ergodic_rampage_plus {E₁ E₂ Ω Ξ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [MeasurableSpace E₁] [BorelSpace E₁] [SecondCountableTopology E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    [MeasurableSpace E₂] [BorelSpace E₂] [SecondCountableTopology E₂]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ξ] {D : Measure Ξ} [IsProbabilityMeasure D]
    {f : E₁ → E₂ → ℝ} {gx : E₁ → E₂ → E₁} {gy : E₁ → E₂ → E₂}
    (hconv : ∀ y, ConvexOn ℝ Set.univ (fun x ↦ f x y))
    (hconc : ∀ x, ConcaveOn ℝ Set.univ (fun y ↦ f x y))
    (hdx : ∀ x y, HasFDerivAt (fun x' ↦ f x' y) (innerSL ℝ (gx x y)) x)
    (hdy : ∀ x y, HasFDerivAt (fun y' ↦ f x y') (innerSL ℝ (gy x y)) y)
    {L σ η : ℝ} (hF : IsLipschitzOp L (Optimization.saddleGradOp gx gy))
    {Fhat : WithLp 2 (E₁ × E₂) → Ξ → WithLp 2 (E₁ × E₂)}
    (hSFO : IsStochasticFirstOrderOracle Fhat (Optimization.saddleGradOp gx gy) D σ)
    (hη_pos : 0 < η) (hη_le : η ≤ Real.sqrt 3 / (2 * L * Real.sqrt (22 / 3)))
    {u : ℕ → Ω → ℝ} {ξ ζ ζTilde : ℕ → Ω → Ξ}
    (hindep : iIndepFun (fun t ω ↦ (u t ω, ξ t ω, ζ t ω, ζTilde t ω)) P)
    (hlaw : ∀ i, HasLaw (fun ω ↦ (u i ω, ξ i ω, ζ i ω, ζTilde i ω))
      ((TauCeti.Probability.uniformMeasure 0 1).prod (D.prod (D.prod D))) P)
    (θ₀ w : WithLp 2 (E₁ × E₂)) (k : ℕ) :
    let θ := fun t ω ↦ sfoRampagePlusSeq Fhat η (fun i ↦ u i ω)
      (fun i ↦ ξ i ω) (fun i ↦ ζ i ω) (fun i ↦ ζTilde i ω) θ₀ t
    let y := fun t ω ↦ sfoRampageMid Fhat η (u t ω) (ξ t ω) (θ t ω)
    let yTilde := fun t ω ↦ sfoRampagePlusAntiMid Fhat η (u t ω) (ξ t ω) (θ t ω)
    let θHat := fun ω ↦ Optimization.ergodicAvg
      (fun t ↦ (1 / 2 : ℝ) • (y t ω + yTilde t ω)) (k + 1)
    Integrable (fun ω ↦ f (θHat ω).fst w.snd - f w.fst (θHat ω).snd) P ∧
      ∫ ω, (f (θHat ω).fst w.snd - f w.fst (θHat ω).snd) ∂P ≤
        ‖θ₀ - w‖ ^ 2 / (2 * η * ((k : ℝ) + 1)) +
          η * (3 / 2 + η ^ 2 * L ^ 2 * (22 / 3)) / 2 * σ ^ 2 := by
  intro θ y yTilde θHat
  let F := Optimization.saddleGradOp gx gy
  let U := TauCeti.Probability.uniformMeasure 0 1
  let E := WithLp 2 (E₁ × E₂)
  let step : (ℝ × Ξ × Ξ × Ξ) → E → E :=
    fun a q ↦ sfoRampagePlusStep Fhat η a.1 a.2.1 a.2.2.1 a.2.2.2 q
  let Y_d : E × ℝ × Ξ → E := fun q ↦ q.1 - (2 * η * q.2.1) • Fhat q.1 q.2.2
  let YT_d : E × ℝ × Ξ → E := fun q ↦ q.1 - (2 * η * (1 - q.2.1)) • Fhat q.1 q.2.2
  have hYd_m : Measurable Y_d :=
    measurable_fst.sub ((measurable_snd.fst.const_mul (2 * η)).smul
      (hSFO.2.1.measurable.comp (measurable_fst.prodMk measurable_snd.snd)))
  have hYTd_m : Measurable YT_d :=
    measurable_fst.sub (((measurable_const.sub measurable_snd.fst).const_mul (2 * η)).smul
      (hSFO.2.1.measurable.comp (measurable_fst.prodMk measurable_snd.snd)))
  have hstep_m : Measurable (Function.uncurry step) := by
    have hY_p : Measurable (fun p : (ℝ × Ξ × Ξ × Ξ) × E ↦
        p.2 - (2 * η * p.1.1) • Fhat p.2 p.1.2.1) :=
      measurable_snd.sub ((measurable_fst.fst.const_mul (2 * η)).smul
        (hSFO.2.1.measurable.comp (measurable_snd.prodMk measurable_fst.snd.fst)))
    have hYT_p : Measurable (fun p : (ℝ × Ξ × Ξ × Ξ) × E ↦
        p.2 - (2 * η * (1 - p.1.1)) • Fhat p.2 p.1.2.1) :=
      measurable_snd.sub (((measurable_const.sub measurable_fst.fst).const_mul (2 * η)).smul
        (hSFO.2.1.measurable.comp (measurable_snd.prodMk measurable_fst.snd.fst)))
    exact measurable_snd.sub
      ((((hSFO.2.1.measurable.comp (hY_p.prodMk measurable_fst.snd.snd.fst)).add
        (hSFO.2.1.measurable.comp (hYT_p.prodMk measurable_fst.snd.snd.snd)))).const_smul (η / 2))
  obtain ⟨r, θr, hr_meas, hr_ae, _, hθr_meas, hθ_ae, hθr0, hθr_succ, hmap⟩ :=
    sfo_indep_step hindep hlaw θ₀ hstep_m θ (fun _ ↦ rfl) (fun _ _ ↦ rfl)
  let yr : ℕ → Ω → E := fun t ω ↦ Y_d (θr t ω, (r t ω).1, (r t ω).2.1)
  let yTr : ℕ → Ω → E := fun t ω ↦ YT_d (θr t ω, (r t ω).1, (r t ω).2.1)
  let zr : ℕ → Ω → E := fun t ω ↦ (1 / 2 : ℝ) • (yr t ω + yTr t ω)
  let z : ℕ → Ω → E := fun t ω ↦ (1 / 2 : ℝ) • (y t ω + yTilde t ω)
  have hyr_m : ∀ t, Measurable (yr t) := fun t ↦
    hYd_m.comp ((hθr_meas t).prodMk ((hr_meas t).fst.prodMk (hr_meas t).snd.fst))
  have hyTr_m : ∀ t, Measurable (yTr t) := fun t ↦
    hYTd_m.comp ((hθr_meas t).prodMk ((hr_meas t).fst.prodMk (hr_meas t).snd.fst))
  have hzr_m : ∀ t, Measurable (zr t) := fun t ↦ ((hyr_m t).add (hyTr_m t)).const_smul (1 / 2 : ℝ)
  have hy_ae : ∀ t, y t =ᵐ[P] yr t := fun t ↦ by
    filter_upwards [hθ_ae t, hr_ae t] with ω h1 h2
    have hu : u t ω = (r t ω).1 := congrArg Prod.fst h2
    have hξ : ξ t ω = (r t ω).2.1 := congrArg (fun p ↦ p.2.1) h2
    simp only [y, yr, Y_d, sfoRampageMid_apply, h1, hu, hξ]
  have hyT_ae : ∀ t, yTilde t =ᵐ[P] yTr t := fun t ↦ by
    filter_upwards [hθ_ae t, hr_ae t] with ω h1 h2
    have hu : u t ω = (r t ω).1 := congrArg Prod.fst h2
    have hξ : ξ t ω = (r t ω).2.1 := congrArg (fun p ↦ p.2.1) h2
    simp only [yTilde, yTr, YT_d, sfoRampagePlusAntiMid_apply, sfoRampageMid_apply, h1, hu, hξ]
  have hz_ae : ∀ t, z t =ᵐ[P] zr t := fun t ↦ by
    filter_upwards [hy_ae t, hyT_ae t] with ω h1 h2; dsimp only [z, zr]; rw [h1, h2]
  have mid_l2_of_θ : ∀ t, Integrable (fun ω ↦ ‖θr t ω‖ ^ 2) P →
      Integrable (fun ω ↦ ‖yr t ω‖ ^ 2) P ∧ Integrable (fun ω ↦ ‖yTr t ω‖ ^ 2) P := fun t hθt ↦ by
    have hμ : IsProbabilityMeasure (P.map (θr t)) :=
      (Measure.isProbabilityMeasure_map_iff (hθr_meas t).aemeasurable).mpr inferInstance
    have hμ_int : Integrable (fun q : E ↦ ‖q‖ ^ 2) (P.map (θr t)) :=
      (integrable_comp_iff_map (hθr_meas t) (measurable_norm.pow_const 2)).mpr hθt
    have hy_p := (sfo_lift_fst (ν := D.prod D) (sfo_mid_l2_id hF hSFO hμ_int η)).1
    have hyT_p := (sfo_lift_fst (ν := D.prod D) (sfo_mid_l2_one_sub hF hSFO hμ_int η)).1
    refine ⟨sfo_integrable_of_map_prod (hθr_meas t) (hr_meas t) (hmap t)
        (g := fun p : E × ℝ × Ξ × Ξ × Ξ ↦ ‖Y_d (p.1, p.2.1, p.2.2.1)‖ ^ 2)
        ((hYd_m.comp (measurable_fst.prodMk (measurable_snd.fst.prodMk
          measurable_snd.snd.fst))).norm.pow_const 2) hy_p,
      sfo_integrable_of_map_prod (hθr_meas t) (hr_meas t) (hmap t)
        (g := fun p : E × ℝ × Ξ × Ξ × Ξ ↦ ‖YT_d (p.1, p.2.1, p.2.2.1)‖ ^ 2)
        ((hYTd_m.comp (measurable_fst.prodMk (measurable_snd.fst.prodMk
          measurable_snd.snd.fst))).norm.pow_const 2) hyT_p⟩
  have hl2 : ∀ t, Integrable (fun ω ↦ ‖θr t ω‖ ^ 2) P ∧
      Integrable (fun ω ↦ ‖yr t ω‖ ^ 2) P ∧ Integrable (fun ω ↦ ‖yTr t ω‖ ^ 2) P := by
    intro t; induction t with
    | zero =>
      have h0 : Integrable (fun ω ↦ ‖θr 0 ω‖ ^ 2) P := by
        simpa only [hθr0] using integrable_const (‖θ₀‖ ^ 2)
      exact ⟨h0, mid_l2_of_θ 0 h0⟩
    | succ t ih =>
      have hμ : IsProbabilityMeasure (P.map (θr t)) :=
             (Measure.isProbabilityMeasure_map_iff (hθr_meas t).aemeasurable).mpr inferInstance
      have hμ_int : Integrable (fun q : E ↦ ‖q‖ ^ 2) (P.map (θr t)) :=
        (integrable_comp_iff_map (hθr_meas t) (measurable_norm.pow_const 2)).mpr ih.1
      have hθ1_q := (sfo_prod2_step_le hF hSFO measurable_fst hYd_m hYTd_m
        (integrable_fst_prod (ν := U.prod D) hμ_int)
        (sfo_mid_l2_id hF hSFO hμ_int η) (sfo_mid_l2_one_sub hF hSFO hμ_int η) η w).1
      have hθ1_p := ((eSfoProd_mp (P.map (θr t)) U D (D.prod D)).symm.integrable_comp_emb
        (eSfoProd E Ξ (Ξ × Ξ)).symm.measurableEmbedding).mpr hθ1_q
      have hθ1_m : Measurable (fun p : E × ℝ × Ξ × Ξ × Ξ ↦
          ‖(eSfoProd E Ξ (Ξ × Ξ)).symm p |>.1.1 - (η / 2) •
            (Fhat (Y_d ((eSfoProd E Ξ (Ξ × Ξ)).symm p).1)
              ((eSfoProd E Ξ (Ξ × Ξ)).symm p).2.1 +
            Fhat (YT_d ((eSfoProd E Ξ (Ξ × Ξ)).symm p).1)
              ((eSfoProd E Ξ (Ξ × Ξ)).symm p).2.2)‖ ^ 2) :=
        ((measurable_fst.comp (eSfoProd E Ξ (Ξ × Ξ)).symm.measurable).fst.sub
          (((hSFO.2.1.measurable.comp ((hYd_m.comp
            (measurable_fst.comp (eSfoProd E Ξ (Ξ × Ξ)).symm.measurable)).prodMk
            (measurable_snd.comp (eSfoProd E Ξ (Ξ × Ξ)).symm.measurable).fst)).add
            (hSFO.2.1.measurable.comp ((hYTd_m.comp
            (measurable_fst.comp (eSfoProd E Ξ (Ξ × Ξ)).symm.measurable)).prodMk
            (measurable_snd.comp (eSfoProd E Ξ (Ξ × Ξ)).symm.measurable).snd))).const_smul
            (η / 2))).norm.pow_const 2
      have hθ1_int : Integrable (fun ω ↦ ‖θr (t + 1) ω‖ ^ 2) P :=
        (sfo_integrable_of_map_prod (hθr_meas t) (hr_meas t) (hmap t) hθ1_m hθ1_p).congr
          (ae_of_all P fun ω ↦ by
            simp only [eSfoProd_symm_apply, hθr_succ t ω, step, sfoRampagePlusStep_apply,
              Y_d, YT_d, sfoRampagePlusAntiMid_apply, sfoRampageMid_apply])
      exact ⟨hθ1_int, mid_l2_of_θ (t + 1) hθ1_int⟩
  have hz2 : ∀ t, Integrable (fun ω ↦ ‖z t ω‖ ^ 2) P := fun t ↦
    ((integrable_add_l2 (hyr_m t) (hyTr_m t) (hl2 t).2.1 (hl2 t).2.2).const_mul
      ((1 / 2 : ℝ) ^ 2)).congr ((hz_ae t).symm.mono fun ω h ↦ by
        have hns : ‖zr t ω‖ ^ 2 = (1 / 2 : ℝ) ^ 2 * ‖yr t ω + yTr t ω‖ ^ 2 := by
          dsimp only [zr]; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        dsimp only; rw [← hns, h])
  have hgap_int := integrable_saddle_gap_ergodicAvg hconv hconc hdx hdy hF hzr_m hz_ae hz2 w k
  have hstep_rate : ∀ t : ℕ,
      Integrable (fun ω ↦ ⟪y t ω - w, F (y t ω)⟫_ℝ + ⟪yTilde t ω - w, F (yTilde t ω)⟫_ℝ) P ∧
      2 * η * ((1 / 2 : ℝ) *
          ∫ ω, (⟪y t ω - w, F (y t ω)⟫_ℝ + ⟪yTilde t ω - w, F (yTilde t ω)⟫_ℝ) ∂P) ≤
        ∫ ω, ‖θ t ω - w‖ ^ 2 ∂P - ∫ ω, ‖θ (t + 1) ω - w‖ ^ 2 ∂P +
          η ^ 2 * (3 / 2 + η ^ 2 * L ^ 2 * (22 / 3)) * σ ^ 2 := fun t ↦ by
    let μ := P.map (θr t)
    have hμ : IsProbabilityMeasure μ :=
      (Measure.isProbabilityMeasure_map_iff (hθr_meas t).aemeasurable).mpr inferInstance
    have hμ_int : Integrable (fun q : E ↦ ‖q‖ ^ 2) μ :=
      (integrable_comp_iff_map (hθr_meas t) (measurable_norm.pow_const 2)).mpr (hl2 t).1
    have hYd2 := sfo_mid_l2_id hF hSFO hμ_int η
    have hYTd2 := sfo_mid_l2_one_sub hF hSFO hμ_int η
    let μ' := μ.prod (U.prod D)
    have hs_step := sfo_prod2_step_le hF hSFO measurable_fst hYd_m hYTd_m
      (integrable_fst_prod (ν := U.prod D) hμ_int) hYd2 hYTd2 η w
    have hstats : Integrable (fun a ↦ ‖F a‖ ^ 2) μ ∧
        Integrable (fun p : E × Ξ ↦ ‖Fhat p.1 p.2 - F p.1‖ ^ 2) (μ.prod D) ∧
        ∫ p : E × Ξ, ‖Fhat p.1 p.2 - F p.1‖ ^ 2 ∂(μ.prod D) ≤ σ ^ 2 ∧
        Integrable (fun p : E × Ξ ↦ ‖Fhat p.1 p.2‖ ^ 2) (μ.prod D) ∧
        ∫ p : E × Ξ, ‖Fhat p.1 p.2‖ ^ 2 ∂(μ.prod D) =
          (∫ a, ‖F a‖ ^ 2 ∂μ) + ∫ p : E × Ξ, ‖Fhat p.1 p.2 - F p.1‖ ^ 2 ∂(μ.prod D) :=
      sfo_prod_stats hF hSFO measurable_id hμ_int
    let σt2 : ℝ := ∫ p : E × Ξ, ‖Fhat p.1 p.2 - F p.1‖ ^ 2 ∂(μ.prod D)
    have hθ_w_eq := sfo_integral_theta_sub_eq (D := D) (hθr_meas t) (hθ_ae t) (hl2 t).1 w
    have hθ1_w_eq : ∫ ω, ‖θ (t + 1) ω - w‖ ^ 2 ∂P =
        ∫ p : (E × ℝ × Ξ) × Ξ × Ξ,
          ‖p.1.1 - (η / 2) • (Fhat (Y_d p.1) p.2.1 + Fhat (YT_d p.1) p.2.2) - w‖ ^ 2
          ∂(μ'.prod (D.prod D)) := by
      have h1 : ∫ ω, ‖θ (t + 1) ω - w‖ ^ 2 ∂P = ∫ ω, ‖θr (t + 1) ω - w‖ ^ 2 ∂P :=
        integral_congr_ae ((hθ_ae (t + 1)).mono fun _ h ↦ by dsimp only; rw [h])
      have h1' : ∫ ω, ‖θr (t + 1) ω - w‖ ^ 2 ∂P =
          ∫ ω, ‖((eSfoProd E Ξ (Ξ × Ξ)).symm (θr t ω, r t ω)).1.1 - (η / 2) •
            (Fhat (Y_d ((eSfoProd E Ξ (Ξ × Ξ)).symm (θr t ω, r t ω)).1)
              ((eSfoProd E Ξ (Ξ × Ξ)).symm (θr t ω, r t ω)).2.1 +
            Fhat (YT_d ((eSfoProd E Ξ (Ξ × Ξ)).symm (θr t ω, r t ω)).1)
              ((eSfoProd E Ξ (Ξ × Ξ)).symm (θr t ω, r t ω)).2.2) - w‖ ^ 2 ∂P :=
        integral_congr_ae (ae_of_all P fun ω ↦ by
          simp only [eSfoProd_symm_apply, hθr_succ t ω, step, sfoRampagePlusStep_apply,
            Y_d, YT_d, sfoRampagePlusAntiMid_apply, sfoRampageMid_apply])
      have h2 := sfo_integral_of_map_prod (hθr_meas t) (hr_meas t) (hmap t)
        (g := fun p : E × ℝ × Ξ × Ξ × Ξ ↦
          ‖(eSfoProd E Ξ (Ξ × Ξ)).symm p |>.1.1 - (η / 2) •
            (Fhat (Y_d ((eSfoProd E Ξ (Ξ × Ξ)).symm p).1)
              ((eSfoProd E Ξ (Ξ × Ξ)).symm p).2.1 +
            Fhat (YT_d ((eSfoProd E Ξ (Ξ × Ξ)).symm p).1)
              ((eSfoProd E Ξ (Ξ × Ξ)).symm p).2.2) - w‖ ^ 2)
        ((((measurable_fst.comp (eSfoProd E Ξ (Ξ × Ξ)).symm.measurable).fst.sub
          (((hSFO.2.1.measurable.comp ((hYd_m.comp
            (measurable_fst.comp (eSfoProd E Ξ (Ξ × Ξ)).symm.measurable)).prodMk
            (measurable_snd.comp (eSfoProd E Ξ (Ξ × Ξ)).symm.measurable).fst)).add
            (hSFO.2.1.measurable.comp ((hYTd_m.comp
            (measurable_fst.comp (eSfoProd E Ξ (Ξ × Ξ)).symm.measurable)).prodMk
            (measurable_snd.comp (eSfoProd E Ξ (Ξ × Ξ)).symm.measurable).snd))).const_smul
            (η / 2))).sub measurable_const).norm.pow_const 2)
      have h3 := (eSfoProd_mp (E := E) μ U D (D.prod D)).integral_comp'
        (fun p : E × ℝ × Ξ × Ξ × Ξ ↦
          ‖(eSfoProd E Ξ (Ξ × Ξ)).symm p |>.1.1 - (η / 2) •
            (Fhat (Y_d ((eSfoProd E Ξ (Ξ × Ξ)).symm p).1)
              ((eSfoProd E Ξ (Ξ × Ξ)).symm p).2.1 +
            Fhat (YT_d ((eSfoProd E Ξ (Ξ × Ξ)).symm p).1)
              ((eSfoProd E Ξ (Ξ × Ξ)).symm p).2.2) - w‖ ^ 2)
      refine h1.trans (h1'.trans (h2.trans (h3.symm.trans ?_)))
      exact integral_congr_ae
        (ae_of_all _ fun p ↦ by dsimp only; rw [MeasurableEquiv.symm_apply_apply])
    have hyF_m : Measurable (fun q : E × ℝ × Ξ ↦
        ⟪Y_d q - w, F (Y_d q)⟫_ℝ + ⟪YT_d q - w, F (YT_d q)⟫_ℝ) :=
      (continuous_inner.measurable.comp
        ((hYd_m.sub measurable_const).prodMk (hF.continuous.measurable.comp hYd_m))).add
        (continuous_inner.measurable.comp
          ((hYTd_m.sub measurable_const).prodMk (hF.continuous.measurable.comp hYTd_m)))
    have hyF_int_q : Integrable (fun q : E × ℝ × Ξ ↦
        ⟪Y_d q - w, F (Y_d q)⟫_ℝ + ⟪YT_d q - w, F (YT_d q)⟫_ℝ) μ' :=
      (integrable_inner_l2 (hYd_m.sub measurable_const) (hF.continuous.measurable.comp hYd_m)
        (integrable_sub_const_l2 hYd_m hYd2 w) (integrable_lipschitz_l2 hF hYd_m hYd2)).add
        (integrable_inner_l2 (hYTd_m.sub measurable_const) (hF.continuous.measurable.comp hYTd_m)
          (integrable_sub_const_l2 hYTd_m hYTd2 w) (integrable_lipschitz_l2 hF hYTd_m hYTd2))
    have hyF_lift := sfo_lift_fst (ν := D.prod D) hyF_int_q
    have hyrF_int : Integrable (fun ω ↦
        ⟪yr t ω - w, F (yr t ω)⟫_ℝ + ⟪yTr t ω - w, F (yTr t ω)⟫_ℝ) P :=
      sfo_integrable_of_map_prod (hθr_meas t) (hr_meas t) (hmap t)
        (g := fun p : E × ℝ × Ξ × Ξ × Ξ ↦
          ⟪Y_d (p.1, p.2.1, p.2.2.1) - w, F (Y_d (p.1, p.2.1, p.2.2.1))⟫_ℝ +
            ⟪YT_d (p.1, p.2.1, p.2.2.1) - w, F (YT_d (p.1, p.2.1, p.2.2.1))⟫_ℝ)
        (hyF_m.comp (measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.fst)))
        hyF_lift.1
    have hyF_int : Integrable (fun ω ↦
        ⟪y t ω - w, F (y t ω)⟫_ℝ + ⟪yTilde t ω - w, F (yTilde t ω)⟫_ℝ) P :=
      hyrF_int.congr (by filter_upwards [hy_ae t, hyT_ae t] with ω h1 h2; rw [h1, h2])
    have hyF_eq : ∫ ω, (⟪y t ω - w, F (y t ω)⟫_ℝ + ⟪yTilde t ω - w, F (yTilde t ω)⟫_ℝ) ∂P =
        ∫ q : E × ℝ × Ξ, (⟪Y_d q - w, F (Y_d q)⟫_ℝ + ⟪YT_d q - w, F (YT_d q)⟫_ℝ) ∂μ' := by
      have h1 : ∫ ω, (⟪y t ω - w, F (y t ω)⟫_ℝ + ⟪yTilde t ω - w, F (yTilde t ω)⟫_ℝ) ∂P =
          ∫ ω, (⟪yr t ω - w, F (yr t ω)⟫_ℝ + ⟪yTr t ω - w, F (yTr t ω)⟫_ℝ) ∂P :=
        integral_congr_ae (by
          filter_upwards [hy_ae t, hyT_ae t] with ω h1 h2; rw [h1, h2])
      have h2 := sfo_integral_of_map_prod (hθr_meas t) (hr_meas t) (hmap t)
        (g := fun p : E × ℝ × Ξ × Ξ × Ξ ↦
          ⟪Y_d (p.1, p.2.1, p.2.2.1) - w, F (Y_d (p.1, p.2.1, p.2.2.1))⟫_ℝ +
            ⟪YT_d (p.1, p.2.1, p.2.2.1) - w, F (YT_d (p.1, p.2.1, p.2.2.1))⟫_ℝ)
        (hyF_m.comp (measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.fst)))
      exact h1.trans (h2.trans hyF_lift.2)
    let Fbar_q : E × ℝ × Ξ → E := fun q ↦ (1 / 2 : ℝ) • (F (Y_d q) + F (YT_d q))
    let lhs_q : E × ℝ × Ξ → ℝ := fun q ↦
      η ^ 2 * ‖Fbar_q q‖ ^ 2 - 2 * η * ⟪Fbar_q q, q.1 - w⟫_ℝ +
        η * (⟪Y_d q - w, F (Y_d q)⟫_ℝ + ⟪YT_d q - w, F (YT_d q)⟫_ℝ)
    have hlhs_q_int : Integrable lhs_q μ' := by
      have hsub := hs_step.2.2.1.sub (integrable_fst_prod (ν := U.prod D)
        (integrable_sub_const_l2 measurable_id hμ_int w))
      have heq_fn : (fun q : E × ℝ × Ξ ↦
          (‖q.1 - w‖ ^ 2 - 2 * η * ⟪Fbar_q q, q.1 - w⟫_ℝ + η ^ 2 * ‖Fbar_q q‖ ^ 2) -
            ‖q.1 - w‖ ^ 2 + η * (⟪Y_d q - w, F (Y_d q)⟫_ℝ + ⟪YT_d q - w, F (YT_d q)⟫_ℝ)) =
          lhs_q := by
        ext q; dsimp only [lhs_q]; ring
      rw [← heq_fn]; exact hsub.add (hyF_int_q.const_mul η)
    let c₀ : ℝ → ℝ := fun _ ↦ -(3 / 4 : ℝ) * η ^ 2
    let c₁ : ℝ → ℝ := fun _ ↦ -2 * η ^ 2
    let c₂ : ℝ → ℝ := fun _ ↦ η ^ 2
    let c₃ : ℝ → ℝ := fun s ↦ η ^ 4 * L ^ 2 * (4 * (3 - 7 * s + 7 * s ^ 2))
    have hc3_eq : c₃ = fun s ↦ (12 * η ^ 4 * L ^ 2) + (-28 * η ^ 4 * L ^ 2) * s +
        (28 * η ^ 4 * L ^ 2) * s ^ 2 + 0 * s ^ 3 + 0 * s ^ 4 := by
      ext s; dsimp only [c₃]; ring
    have hc₃_c : Continuous c₃ := by
      rw [hc3_eq]
      exact (((continuous_const.add (continuous_const.mul continuous_id)).add
        (continuous_const.mul (continuous_pow 2))).add
        (continuous_const.mul (continuous_pow 3))).add (continuous_const.mul (continuous_pow 4))
    have hinner_zero : Integrable (fun p : E × Ξ ↦ ⟪F p.1, Fhat p.1 p.2 - F p.1⟫_ℝ) (μ.prod D) ∧
        ∫ p : E × Ξ, ⟪F p.1, Fhat p.1 p.2 - F p.1⟫_ℝ ∂(μ.prod D) = 0 :=
      sfo_prod_inner_sub_zero hF hSFO measurable_id hF.continuous.measurable
        hμ_int (integrable_lipschitz_l2 hF measurable_id hμ_int)
    have hF_prod : Integrable (fun p : E × Ξ ↦ ‖F p.1‖ ^ 2) (μ.prod D) :=
      integrable_fst_prod hstats.1
    have hstats_id : ∫ p : E × Ξ, ‖Fhat p.1 p.2‖ ^ 2 ∂(μ.prod D) =
        (∫ p : E × Ξ, ‖F p.1‖ ^ 2 ∂(μ.prod D)) + σt2 := by
      rw [integral_prod _ (integrable_fst_prod hstats.1)]
      simp only [integral_const, probReal_univ, one_smul]
      exact hstats.2.2.2.2
    have hT0 := sfo_prod_uniform_term (continuous_const : Continuous c₀) hF_prod
    have hT1 := sfo_prod_uniform_term (continuous_const : Continuous c₁) hinner_zero.1
    have hT2 := sfo_prod_uniform_term (continuous_const : Continuous c₂) hstats.2.1
    have hT3 := sfo_prod_uniform_term hc₃_c hstats.2.2.2.1
    have hc0_int : ∫ s, c₀ s ∂U = -(3 / 4 : ℝ) * η ^ 2 := by
      have heq : c₀ = fun s ↦
          (-(3 / 4 : ℝ) * η ^ 2) + 0 * s + 0 * s ^ 2 + 0 * s ^ 3 + 0 * s ^ 4 := by
        ext s; dsimp only [c₀]; ring
      rw [heq, integral_uniform_poly4]; ring
    have hc3_int : ∫ s, c₃ s ∂U = η ^ 4 * L ^ 2 * (22 / 3) := by
      rw [hc3_eq, integral_uniform_poly4]; ring
    have hpt_q : ∀ᵐ q : E × ℝ × Ξ ∂μ',
        lhs_q q ≤ c₀ q.2.1 * ‖F q.1‖ ^ 2 + c₁ q.2.1 * ⟪F q.1, Fhat q.1 q.2.2 - F q.1⟫_ℝ +
          c₂ q.2.1 * ‖Fhat q.1 q.2.2 - F q.1‖ ^ 2 + c₃ q.2.1 * ‖Fhat q.1 q.2.2‖ ^ 2 :=
      (ae_prod_uniform_mem_Icc μ D).mono fun q hq ↦ by
        have hpw := sfo_rampagePlus_pointwise hF hq (η := η) q.1 w (Fhat q.1 q.2.2)
        have hneg : ⟪Optimization.saddleGradOp gx gy q.1,
            Optimization.saddleGradOp gx gy q.1 - Fhat q.1 q.2.2⟫_ℝ =
            -⟪Optimization.saddleGradOp gx gy q.1,
              Fhat q.1 q.2.2 - Optimization.saddleGradOp gx gy q.1⟫_ℝ := by
          rw [← inner_neg_right, neg_sub]
        dsimp only [F, lhs_q, Fbar_q, Y_d, YT_d, c₀, c₁, c₂, c₃]
        dsimp only at hpw
        rw [hneg] at hpw
        rw [show (2 : ℝ) * η ^ 2 * -⟪Optimization.saddleGradOp gx gy q.1,
            Fhat q.1 q.2.2 - Optimization.saddleGradOp gx gy q.1⟫_ℝ =
          -2 * η ^ 2 * ⟪Optimization.saddleGradOp gx gy q.1,
            Fhat q.1 q.2.2 - Optimization.saddleGradOp gx gy q.1⟫_ℝ by ring] at hpw
        rw [norm_sub_rev (Fhat q.1 q.2.2) (Optimization.saddleGradOp gx gy q.1)]
        exact hpw
    have hmono_q := integral_mono_ae hlhs_q_int (((hT0.1.add hT1.1).add hT2.1).add hT3.1) hpt_q
    have hadd1 := integral_add ((hT0.1.add hT1.1).add hT2.1) hT3.1
    have hadd2 := integral_add (hT0.1.add hT1.1) hT2.1
    have hadd3 := integral_add hT0.1 hT1.1
    dsimp only [μ', U] at hT0 hT1 hT2 hT3 hc0_int hc3_int hmono_q hadd1 hadd2 hadd3
    simp only [Pi.add_apply] at hmono_q hadd1 hadd2 hadd3
    rw [hadd1, hadd2, hadd3,
      hT0.2, hT1.2, hT2.2, hT3.2, hc0_int, hc3_int, hinner_zero.2, mul_zero, add_zero,
      show ∫ s, c₂ s ∂(TauCeti.Probability.uniformMeasure 0 1) = η ^ 2 by
        simp [c₂, integral_const],
      hstats_id] at hmono_q
    have hF_coef : (3 / 4 : ℝ) - η ^ 2 * L ^ 2 * (22 / 3) ≥ 0 := by
      have h1 : η * (2 * L * Real.sqrt (22 / 3)) ≤ Real.sqrt 3 :=
        (le_div_iff₀ (mul_pos (mul_pos two_pos hF.pos) (Real.sqrt_pos.mpr (by norm_num)))).mp hη_le
      have hsq := pow_le_pow_left₀
        (mul_nonneg hη_pos.le (mul_nonneg (mul_nonneg zero_le_two hF.pos.le)
          (Real.sqrt_nonneg _))) h1 2
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at hsq
      linarith only [hsq]
    have hF_np : -(η ^ 2 * (3 / 4 - η ^ 2 * L ^ 2 * (22 / 3))) *
        ∫ p : E × Ξ, ‖F p.1‖ ^ 2 ∂(μ.prod D) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg (sq_nonneg η) hF_coef))
        (integral_nonneg fun _ ↦ sq_nonneg _)
    have hlhs_eval : ∫ q : E × ℝ × Ξ, lhs_q q ∂μ' =
        (∫ q : E × ℝ × Ξ, (‖q.1 - w‖ ^ 2 - 2 * η * ⟪Fbar_q q, q.1 - w⟫_ℝ +
          η ^ 2 * ‖Fbar_q q‖ ^ 2) ∂μ') -
          ∫ q : E × ℝ × Ξ, ‖q.1 - w‖ ^ 2 ∂μ' +
          η * ∫ q : E × ℝ × Ξ, (⟪Y_d q - w, F (Y_d q)⟫_ℝ + ⟪YT_d q - w, F (YT_d q)⟫_ℝ) ∂μ' := by
      have hq1w : Integrable (fun q : E × ℝ × Ξ ↦ ‖q.1 - w‖ ^ 2) μ' :=
        integrable_fst_prod (ν := U.prod D) (integrable_sub_const_l2 measurable_id hμ_int w)
      have hFbar_int : Integrable (fun q : E × ℝ × Ξ ↦
          ‖q.1 - w‖ ^ 2 - 2 * η * ⟪Fbar_q q, q.1 - w⟫_ℝ + η ^ 2 * ‖Fbar_q q‖ ^ 2) μ' :=
        hs_step.2.2.1
      have hsub_int : Integrable (fun q : E × ℝ × Ξ ↦
          (‖q.1 - w‖ ^ 2 - 2 * η * ⟪Fbar_q q, q.1 - w⟫_ℝ + η ^ 2 * ‖Fbar_q q‖ ^ 2) -
            ‖q.1 - w‖ ^ 2) μ' :=
        hFbar_int.sub hq1w
      have hmul_int : Integrable (fun q : E × ℝ × Ξ ↦
          η * (⟪Y_d q - w, F (Y_d q)⟫_ℝ + ⟪YT_d q - w, F (YT_d q)⟫_ℝ)) μ' :=
        hyF_int_q.const_mul η
      have heq_fn : lhs_q = fun q ↦
          ((‖q.1 - w‖ ^ 2 - 2 * η * ⟪Fbar_q q, q.1 - w⟫_ℝ + η ^ 2 * ‖Fbar_q q‖ ^ 2) -
            ‖q.1 - w‖ ^ 2) + η * (⟪Y_d q - w, F (Y_d q)⟫_ℝ + ⟪YT_d q - w, F (YT_d q)⟫_ℝ) := by
        ext q; dsimp only [lhs_q]; ring
      rw [heq_fn, integral_add hsub_int hmul_int, integral_sub hFbar_int hq1w, integral_const_mul]
    have hfinal_q : ∫ q : E × ℝ × Ξ, lhs_q q ∂μ' ≤
        η ^ 2 * (1 + η ^ 2 * L ^ 2 * (22 / 3)) * σ ^ 2 := by
      have hring : -(3 / 4 : ℝ) * η ^ 2 * ∫ p : E × Ξ, ‖F p.1‖ ^ 2 ∂(μ.prod D) +
          η ^ 2 * σt2 + η ^ 4 * L ^ 2 * (22 / 3) *
            ((∫ p : E × Ξ, ‖F p.1‖ ^ 2 ∂(μ.prod D)) + σt2) =
          -(η ^ 2 * (3 / 4 - η ^ 2 * L ^ 2 * (22 / 3))) *
            (∫ p : E × Ξ, ‖F p.1‖ ^ 2 ∂(μ.prod D)) +
          η ^ 2 * (1 + η ^ 2 * L ^ 2 * (22 / 3)) * σt2 := by ring
      have hbd1 : η ^ 2 * (1 + η ^ 2 * L ^ 2 * (22 / 3)) * σt2 ≤
          η ^ 2 * (1 + η ^ 2 * L ^ 2 * (22 / 3)) * σ ^ 2 :=
        mul_le_mul_of_nonneg_left hstats.2.2.1 (by positivity)
      linarith only [hmono_q, hring, hF_np, hbd1]
    refine ⟨hyF_int, ?_⟩
    have hnoise : η ^ 2 * (1 + η ^ 2 * L ^ 2 * (22 / 3)) * σ ^ 2 + η ^ 2 * σ ^ 2 / 2 =
        η ^ 2 * (3 / 2 + η ^ 2 * L ^ 2 * (22 / 3)) * σ ^ 2 := by ring
    have h2η : 2 * η * ((1 / 2 : ℝ) *
          ∫ ω, (⟪y t ω - w, F (y t ω)⟫_ℝ + ⟪yTilde t ω - w, F (yTilde t ω)⟫_ℝ) ∂P) =
        η * ∫ ω, (⟪y t ω - w, F (y t ω)⟫_ℝ + ⟪yTilde t ω - w, F (yTilde t ω)⟫_ℝ) ∂P := by ring
    have hsub_eq : ∫ ω, ‖θ (t + 1) ω - w‖ ^ 2 ∂P ≤
        ∫ q : E × ℝ × Ξ, (‖q.1 - w‖ ^ 2 - 2 * η * ⟪Fbar_q q, q.1 - w⟫_ℝ +
          η ^ 2 * ‖Fbar_q q‖ ^ 2) ∂μ' + η ^ 2 * σ ^ 2 / 2 := by
      rw [hθ1_w_eq]
      exact hs_step.2.2.2
    have hcomb : 2 * η * ((1 / 2 : ℝ) *
          ∫ ω, (⟪y t ω - w, F (y t ω)⟫_ℝ + ⟪yTilde t ω - w, F (yTilde t ω)⟫_ℝ) ∂P) =
        ∫ q : E × ℝ × Ξ, lhs_q q ∂μ' + ∫ ω, ‖θ t ω - w‖ ^ 2 ∂P -
          ∫ q : E × ℝ × Ξ, (‖q.1 - w‖ ^ 2 - 2 * η * ⟪Fbar_q q, q.1 - w⟫_ℝ +
            η ^ 2 * ‖Fbar_q q‖ ^ 2) ∂μ' := by
      rw [h2η, hyF_eq, hθ_w_eq, hlhs_eval]; ring
    linarith only [hcomb, hsub_eq, hfinal_q, hnoise]
  have hpoint : ∀ ω, f (θHat ω).fst w.snd - f w.fst (θHat ω).snd ≤
      (2 * ((k : ℝ) + 1))⁻¹ * ∑ t ∈ Finset.range (k + 1),
        (⟪y t ω - w, F (y t ω)⟫_ℝ + ⟪yTilde t ω - w, F (yTilde t ω)⟫_ℝ) := fun ω ↦
    saddle_gap_ergodicAvg_mid_le hconv hconc hdx hdy (fun t ↦ y t ω) (fun t ↦ yTilde t ω) w k
  have hint_sum := (integrable_finsetSum (Finset.range (k + 1)) fun t _ ↦
    (hstep_rate t).1).const_mul (2 * ((k : ℝ) + 1))⁻¹
  have hint_mono : ∫ ω, (f (θHat ω).fst w.snd - f w.fst (θHat ω).snd) ∂P ≤
      ((k + 1 : ℕ) : ℝ)⁻¹ * ∑ t ∈ Finset.range (k + 1), ((1 / 2 : ℝ) *
        ∫ ω, (⟪y t ω - w, F (y t ω)⟫_ℝ + ⟪yTilde t ω - w, F (yTilde t ω)⟫_ℝ) ∂P) := by
    refine (integral_mono hgap_int hint_sum hpoint).trans_eq ?_
    rw [integral_const_mul, integral_finsetSum (Finset.range (k + 1)) fun t _ ↦ (hstep_rate t).1,
      ← Finset.mul_sum]
    push_cast; rw [one_div, mul_comm (2 : ℝ), mul_inv, ← mul_assoc]
  have htel := telescope_expectation_rate (θ := θ) (θ₀ := θ₀) (w := w)
    (g := fun t ↦ (1 / 2 : ℝ) *
      ∫ ω, (⟪y t ω - w, F (y t ω)⟫_ℝ + ⟪yTilde t ω - w, F (yTilde t ω)⟫_ℝ) ∂P)
    (err := η ^ 2 * (3 / 2 + η ^ 2 * L ^ 2 * (22 / 3)) * σ ^ 2)
    (fun _ ↦ rfl) hη_pos k (fun t ↦ (hstep_rate t).2)
  exact ⟨hgap_int, hint_mono.trans (htel.trans_eq (by
    rw [show η ^ 2 * (3 / 2 + η ^ 2 * L ^ 2 * (22 / 3)) * σ ^ 2 / (2 * η) =
      η * (3 / 2 + η ^ 2 * L ^ 2 * (22 / 3)) / 2 * σ ^ 2 by field_simp [hη_pos.ne']]))⟩

end StochasticGames

end Papers.arxiv_2603_22155
