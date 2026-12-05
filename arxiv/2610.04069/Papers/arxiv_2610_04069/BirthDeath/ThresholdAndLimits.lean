module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Romain Azaïs, Benoît Henry, Henri Péchoux,
"Mean squared error reduction of (plug-in) look-ahead estimators for Markov chains",
arXiv:2610.04069 (v1), https://arxiv.org/abs/2610.04069. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv-2610.04069/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2610_04069.BirthDeath.MomentBounds
public import Papers.arxiv_2610_04069.BirthDeath.Symmetry
public import Papers.arxiv_2610_04069.ParametricKernel.DataPartition

import Mathlib.Topology.Order.IntermediateValue

/-!
# Birth-and-Death Process: Threshold Analysis and Iterated `ε → 0⁺`, `L → ∞` Limits

Formalizes the threshold characterization and iterated double limits underlying Proposition 4.5
(`prop:birth-death-comparison`, `sec-application-birth-death.tex:129-151`, `appendix3.tex:558-619`)
for the lazy birth-and-death model on `Fin (L + 1)` in `arXiv:2610.04069v1`:

* **Critical threshold (`bdThresholdTheta`)**: exact algebraic equivalence
  `√(ρ(1 + 3ρ)/(1 + ρ)²) + √((1 - ρ)³/(1 + ρ)²) < 1 ↔ 0 < ρ³ + 4ρ² + 8ρ - 4`, unique root
  `bdThresholdRho ∈ (289/711, 29/71)`, and `bdThresholdTheta ∈ (289/1000, 290/1000) ⊆ (0, 1/2)`.
* **Iterated `ε → 0⁺` then `L → ∞` limits**: exact fixed-`L` boundary formulas via 2-point affine
  `(1 - ε)⁻¹`-interpolation (`bdTotalVar0Eps0`), 3-point quadratic `ε`-interpolation
  (`bdTotalVar1Eps0`), and `(1 - ε)`-factorization (`bdGradCovTraceEps0`), together with `L → ∞`
  limits, positivity bounds, and convergence of `optimalSplitFraction` to
  `bdOptimalSplitFraction θ`.
-/

public section

noncomputable section

open Asymptotics Filter Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2610_04069

/-! ### 1. Cubic Threshold and Variance Ratio Comparison -/

section Threshold

/-- Cubic polynomial `ρ³ + 4ρ² + 8ρ - 4` governing the comparison `√R₁ + √R_θ < 1`
(`appendix3.tex:617-618`). -/
def bdCubicPoly (ρ : ℝ) : ℝ := ρ ^ 3 + 4 * ρ ^ 2 + 8 * ρ - 4

theorem bdCubicPoly_def (ρ : ℝ) : bdCubicPoly ρ = ρ ^ 3 + 4 * ρ ^ 2 + 8 * ρ - 4 := by rfl

/-- Iterated `lim_{L → ∞} lim_{ε → 0⁺}` look-ahead variance ratio `R₁(θ) = ρ(1 + 3ρ) / (1 + ρ)²`
(`appendix3.tex:613`). -/
def bdLimRatioLookAhead (θ : ℝ) : ℝ :=
  bdRho θ * (1 + 3 * bdRho θ) / (1 + bdRho θ) ^ 2

theorem bdLimRatioLookAhead_def (θ : ℝ) :
    bdLimRatioLookAhead θ = bdRho θ * (1 + 3 * bdRho θ) / (1 + bdRho θ) ^ 2 := by rfl

/-- Iterated `lim_{L → ∞} lim_{ε → 0⁺}` parameter-estimation variance ratio
`R_θ(θ) = (1 - ρ)³ / (1 + ρ)²` (`appendix3.tex:615`). -/
def bdLimRatioParam (θ : ℝ) : ℝ :=
  (1 - bdRho θ) ^ 3 / (1 + bdRho θ) ^ 2

theorem bdLimRatioParam_def (θ : ℝ) :
    bdLimRatioParam θ = (1 - bdRho θ) ^ 3 / (1 + bdRho θ) ^ 2 := by rfl

/-- Iterated `lim_{L → ∞} lim_{ε → 0⁺}` optimal split fraction `α*` for `0 < θ < 1 / 2`. -/
def bdOptimalSplitFraction (θ : ℝ) : ℝ :=
  optimalSplitFraction (bdLimRatioLookAhead θ) (bdLimRatioParam θ)

theorem bdOptimalSplitFraction_def (θ : ℝ) :
    bdOptimalSplitFraction θ = optimalSplitFraction (bdLimRatioLookAhead θ) (bdLimRatioParam θ) :=
  by rfl

private lemma bdLimRatio_algebra {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    let a := ρ * (1 + 3 * ρ) / (1 + ρ) ^ 2
    let b := (1 - ρ) ^ 3 / (1 + ρ) ^ 2
    0 < a ∧ a < 1 ∧ 0 < b ∧ 0 < 1 + a - b ∧
      (1 + a - b) ^ 2 - 4 * a = ρ * (1 - ρ) ^ 2 * bdCubicPoly ρ / (1 + ρ) ^ 4 := by
  intro a b
  have h1ρ : 0 < 1 + ρ := by linarith
  have ha0 : 0 < a := by dsimp [a]; positivity
  have ha1 : a < 1 := by
    dsimp [a]; rw [div_lt_one (by positivity)]
    have hdiff : (1 + ρ) ^ 2 - ρ * (1 + 3 * ρ) = (1 - ρ) * (1 + 2 * ρ) := by ring
    have hpos : 0 < (1 - ρ) * (1 + 2 * ρ) := mul_pos (by linarith) (by linarith)
    linarith
  have hb0 : 0 < b := by dsimp [b]; exact div_pos (pow_pos (by linarith) 3) (by positivity)
  have hab : 0 < 1 + a - b := by
    dsimp [a, b]
    have hid : 1 + ρ * (1 + 3 * ρ) / (1 + ρ) ^ 2 - (1 - ρ) ^ 3 / (1 + ρ) ^ 2 =
        (ρ ^ 3 + ρ ^ 2 + 6 * ρ) / (1 + ρ) ^ 2 := by
      field_simp [h1ρ.ne']; ring
    rw [hid]; exact div_pos (by positivity) (by positivity)
  have hfac : (1 + a - b) ^ 2 - 4 * a = ρ * (1 - ρ) ^ 2 * bdCubicPoly ρ / (1 + ρ) ^ 4 := by
    dsimp [a, b]; rw [bdCubicPoly_def]; field_simp [h1ρ.ne']; ring
  exact ⟨ha0, ha1, hb0, hab, hfac⟩

/-- Exact equivalence `√R₁ + √R_θ < 1 ↔ 0 < ρ³ + 4ρ² + 8ρ - 4` for `0 < θ < 1 / 2`. -/
theorem sqrt_bdLimRatio_add_lt_one_iff {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 / 2) :
    Real.sqrt (bdLimRatioLookAhead θ) + Real.sqrt (bdLimRatioParam θ) < 1 ↔
      0 < bdCubicPoly (bdRho θ) := by
  set ρ := bdRho θ
  have hρ0 : 0 < ρ := bdRho_pos hθ0 (by linarith)
  have hρ1 : ρ < 1 := bdRho_lt_one hθ1
  obtain ⟨ha0, ha1, hb0, hab, hfac⟩ := bdLimRatio_algebra hρ0 hρ1
  set a := ρ * (1 + 3 * ρ) / (1 + ρ) ^ 2
  set b := (1 - ρ) ^ 3 / (1 + ρ) ^ 2
  change Real.sqrt a + Real.sqrt b < 1 ↔ _
  have hsa0 : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha0
  have hsa1 : Real.sqrt a < 1 := Real.sqrt_lt' (by norm_num) |>.mpr (by simpa using ha1)
  have hsb0 : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb0
  have h1 : Real.sqrt a + Real.sqrt b < 1 ↔ b < (1 - Real.sqrt a) ^ 2 := by
    constructor
    · intro h; exact (Real.sqrt_lt' (by linarith)).mp (by linarith)
    · intro h; have := (Real.sqrt_lt' (by linarith)).mpr h; linarith
  have h2 : b < (1 - Real.sqrt a) ^ 2 ↔ 2 * Real.sqrt a < 1 + a - b := by
    rw [sub_sq, one_pow, Real.sq_sqrt ha0.le]; constructor <;> intro h <;> linarith
  have h3 : 2 * Real.sqrt a < 1 + a - b ↔ 4 * a < (1 + a - b) ^ 2 := by
    have hsq : (2 * Real.sqrt a) ^ 2 = 4 * a := by rw [mul_pow, Real.sq_sqrt ha0.le]; norm_num
    constructor
    · intro h; rw [← hsq]; exact pow_lt_pow_left₀ h (by positivity) two_ne_zero
    · intro h; rw [← hsq] at h
      by_contra hle; push Not at hle
      exact absurd (pow_le_pow_left₀ hab.le hle 2) (not_le.mpr h)
  have h4 : 4 * a < (1 + a - b) ^ 2 ↔ 0 < ρ * (1 - ρ) ^ 2 * bdCubicPoly ρ / (1 + ρ) ^ 4 := by
    rw [← hfac, sub_pos]
  have h5 : 0 < ρ * (1 - ρ) ^ 2 * bdCubicPoly ρ / (1 + ρ) ^ 4 ↔ 0 < bdCubicPoly ρ := by
    have hc : 0 < ρ * (1 - ρ) ^ 2 / (1 + ρ) ^ 4 :=
      div_pos (mul_pos hρ0 (sq_pos_of_pos (by linarith))) (by positivity)
    rw [show ρ * (1 - ρ) ^ 2 * bdCubicPoly ρ / (1 + ρ) ^ 4 =
        (ρ * (1 - ρ) ^ 2 / (1 + ρ) ^ 4) * bdCubicPoly ρ by ring]
    exact mul_pos_iff_of_pos_left hc
  exact h1.trans (h2.trans (h3.trans (h4.trans h5)))

/-- Exact equivalence `1 < √R₁ + √R_θ ↔ ρ³ + 4ρ² + 8ρ - 4 < 0` for `0 < θ < 1 / 2`. -/
theorem one_lt_sqrt_bdLimRatio_add_iff {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 / 2) :
    1 < Real.sqrt (bdLimRatioLookAhead θ) + Real.sqrt (bdLimRatioParam θ) ↔
      bdCubicPoly (bdRho θ) < 0 := by
  set ρ := bdRho θ
  have hρ0 : 0 < ρ := bdRho_pos hθ0 (by linarith)
  have hρ1 : ρ < 1 := bdRho_lt_one hθ1
  obtain ⟨ha0, ha1, hb0, hab, hfac⟩ := bdLimRatio_algebra hρ0 hρ1
  set a := ρ * (1 + 3 * ρ) / (1 + ρ) ^ 2
  set b := (1 - ρ) ^ 3 / (1 + ρ) ^ 2
  change 1 < Real.sqrt a + Real.sqrt b ↔ _
  have hsa1 : Real.sqrt a < 1 := Real.sqrt_lt' (by norm_num) |>.mpr (by simpa using ha1)
  have hsb0 : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb0
  have h1 : 1 < Real.sqrt a + Real.sqrt b ↔ (1 - Real.sqrt a) ^ 2 < b := by
    constructor
    · intro h
      have hlt : 1 - Real.sqrt a < Real.sqrt b := by linarith
      rw [← Real.sq_sqrt hb0.le]; exact pow_lt_pow_left₀ hlt (by linarith) two_ne_zero
    · intro h
      by_contra hle; push Not at hle
      have hlt : Real.sqrt b ≤ 1 - Real.sqrt a := by linarith
      have := pow_le_pow_left₀ hsb0.le hlt 2
      rw [Real.sq_sqrt hb0.le] at this; linarith
  have h2 : (1 - Real.sqrt a) ^ 2 < b ↔ 1 + a - b < 2 * Real.sqrt a := by
    rw [sub_sq, one_pow, Real.sq_sqrt ha0.le]; constructor <;> intro h <;> linarith
  have h3 : 1 + a - b < 2 * Real.sqrt a ↔ (1 + a - b) ^ 2 < 4 * a := by
    have hsq : (2 * Real.sqrt a) ^ 2 = 4 * a := by rw [mul_pow, Real.sq_sqrt ha0.le]; norm_num
    constructor
    · intro h; rw [← hsq]; exact pow_lt_pow_left₀ h hab.le two_ne_zero
    · intro h; rw [← hsq] at h
      by_contra hle; push Not at hle
      exact absurd (pow_le_pow_left₀ (by positivity) hle 2) (not_le.mpr h)
  have h4 : (1 + a - b) ^ 2 < 4 * a ↔ ρ * (1 - ρ) ^ 2 * bdCubicPoly ρ / (1 + ρ) ^ 4 < 0 := by
    rw [← sub_neg, hfac]
  have h5 : ρ * (1 - ρ) ^ 2 * bdCubicPoly ρ / (1 + ρ) ^ 4 < 0 ↔ bdCubicPoly ρ < 0 := by
    have hc : 0 < ρ * (1 - ρ) ^ 2 / (1 + ρ) ^ 4 :=
      div_pos (mul_pos hρ0 (sq_pos_of_pos (by linarith))) (by positivity)
    rw [show ρ * (1 - ρ) ^ 2 * bdCubicPoly ρ / (1 + ρ) ^ 4 =
        (ρ * (1 - ρ) ^ 2 / (1 + ρ) ^ 4) * bdCubicPoly ρ by ring]
    exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_pos_of_neg hc h⟩
  exact h1.trans (h2.trans (h3.trans (h4.trans h5)))

private lemma bdCubicPoly_strictMonoOn_nonneg : StrictMonoOn bdCubicPoly (Set.Ici 0) := by
  intro x hx y hy hxy
  rw [Set.mem_Ici] at hx hy
  rw [bdCubicPoly_def, bdCubicPoly_def, ← sub_pos]
  have hid : (y ^ 3 + 4 * y ^ 2 + 8 * y - 4) - (x ^ 3 + 4 * x ^ 2 + 8 * x - 4) =
      (y - x) * (y ^ 2 + x * y + x ^ 2 + 4 * (y + x) + 8) := by ring
  rw [hid]
  exact mul_pos (sub_pos.mpr hxy) (by nlinarith)

private lemma existsUnique_bdThresholdRho :
    ∃! rhoBar : ℝ, rhoBar ∈ Set.Ioo (289 / 711 : ℝ) (29 / 71) ∧ bdCubicPoly rhoBar = 0 := by
  have hlo : bdCubicPoly (289 / 711) < 0 := by rw [bdCubicPoly_def]; norm_num
  have hhi : 0 < bdCubicPoly (29 / 71) := by rw [bdCubicPoly_def]; norm_num
  have hcont : ContinuousOn bdCubicPoly (Set.Icc (289 / 711 : ℝ) (29 / 71)) := by
    unfold bdCubicPoly; fun_prop
  have hmem : (0 : ℝ) ∈ Set.Icc (bdCubicPoly (289 / 711)) (bdCubicPoly (29 / 71)) :=
    ⟨hlo.le, hhi.le⟩
  obtain ⟨rhoBar, hrho_icc, hrho_eq⟩ :=
    intermediate_value_Icc (by norm_num : (289 / 711 : ℝ) ≤ 29 / 71) hcont hmem
  have hne_lo : rhoBar ≠ 289 / 711 := fun h ↦ by subst h; linarith
  have hne_hi : rhoBar ≠ 29 / 71 := fun h ↦ by subst h; linarith
  refine ⟨rhoBar, ⟨⟨lt_of_le_of_ne hrho_icc.1 hne_lo.symm,
      lt_of_le_of_ne hrho_icc.2 hne_hi⟩, hrho_eq⟩, ?_⟩
  intro ρ' ⟨hρ'_mem, hρ'_eq⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := bdCubicPoly_strictMonoOn_nonneg (by linarith [hρ'_mem.1] : (0 : ℝ) ≤ ρ')
      (by linarith [hrho_icc.1] : (0 : ℝ) ≤ rhoBar) hlt
    linarith
  · have := bdCubicPoly_strictMonoOn_nonneg (by linarith [hrho_icc.1] : (0 : ℝ) ≤ rhoBar)
      (by linarith [hρ'_mem.1] : (0 : ℝ) ≤ ρ') hgt
    linarith

/-- Unique positive root `ρ̄ ∈ (289/711, 29/71)` of `ρ³ + 4ρ² + 8ρ - 4 = 0`. -/
def bdThresholdRho : ℝ := Classical.choose existsUnique_bdThresholdRho

theorem bdThresholdRho_spec :
    bdThresholdRho ∈ Set.Ioo (289 / 711 : ℝ) (29 / 71) ∧ bdCubicPoly bdThresholdRho = 0 :=
  (Classical.choose_spec existsUnique_bdThresholdRho).1

/-- Critical threshold `θ̄ = ρ̄ / (1 + ρ̄) ∈ (0, 1 / 2)` (`prop:birth-death-comparison`). -/
def bdThresholdTheta : ℝ := bdThresholdRho / (1 + bdThresholdRho)

theorem bdThresholdTheta_def :
    bdThresholdTheta = bdThresholdRho / (1 + bdThresholdRho) := by rfl

theorem bdRho_bdThresholdTheta : bdRho bdThresholdTheta = bdThresholdRho := by
  have hρ := bdThresholdRho_spec.1
  have h1 : 1 + bdThresholdRho ≠ 0 := by linarith [hρ.1]
  rw [bdRho_def, bdThresholdTheta_def]; field_simp [h1]; ring

theorem bdThresholdTheta_mem_Ioo :
    bdThresholdTheta ∈ Set.Ioo (289 / 1000 : ℝ) (290 / 1000) := by
  have hρ := bdThresholdRho_spec.1
  rw [bdThresholdTheta_def, Set.mem_Ioo]
  have h1 : 0 < 1 + bdThresholdRho := by linarith [hρ.1]
  constructor
  · rw [lt_div_iff₀ h1]; linarith [hρ.1]
  · rw [div_lt_iff₀ h1]; linarith [hρ.2]

private lemma bdRho_strictMonoOn : StrictMonoOn bdRho (Set.Ico 0 1) := by
  intro θ₁ hθ₁ θ₂ hθ₂ hlt
  rw [Set.mem_Ico] at hθ₁ hθ₂
  rw [bdRho_def, bdRho_def, div_lt_div_iff₀ (sub_pos.mpr hθ₁.2) (sub_pos.mpr hθ₂.2)]
  nlinarith

theorem bdCubicPoly_bdRho_neg_of_lt {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < bdThresholdTheta) :
    bdCubicPoly (bdRho θ) < 0 := by
  have hmem := bdThresholdTheta_mem_Ioo
  have hlt_rho : bdRho θ < bdThresholdRho := by
    rw [← bdRho_bdThresholdTheta]
    exact bdRho_strictMonoOn ⟨hθ0.le, by linarith [hmem.2]⟩
      ⟨by linarith [hmem.1], by linarith [hmem.2]⟩ hθ1
  rw [← bdThresholdRho_spec.2]
  exact bdCubicPoly_strictMonoOn_nonneg
    (Set.mem_Ici.mpr (bdRho_nonneg hθ0.le (by linarith [hmem.2])))
    (Set.mem_Ici.mpr (by linarith [bdThresholdRho_spec.1.1])) hlt_rho

theorem bdCubicPoly_bdRho_pos_of_gt {θ : ℝ} (hθ0 : bdThresholdTheta < θ) (hθ1 : θ < 1 / 2) :
    0 < bdCubicPoly (bdRho θ) := by
  have hmem := bdThresholdTheta_mem_Ioo
  have hlt_rho : bdThresholdRho < bdRho θ := by
    rw [← bdRho_bdThresholdTheta]
    exact bdRho_strictMonoOn ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
      ⟨by linarith [hmem.1], by linarith⟩ hθ0
  rw [← bdThresholdRho_spec.2]
  exact bdCubicPoly_strictMonoOn_nonneg
    (Set.mem_Ici.mpr (by linarith [bdThresholdRho_spec.1.1]))
    (Set.mem_Ici.mpr (bdRho_nonneg (by linarith [hmem.1]) (by linarith))) hlt_rho

end Threshold

/-! ### 2. Fixed-`L` `ε → 0⁺` and `L → ∞` Limits -/

section IteratedLimits

/-- Total empirical asymptotic variance `∑ x, σ_0^2(x)` for `(L, θ, ε)`. -/
def bdTotalVar0 (L : ℕ) (θ ε : ℝ) : ℝ :=
  ∑ x : Fin (L + 1), asymptoticVarPt (bdKernel L θ ε) (bdPi L θ) 0 x

theorem bdTotalVar0_def (L : ℕ) (θ ε : ℝ) :
    bdTotalVar0 L θ ε =
      ∑ x : Fin (L + 1), asymptoticVarPt (bdKernel L θ ε) (bdPi L θ) 0 x := by rfl

/-- Total 1-step look-ahead asymptotic variance `∑ x, σ_1^2(x)` for `(L, θ, ε)`. -/
def bdTotalVar1 (L : ℕ) (θ ε : ℝ) : ℝ :=
  ∑ x : Fin (L + 1), asymptoticVarPt (bdKernel L θ ε) (bdPi L θ) 1 x

theorem bdTotalVar1_def (L : ℕ) (θ ε : ℝ) :
    bdTotalVar1 L θ ε =
      ∑ x : Fin (L + 1), asymptoticVarPt (bdKernel L θ ε) (bdPi L θ) 1 x := by rfl

/-- Asymptotic variance `s²(L, θ, ε)` of `bdThetaHat` for `0 < θ < 1 / 2` and `ε < 1`. -/
def bdParamVar (L : ℕ) (θ ε : ℝ) : ℝ :=
  θ * (1 - θ) / ((1 - ε) * (1 - (bdPi L θ).real {0} - (bdPi L θ).real {Fin.last L}))

theorem bdParamVar_def (L : ℕ) (θ ε : ℝ) :
    bdParamVar L θ ε =
      θ * (1 - θ) / ((1 - ε) * (1 - (bdPi L θ).real {0} - (bdPi L θ).real {Fin.last L})) := by
  rfl

/-- `1 × 1` asymptotic covariance matrix `Σ(L, θ, ε)` of `bdThetaHat`. -/
def bdParamCov (L : ℕ) (θ ε : ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ bdParamVar L θ ε

theorem bdParamCov_def (L : ℕ) (θ ε : ℝ) :
    bdParamCov L θ ε = Matrix.of fun _ _ ↦ bdParamVar L θ ε := by rfl

/-- Sensitivity covariance trace `Tr(∇(π P^1)ᵀ Σ ∇(π P^1))` for `(L, θ, ε)`. -/
def bdGradCovTrace (L : ℕ) (θ ε : ℝ) : ℝ :=
  gradCovTrace (bdParamFamily L ε) (bdPi L θ) 1 (EuclideanSpace.single 0 θ) (bdParamCov L θ ε)

theorem bdGradCovTrace_def (L : ℕ) (θ ε : ℝ) :
    bdGradCovTrace L θ ε =
      gradCovTrace (bdParamFamily L ε) (bdPi L θ) 1 (EuclideanSpace.single 0 θ)
        (bdParamCov L θ ε) := by rfl

/-- Fixed-`L` limit `lim_{ε → 0⁺} bdTotalVar0 L θ ε` via 2-point affine interpolation at
`ε = 1/3, 1/2`. -/
def bdTotalVar0Eps0 (L : ℕ) (θ : ℝ) : ℝ :=
  2 * bdTotalVar0 L θ (1 / 3) - bdTotalVar0 L θ (1 / 2)

theorem bdTotalVar0Eps0_def (L : ℕ) (θ : ℝ) :
    bdTotalVar0Eps0 L θ = 2 * bdTotalVar0 L θ (1 / 3) - bdTotalVar0 L θ (1 / 2) := by rfl

/-- Fixed-`L` limit `lim_{ε → 0⁺} bdTotalVar1 L θ ε` via 3-point quadratic interpolation at
`ε = 1/4, 1/2, 3/4`. -/
def bdTotalVar1Eps0 (L : ℕ) (θ : ℝ) : ℝ :=
  bdTotalVar0Eps0 L θ +
    3 * (bdTotalVar1 L θ (1 / 4) - bdTotalVar0 L θ (1 / 4)) -
    3 * (bdTotalVar1 L θ (1 / 2) - bdTotalVar0 L θ (1 / 2)) +
    (bdTotalVar1 L θ (3 / 4) - bdTotalVar0 L θ (3 / 4))

theorem bdTotalVar1Eps0_def (L : ℕ) (θ : ℝ) :
    bdTotalVar1Eps0 L θ = bdTotalVar0Eps0 L θ +
      3 * (bdTotalVar1 L θ (1 / 4) - bdTotalVar0 L θ (1 / 4)) -
      3 * (bdTotalVar1 L θ (1 / 2) - bdTotalVar0 L θ (1 / 2)) +
      (bdTotalVar1 L θ (3 / 4) - bdTotalVar0 L θ (3 / 4)) := by rfl

/-- Fixed-`L` limit `lim_{ε → 0⁺} bdGradCovTrace L θ ε`. -/
def bdGradCovTraceEps0 (L : ℕ) (θ : ℝ) : ℝ :=
  bdParamVar L θ 0 *
    ∑ x : Fin (L + 1), deriv (fun ϑ ↦ ((bdKernel L ϑ 0) ∘ₘ bdPi L θ).real {x}) θ ^ 2

theorem bdGradCovTraceEps0_def (L : ℕ) (θ : ℝ) :
    bdGradCovTraceEps0 L θ = bdParamVar L θ 0 *
      ∑ x : Fin (L + 1), deriv (fun ϑ ↦ ((bdKernel L ϑ 0) ∘ₘ bdPi L θ).real {x}) θ ^ 2 := by
  rfl

private lemma bdTotalVar0_eq_affine {L : ℕ} (hL : 2 ≤ L) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 / 2) :
    ∃ A B : ℝ, ∀ ε : ℝ, 0 < ε → ε < 1 → bdTotalVar0 L θ ε = (1 - ε)⁻¹ * A + B := by
  refine ⟨2 * ((∑ x : Fin (L + 1), (bdPi L θ).real {x} ^ 2) *
      (∑ j : Fin L, (1 - ∑ i ∈ Finset.Iic j.castSucc, (bdPi L θ).real {i}) ^ 2 /
        ((bdPi L θ).real {0} * bdRho θ ^ j.val)) -
      ∑ j : Fin L, (1 - 2 * ∑ i ∈ Finset.Iic j.castSucc, (bdPi L θ).real {i}) *
        ((∑ x : Fin (L + 1), (bdPi L θ).real {x} ^ 2) -
          ∑ x ∈ Finset.Iic j.castSucc, (bdPi L θ).real {x} ^ 2) /
        ((bdPi L θ).real {0} * bdRho θ ^ j.val)),
    -1 + ∑ x : Fin (L + 1), (bdPi L θ).real {x} ^ 2, fun ε hε0 hε1 ↦ ?_⟩
  rw [bdTotalVar0_def, sum_asymptoticVarPt_zero_eq hL hθ0 hθ1 hε0 hε1]; ring

theorem tendsto_bdTotalVar0_nhdsWithin {L : ℕ} (hL : 2 ≤ L) {θ : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < 1 / 2) :
    Tendsto (fun ε : ℝ ↦ bdTotalVar0 L θ ε) (𝓝[>] 0) (𝓝 (bdTotalVar0Eps0 L θ)) := by
  obtain ⟨A, B, hAB⟩ := bdTotalVar0_eq_affine hL hθ0 hθ1
  have h0 : bdTotalVar0Eps0 L θ = A + B := by
    rw [bdTotalVar0Eps0_def, hAB (1 / 3) (by norm_num) (by norm_num),
      hAB (1 / 2) (by norm_num) (by norm_num)]
    norm_num; ring
  have hlim : Tendsto (fun ε : ℝ ↦ (1 - ε)⁻¹ * A + B) (𝓝[>] 0) (𝓝 ((1 - (0 : ℝ))⁻¹ * A + B)) :=
    ((((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_id).inv₀ (by norm_num)).mul_const
      A |>.add_const B).mono_left nhdsWithin_le_nhds
  rw [sub_zero, inv_one, one_mul, ← h0] at hlim
  exact hlim.congr' (eventually_mem_set.mpr (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)) |>.mono
    fun ε hε ↦ (hAB ε hε.1 hε.2).symm)

private lemma bdTotalVar1_sub_zero_eq_quad {L : ℕ} (hL : 2 ≤ L) {θ : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < 1 / 2) :
    ∃ a b c : ℝ, ∀ ε : ℝ, 0 < ε → ε < 1 →
      bdTotalVar1 L θ ε - bdTotalVar0 L θ ε = a * ε ^ 2 + b * ε + c := by
  set pB := (bdPi L θ).real {0} + (bdPi L θ).real {Fin.last L}
  set qI := (1 + bdRho θ ^ 2) / (1 + bdRho θ) ^ 2
  set F := ∑ j : Fin L, (bdPi L θ).real {0} * bdRho θ ^ j.val
  set D := ∑ j : Fin L,
    (-(bdPi L θ).real {j.succ} * ∑ i ∈ Finset.Iic j.castSucc, (bdPi L θ).real {i} -
      (bdPi L θ).real {j.castSucc} * (1 - ∑ i ∈ Finset.Iic j.castSucc, (bdPi L θ).real {i}))
  refine ⟨-(pB * 2 + (1 - pB) * (1 + qI)), pB * 2 + (1 - pB) * (2 * qI) - 4 * F,
    1 - pB - (1 - pB) * qI + 4 * F + 4 * D, fun ε hε0 hε1 ↦ ?_⟩
  rw [bdTotalVar1_def, bdTotalVar0_def,
    sum_asymptoticVarPt_one_sub_zero_eq hL hθ0 hθ1 hε0 hε1,
    sum_bdPi_kernel_sq_eq hL hθ0 hθ1 hε0.le hε1.le]
  dsimp only [pB, qI, F, D]; ring

theorem tendsto_bdTotalVar1_nhdsWithin {L : ℕ} (hL : 2 ≤ L) {θ : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < 1 / 2) :
    Tendsto (fun ε : ℝ ↦ bdTotalVar1 L θ ε) (𝓝[>] 0) (𝓝 (bdTotalVar1Eps0 L θ)) := by
  obtain ⟨a, b, c, hq⟩ := bdTotalVar1_sub_zero_eq_quad hL hθ0 hθ1
  have hc : 3 * (bdTotalVar1 L θ (1 / 4) - bdTotalVar0 L θ (1 / 4)) -
      3 * (bdTotalVar1 L θ (1 / 2) - bdTotalVar0 L θ (1 / 2)) +
      (bdTotalVar1 L θ (3 / 4) - bdTotalVar0 L θ (3 / 4)) = c := by
    rw [hq (1 / 4) (by norm_num) (by norm_num), hq (1 / 2) (by norm_num) (by norm_num),
      hq (3 / 4) (by norm_num) (by norm_num)]
    ring
  have hdiff : Tendsto (fun ε : ℝ ↦ bdTotalVar1 L θ ε - bdTotalVar0 L θ ε) (𝓝[>] 0) (𝓝 c) := by
    have hlim : Tendsto (fun ε : ℝ ↦ a * ε ^ 2 + b * ε + c) (𝓝[>] 0)
        (𝓝 (a * (0 : ℝ) ^ 2 + b * 0 + c)) :=
      (((((tendsto_id.pow 2).const_mul a).add (tendsto_id.const_mul b)).add_const c)).mono_left
        nhdsWithin_le_nhds
    rw [sq, mul_zero, mul_zero, mul_zero, add_zero, zero_add] at hlim
    exact hlim.congr' (eventually_mem_set.mpr (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)) |>.mono
      fun ε hε ↦ (hq ε hε.1 hε.2).symm)
  have hcomb := (tendsto_bdTotalVar0_nhdsWithin hL hθ0 hθ1).add hdiff
  have hval : bdTotalVar0Eps0 L θ + c = bdTotalVar1Eps0 L θ := by
    rw [bdTotalVar1Eps0_def, ← hc]; ring
  rw [hval] at hcomb
  exact hcomb.congr fun ε ↦ by ring

theorem bdGradCovTrace_eq_one_sub_mul {L : ℕ} (hL : 4 ≤ L) {θ ε : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < 1 / 2) (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    bdGradCovTrace L θ ε = (1 - ε) * bdGradCovTraceEps0 L θ := by
  have h1ε : 1 - ε ≠ 0 := (sub_pos.mpr hε1).ne'
  rw [bdGradCovTrace_def, bdParamCov_def,
    gradCovTrace_bdKernel_eq (by omega) hθ0 hθ1 hε0 hε1.le (bdParamVar L θ ε),
    bdGradCovTraceEps0_def, bdParamVar_def, bdParamVar_def]
  simp_rw [deriv_bind_bdPi_bdKernel_eq_one_sub_mul hL hθ0 hθ1 hε0 hε1.le, mul_pow,
    ← Finset.mul_sum]
  field_simp [h1ε]; ring

theorem tendsto_bdGradCovTrace_nhdsWithin {L : ℕ} (hL : 4 ≤ L) {θ : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < 1 / 2) :
    Tendsto (fun ε : ℝ ↦ bdGradCovTrace L θ ε) (𝓝[>] 0) (𝓝 (bdGradCovTraceEps0 L θ)) := by
  have hlim : Tendsto (fun ε : ℝ ↦ (1 - ε) * bdGradCovTraceEps0 L θ) (𝓝[>] 0)
      (𝓝 ((1 - (0 : ℝ)) * bdGradCovTraceEps0 L θ)) :=
    (((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_id).mul_const _).mono_left
      nhdsWithin_le_nhds
  rw [sub_zero, one_mul] at hlim
  exact hlim.congr' (eventually_mem_set.mpr (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)) |>.mono
    fun ε hε ↦ (bdGradCovTrace_eq_one_sub_mul hL hθ0 hθ1 hε.1.le hε.2).symm)

theorem tendsto_bdTotalVar0Eps0_atTop {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 / 2) :
    Tendsto (fun L : ℕ ↦ bdTotalVar0Eps0 L θ) atTop
      (𝓝 (bdRho θ * (1 + bdRho θ) / (1 - bdRho θ))) := by
  have h1ρ : 1 - bdRho θ ≠ 0 := (sub_pos.mpr (bdRho_lt_one hθ1)).ne'
  have h3 := prop_4_2_birth_death_mse_pi0 hθ0 hθ1 (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num)
  have h2 := prop_4_2_birth_death_mse_pi0 hθ0 hθ1 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hlim := (h3.const_mul 2).sub h2
  have heq : 2 * (2 / (1 - (1 / 3 : ℝ)) * ((1 + bdRho θ) ^ 2 / (4 * (1 - bdRho θ))) -
      (1 + bdRho θ) / 2) - (2 / (1 - (1 / 2 : ℝ)) * ((1 + bdRho θ) ^ 2 / (4 * (1 - bdRho θ))) -
      (1 + bdRho θ) / 2) = bdRho θ * (1 + bdRho θ) / (1 - bdRho θ) := by
    field_simp [h1ρ]; ring
  rwa [heq] at hlim

theorem tendsto_bdTotalVar1Eps0_atTop {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 / 2) :
    Tendsto (fun L : ℕ ↦ bdTotalVar1Eps0 L θ) atTop
      (𝓝 (bdRho θ ^ 2 * (1 + 3 * bdRho θ) / ((1 + bdRho θ) * (1 - bdRho θ)))) := by
  have hρ0 : 0 < bdRho θ := bdRho_pos hθ0 (by linarith)
  have h1ρ : 1 - bdRho θ ≠ 0 := (sub_pos.mpr (bdRho_lt_one hθ1)).ne'
  have h1ρp : 1 + bdRho θ ≠ 0 := by linarith
  have h14 := (prop_4_3_birth_death_mse_pi1 hθ0 hθ1 (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num)).sub (prop_4_2_birth_death_mse_pi0 hθ0 hθ1 (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num))
  have h12 := (prop_4_3_birth_death_mse_pi1 hθ0 hθ1 (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num)).sub (prop_4_2_birth_death_mse_pi0 hθ0 hθ1 (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num))
  have h34 := (prop_4_3_birth_death_mse_pi1 hθ0 hθ1 (by norm_num : (0 : ℝ) < 3 / 4)
    (by norm_num)).sub (prop_4_2_birth_death_mse_pi0 hθ0 hθ1 (by norm_num : (0 : ℝ) < 3 / 4)
    (by norm_num))
  have hlim := (((tendsto_bdTotalVar0Eps0_atTop hθ0 hθ1).add (h14.const_mul 3)).sub
    (h12.const_mul 3)).add h34
  have heq : bdRho θ * (1 + bdRho θ) / (1 - bdRho θ) +
      3 * ((2 / (1 - (1 / 4 : ℝ)) * ((1 + bdRho θ) ^ 2 / (4 * (1 - bdRho θ))) -
          (1 + bdRho θ) / 2 + 1 - (1 / 4) ^ 2 - (1 - 1 / 4) ^ 2 / (1 + bdRho θ) -
          2 * (1 / 4 + bdRho θ)) -
        (2 / (1 - (1 / 4 : ℝ)) * ((1 + bdRho θ) ^ 2 / (4 * (1 - bdRho θ))) -
          (1 + bdRho θ) / 2)) -
      3 * ((2 / (1 - (1 / 2 : ℝ)) * ((1 + bdRho θ) ^ 2 / (4 * (1 - bdRho θ))) -
          (1 + bdRho θ) / 2 + 1 - (1 / 2) ^ 2 - (1 - 1 / 2) ^ 2 / (1 + bdRho θ) -
          2 * (1 / 2 + bdRho θ)) -
        (2 / (1 - (1 / 2 : ℝ)) * ((1 + bdRho θ) ^ 2 / (4 * (1 - bdRho θ))) -
          (1 + bdRho θ) / 2)) +
      ((2 / (1 - (3 / 4 : ℝ)) * ((1 + bdRho θ) ^ 2 / (4 * (1 - bdRho θ))) -
          (1 + bdRho θ) / 2 + 1 - (3 / 4) ^ 2 - (1 - 3 / 4) ^ 2 / (1 + bdRho θ) -
          2 * (3 / 4 + bdRho θ)) -
        (2 / (1 - (3 / 4 : ℝ)) * ((1 + bdRho θ) ^ 2 / (4 * (1 - bdRho θ))) -
          (1 + bdRho θ) / 2)) =
      bdRho θ ^ 2 * (1 + 3 * bdRho θ) / ((1 + bdRho θ) * (1 - bdRho θ)) := by
    field_simp [h1ρ, h1ρp]; ring
  rwa [heq] at hlim

theorem tendsto_bdGradCovTraceEps0_atTop {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 / 2) :
    Tendsto (fun L : ℕ ↦ bdGradCovTraceEps0 L θ) atTop
      (𝓝 (bdRho θ * (1 - bdRho θ) ^ 2 / (1 + bdRho θ))) := by
  have h1ρp : 1 + bdRho θ ≠ 0 := by linarith [bdRho_pos hθ0 (by linarith)]
  have hlim := (prop_4_4_asymptotic_var_tendsto hθ0 hθ1 (by norm_num : (0 : ℝ) < 1)).mul
    (tendsto_sum_deriv_bind_bdPi_bdKernel_sq_zero hθ0 hθ1)
  have heq : 2 * bdRho θ / ((1 - (0 : ℝ)) * (1 + bdRho θ) ^ 3) *
      ((1 - bdRho θ ^ 2) ^ 2 / 2) = bdRho θ * (1 - bdRho θ) ^ 2 / (1 + bdRho θ) := by
    field_simp [h1ρp]; ring
  rw [heq] at hlim
  exact hlim.congr fun L ↦ by simp only [bdGradCovTraceEps0_def, bdParamVar_def]

theorem bdTotalVar0_pos {L : ℕ} (hL : 2 ≤ L) {θ ε : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 / 2)
    (hε0 : 0 < ε) (hε1 : ε < 1) : 0 < bdTotalVar0 L θ ε := by
  have := isMarkovKernel_bdKernel (L := L) hθ0.le (by linarith) hε0.le hε1.le
  have := isProbabilityMeasure_bdPi hL hθ0.le hθ1
  have := isIrreducible_bdKernel hL hθ0 (by linarith) hε1
  have hue : IsUniformlyErgodic (bdKernel L θ ε) (bdPi L θ) := by
    rw [← bdPiGeneral_eq_bdPi hL hθ0.le (by linarith) hθ1.ne]
    exact isUniformlyErgodic_bdKernel hL hθ0 (by linarith) hε0 hε1
  have hinv : (bdKernel L θ ε).Invariant (bdPi L θ) := by
    rw [← bdPiGeneral_eq_bdPi hL hθ0.le (by linarith) hθ1.ne]
    exact invariant_bdKernel_bdPiGeneral hL hθ0.le (by linarith) hε0.le hε1.le
  have : Nontrivial (Fin (L + 1)) := ⟨⟨0, 1, by simp [Fin.ext_iff]; omega⟩⟩
  have htsum : ∑ x : Fin (L + 1), asymptoticVarPt (bdKernel L θ ε) (bdPi L θ) 0 x =
      ∑' x : Fin (L + 1), asymptoticVarPt (bdKernel L θ ε) (bdPi L θ) 0 x :=
    (tsum_fintype _).symm
  rw [bdTotalVar0_def, htsum]
  exact tsum_asymptoticVarPt_zero_pos_of_nontrivial hue hinv

theorem bdTotalVar1_pos {L : ℕ} (hL : 2 ≤ L) {θ ε : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 / 2)
    (hε0 : 0 < ε) (hε1 : ε < 1) : 0 < bdTotalVar1 L θ ε := by
  have := isMarkovKernel_bdKernel (L := L) hθ0.le (by linarith) hε0.le hε1.le
  have := isProbabilityMeasure_bdPi hL hθ0.le hθ1
  have := isIrreducible_bdKernel hL hθ0 (by linarith) hε1
  have hue : IsUniformlyErgodic (bdKernel L θ ε) (bdPi L θ) := by
    rw [← bdPiGeneral_eq_bdPi hL hθ0.le (by linarith) hθ1.ne]
    exact isUniformlyErgodic_bdKernel hL hθ0 (by linarith) hε0 hε1
  have hinv : (bdKernel L θ ε).Invariant (bdPi L θ) := by
    rw [← bdPiGeneral_eq_bdPi hL hθ0.le (by linarith) hθ1.ne]
    exact invariant_bdKernel_bdPiGeneral hL hθ0.le (by linarith) hε0.le hε1.le
  have htsum : ∑ x : Fin (L + 1), asymptoticVarPt (bdKernel L θ ε) (bdPi L θ) 1 x =
      ∑' x : Fin (L + 1), asymptoticVarPt (bdKernel L θ ε) (bdPi L θ) 1 x :=
    (tsum_fintype _).symm
  rw [bdTotalVar1_def, htsum]
  refine lt_of_le_of_ne (tsum_nonneg fun x ↦ asymptoticVarPt_nonneg hue hinv 1 x) fun h0 ↦ ?_
  have hrow := (rem_3_3_tsum_asymptoticVarPt_eq_zero_iff hue hinv 1).mp h0.symm
  have hzero : ((bdKernel L θ ε ^ 1 : Kernel (Fin (L + 1)) (Fin (L + 1))) 0).real
      {⟨2, by omega⟩} = 0 := by
    rw [pow_one]; exact bdKernel_real_apply_eq_zero_of_dist hL θ ε (Or.inl (by simp))
  have hpos : 0 < (bdPi L θ).real {⟨2, by omega⟩} := bdPi_real_pos hL hθ0 hθ1 ⟨2, by omega⟩
  have heq := congrArg (fun m : Measure (Fin (L + 1)) ↦ m.real {⟨2, by omega⟩}) (hrow 0)
  linarith

theorem bdGradCovTraceEps0_pos {L : ℕ} (hL : 4 ≤ L) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 / 2) :
    0 < bdGradCovTraceEps0 L θ := by
  have hs : 0 < bdParamVar L θ 0 := by
    rw [bdParamVar_def, sub_zero, one_mul]
    exact div_pos (mul_pos hθ0 (by linarith)) (one_sub_bdPi_boundary_pos (by omega) hθ0 hθ1)
  have hidx : (⟨(0 : Fin (L + 1)).val + 1, by simp; omega⟩ : Fin (L + 1)) = ⟨1, by omega⟩ :=
    Fin.ext (by simp)
  have h0 : deriv (fun ϑ ↦ ((bdKernel L ϑ 0) ∘ₘ bdPi L θ).real {(0 : Fin (L + 1))}) θ =
      -(bdPi L θ).real {⟨1, by omega⟩} := by
    rw [deriv_bind_bdPi_bdKernel_eq hL hθ0 hθ1 le_rfl zero_le_one 0, sub_zero, one_mul,
      dite_eq_left (by simp), hidx]
  have h0_pos :
      0 < deriv (fun ϑ ↦ ((bdKernel L ϑ 0) ∘ₘ bdPi L θ).real {(0 : Fin (L + 1))}) θ ^ 2 := by
    rw [h0, neg_sq]
    exact sq_pos_of_pos (bdPi_real_pos (by omega) hθ0 hθ1 ⟨1, by omega⟩)
  have hle : deriv (fun ϑ ↦ ((bdKernel L ϑ 0) ∘ₘ bdPi L θ).real {(0 : Fin (L + 1))}) θ ^ 2 ≤
      ∑ x : Fin (L + 1), deriv (fun ϑ ↦ ((bdKernel L ϑ 0) ∘ₘ bdPi L θ).real {x}) θ ^ 2 :=
    Finset.single_le_sum
      (fun x _ ↦ sq_nonneg (deriv (fun ϑ ↦ ((bdKernel L ϑ 0) ∘ₘ bdPi L θ).real {x}) θ))
      (Finset.mem_univ (0 : Fin (L + 1)))
  rw [bdGradCovTraceEps0_def]
  exact mul_pos hs (lt_of_lt_of_le h0_pos hle)

theorem bdGradCovTrace_pos {L : ℕ} (hL : 4 ≤ L) {θ ε : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 / 2)
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) : 0 < bdGradCovTrace L θ ε := by
  rw [bdGradCovTrace_eq_one_sub_mul hL hθ0 hθ1 hε0 hε1]
  exact mul_pos (sub_pos.mpr hε1) (bdGradCovTraceEps0_pos hL hθ0 hθ1)

private lemma bdTotalVar1Eps0_nonneg {L : ℕ} (hL : 2 ≤ L) {θ : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < 1 / 2) : 0 ≤ bdTotalVar1Eps0 L θ := by
  refine ge_of_tendsto (tendsto_bdTotalVar1_nhdsWithin hL hθ0 hθ1) ?_
  filter_upwards [eventually_mem_set.mpr (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1))] with ε hε
  exact (bdTotalVar1_pos hL hθ0 hθ1 hε.1 hε.2).le

theorem optimalSplitFraction_div_eq {a b c : ℝ} (hc : 0 < c) :
    optimalSplitFraction (a / c) (b / c) = optimalSplitFraction a b := by
  rw [optimalSplitFraction_def, optimalSplitFraction_def, Real.sqrt_div' _ hc.le,
    Real.sqrt_div' _ hc.le]
  have hsc : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  field_simp [hsc]

theorem tendsto_bdOptimalSplitFraction_iterated {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 / 2) :
    (∀ (L : ℕ), 4 ≤ L →
      Tendsto (fun ε : ℝ ↦
        optimalSplitFraction
          (ratioLookAhead (bdKernel L θ ε) (bdPi L θ) 1)
          (ratioParam (bdParamFamily L ε) (bdPi L θ) 1
            (EuclideanSpace.single 0 θ) (bdParamCov L θ ε)))
        (𝓝[>] 0) (𝓝 (optimalSplitFraction (bdTotalVar1Eps0 L θ) (bdGradCovTraceEps0 L θ)))) ∧
    Tendsto (fun L : ℕ ↦ optimalSplitFraction (bdTotalVar1Eps0 L θ) (bdGradCovTraceEps0 L θ))
      atTop (𝓝 (bdOptimalSplitFraction θ)) := by
  have hρ0 : 0 < bdRho θ := bdRho_pos hθ0 (by linarith)
  have h1ρ : 1 - bdRho θ ≠ 0 := (sub_pos.mpr (bdRho_lt_one hθ1)).ne'
  have h1ρp : 1 + bdRho θ ≠ 0 := by linarith
  have hV1_lim := tendsto_bdTotalVar1Eps0_atTop hθ0 hθ1
  have hG_lim := tendsto_bdGradCovTraceEps0_atTop hθ0 hθ1
  have hV1_star_pos : 0 < bdRho θ ^ 2 * (1 + 3 * bdRho θ) / ((1 + bdRho θ) * (1 - bdRho θ)) :=
    div_pos (mul_pos (sq_pos_of_pos hρ0) (by linarith))
      (mul_pos (by linarith) (sub_pos.mpr (bdRho_lt_one hθ1)))
  have hG_star_pos : 0 < bdRho θ * (1 - bdRho θ) ^ 2 / (1 + bdRho θ) :=
    div_pos (mul_pos hρ0 (sq_pos_of_pos (sub_pos.mpr (bdRho_lt_one hθ1)))) (by linarith)
  constructor
  · intro L hL
    have hV1_nn : 0 ≤ bdTotalVar1Eps0 L θ := bdTotalVar1Eps0_nonneg (by omega) hθ0 hθ1
    have hG_pos : 0 < bdGradCovTraceEps0 L θ := bdGradCovTraceEps0_pos hL hθ0 hθ1
    have hden_ne : Real.sqrt (bdTotalVar1Eps0 L θ) + Real.sqrt (bdGradCovTraceEps0 L θ) ≠ 0 := by
      have := Real.sqrt_nonneg (bdTotalVar1Eps0 L θ)
      have := Real.sqrt_pos.mpr hG_pos
      linarith
    have hlim : Tendsto (fun ε : ℝ ↦
        optimalSplitFraction (bdTotalVar1 L θ ε) (bdGradCovTrace L θ ε))
        (𝓝[>] 0) (𝓝 (optimalSplitFraction (bdTotalVar1Eps0 L θ) (bdGradCovTraceEps0 L θ))) := by
      simp only [optimalSplitFraction_def]
      exact (Real.continuous_sqrt.tendsto _ |>.comp (tendsto_bdGradCovTrace_nhdsWithin hL hθ0
        hθ1)).div ((Real.continuous_sqrt.tendsto _ |>.comp
          (tendsto_bdTotalVar1_nhdsWithin (by omega) hθ0 hθ1)).add
          (Real.continuous_sqrt.tendsto _ |>.comp (tendsto_bdGradCovTrace_nhdsWithin hL hθ0 hθ1)))
        hden_ne
    refine hlim.congr' (eventually_mem_set.mpr (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)) |>.mono
      fun ε hε ↦ ?_)
    dsimp only
    rw [ratioLookAhead_def, ratioParam_def, bdParamFamily_def,
      show (EuclideanSpace.single (0 : Fin 1) θ) 0 = θ by simp,
      tsum_fintype, tsum_fintype, ← bdTotalVar1_def, ← bdTotalVar0_def,
      show gradCovTrace (bdParamFamily L ε) (bdPi L θ) 1 (EuclideanSpace.single 0 θ)
          (bdParamCov L θ ε) = bdGradCovTrace L θ ε from rfl]
    exact (optimalSplitFraction_div_eq (bdTotalVar0_pos (by omega) hθ0 hθ1 hε.1 hε.2)).symm
  · have hden_ne : Real.sqrt (bdRho θ ^ 2 * (1 + 3 * bdRho θ) / ((1 + bdRho θ) * (1 - bdRho θ))) +
        Real.sqrt (bdRho θ * (1 - bdRho θ) ^ 2 / (1 + bdRho θ)) ≠ 0 := by
      have := Real.sqrt_pos.mpr hV1_star_pos
      have := Real.sqrt_pos.mpr hG_star_pos
      linarith
    have hlim : Tendsto (fun L : ℕ ↦
        optimalSplitFraction (bdTotalVar1Eps0 L θ) (bdGradCovTraceEps0 L θ))
        atTop (𝓝 (optimalSplitFraction
          (bdRho θ ^ 2 * (1 + 3 * bdRho θ) / ((1 + bdRho θ) * (1 - bdRho θ)))
          (bdRho θ * (1 - bdRho θ) ^ 2 / (1 + bdRho θ)))) := by
      simp only [optimalSplitFraction_def]
      exact (Real.continuous_sqrt.tendsto _ |>.comp hG_lim).div
        ((Real.continuous_sqrt.tendsto _ |>.comp hV1_lim).add
          (Real.continuous_sqrt.tendsto _ |>.comp hG_lim)) hden_ne
    have hV0_star : 0 < bdRho θ * (1 + bdRho θ) / (1 - bdRho θ) :=
      div_pos (mul_pos hρ0 (by linarith)) (sub_pos.mpr (bdRho_lt_one hθ1))
    have hrat : optimalSplitFraction
        (bdRho θ ^ 2 * (1 + 3 * bdRho θ) / ((1 + bdRho θ) * (1 - bdRho θ)))
        (bdRho θ * (1 - bdRho θ) ^ 2 / (1 + bdRho θ)) = bdOptimalSplitFraction θ := by
      rw [← optimalSplitFraction_div_eq hV0_star, bdOptimalSplitFraction_def]
      congr 1
      · rw [bdLimRatioLookAhead_def]; field_simp [h1ρ, h1ρp, hρ0.ne']
      · rw [bdLimRatioParam_def]; field_simp [h1ρ, h1ρp, hρ0.ne']
    rwa [hrat] at hlim

end IteratedLimits

end Papers.arxiv_2610_04069

end
end
