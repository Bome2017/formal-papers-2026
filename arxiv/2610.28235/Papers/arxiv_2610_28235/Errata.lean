module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hedvig Borgen Reiersrud, Clara Bertinelli
   Salucci, Riccardo De Bin, Alessandra Rosalba Brazzale, "Likelihood-Based Confidence Curves
   for Bounded Parameters", arXiv:2610.28235 (v1), https://arxiv.org/abs/2610.28235v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_28235.BivariateTwoBoundedDist

/-!
# Formalization Notes Counterexample and Repaired Threshold Limit (Section 3.2.3)

Formalization of the Section 3.2.3 (`template.tex:383`) corner-threshold discrepancy and its
repaired limit for Reiersrud–Bertinelli Salucci–De Bin–Brazzale (*Likelihood-Based Confidence
Curves for Bounded Parameters*, `arXiv:2610.28235v1`), working under standard Lean axioms on
canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

* `cornerThresholdCounterexampleMu`: concrete interior sequence `μₙ = (n + 1, 3(n + 1))` in
  `(0, ∞)²` diverging to `(∞, ∞)` for which `-λ₁(μₙ) = (2/3)(n + 1) → +∞` at `(σ₁, σ₂, ρ) =
  (1, 1, 1/2)`.
* `cornerThresholdCounterexample_mem_interior`,
  `tendsto_cornerThresholdCounterexampleMu_coord0`,
  `tendsto_cornerThresholdCounterexampleMu_coord1`,
  `neg_precLambda_counterexample_eq`,
  `tendsto_neg_precLambda_counterexample_atTop`: disproof of the simultaneous threshold limit
  `-λ₁, -λ₂ → -∞` in `template.tex:383`.
* `tendsto_min_neg_precLambda_atBot`: sharp repaired limit showing `min(-λ₁, -λ₂) → -∞` as
  `μ₁, μ₂ → ∞` for every `σ₁, σ₂ > 0` and `|ρ| < 1`.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_28235

open MeasureTheory ProbabilityTheory Matrix Set Filter
open scoped Topology

/-- Concrete interior sequence `μₙ = (n + 1, 3 (n + 1))` in `(0, ∞) × (0, ∞)` used to test the
corner threshold remark in Section 3.2.3 (`template.tex:383`). -/
def cornerThresholdCounterexampleMu (n : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then (n + 1 : ℝ) else 3 * (n + 1 : ℝ)

theorem cornerThresholdCounterexampleMu_def :
    cornerThresholdCounterexampleMu = fun n : ℕ ↦
      WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then (n + 1 : ℝ) else 3 * (n + 1 : ℝ) := by rfl

@[simp] theorem cornerThresholdCounterexampleMu_zero_coord (n : ℕ) :
    cornerThresholdCounterexampleMu n 0 = (n + 1 : ℝ) := by rfl

@[simp] theorem cornerThresholdCounterexampleMu_one_coord (n : ℕ) :
    cornerThresholdCounterexampleMu n 1 = 3 * (n + 1 : ℝ) := by rfl

/-- Every iterate `μₙ = (n + 1, 3(n + 1))` lies strictly in the interior `(0, ∞) × (0, ∞)` of the
two-bounded parameter space `M₂ = [0, ∞) × [0, ∞)`. -/
theorem cornerThresholdCounterexampleMu_mem_interior (n : ℕ) :
    cornerThresholdCounterexampleMu n ∈ branchInterior := by
  rw [mem_branchInterior_iff, cornerThresholdCounterexampleMu_zero_coord,
    cornerThresholdCounterexampleMu_one_coord]
  exact ⟨by positivity, by positivity⟩

/-- The first coordinate of `μₙ` tends to `+∞`. -/
theorem tendsto_cornerThresholdCounterexampleMu_coord0 :
    Tendsto (fun n : ℕ ↦ cornerThresholdCounterexampleMu n 0) atTop atTop := by
  simp only [cornerThresholdCounterexampleMu_zero_coord]
  exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds

/-- The second coordinate of `μₙ` tends to `+∞`. -/
theorem tendsto_cornerThresholdCounterexampleMu_coord1 :
    Tendsto (fun n : ℕ ↦ cornerThresholdCounterexampleMu n 1) atTop atTop := by
  simp only [cornerThresholdCounterexampleMu_one_coord]
  exact Filter.Tendsto.const_mul_atTop (r := (3 : ℝ)) (by norm_num)
    tendsto_cornerThresholdCounterexampleMu_coord0

/-- Closed-form evaluation `-λ₁(μₙ) = (2 / 3) (n + 1)` at `σ₁ = 1, σ₂ = 1, ρ = 1 / 2`. -/
theorem neg_precLambda_counterexample_eq (n : ℕ) :
    -precLambda 1 1 (1 / 2) (cornerThresholdCounterexampleMu n) 0 = (2 / 3 : ℝ) * (n + 1 : ℝ) := by
  simp only [precLambda_apply, Matrix.toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_two,
    bivarPrec_apply, precA_apply, precB_apply, cornerThresholdCounterexampleMu_zero_coord,
    cornerThresholdCounterexampleMu_one_coord, Fin.isValue, one_ne_zero, ↓reduceIte]
  norm_num; ring

/-- Counterexample to `template.tex:383`: although `μₙ ∈ (0, ∞)²` moves into the deep interior
with both `μₙ,₁ → +∞` and `μₙ,₂ → +∞`, the first corner threshold `-λ₁(μₙ)` diverges to `+∞`
rather than `-∞` when `σ₁ = 1, σ₂ = 1, ρ = 1 / 2`. -/
theorem tendsto_neg_precLambda_counterexample_atTop :
    Tendsto (fun n : ℕ ↦ -precLambda 1 1 (1 / 2) (cornerThresholdCounterexampleMu n) 0)
      atTop atTop := by
  simp_rw [neg_precLambda_counterexample_eq]
  exact Filter.Tendsto.const_mul_atTop (r := (2 / 3 : ℝ)) (by norm_num)
    tendsto_cornerThresholdCounterexampleMu_coord0

/-- Repaired corner-threshold asymptotics (`template.tex:383`): for all `σ₁ > 0, σ₂ > 0, |ρ| < 1`,
as `μ₁, μ₂ → +∞`, at least one of the two thresholds `-λ₁, -λ₂` diverges to `-∞`, i.e.,
`min (-λ₁(μₙ)) (-λ₂(μₙ)) → -∞`, which together with `tendsto_branchProb0_atTop` ensures
`I_0(t; μₙ) → 0`. -/
theorem tendsto_min_neg_precLambda_atBot {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hρ : |ρ| < 1) {μ : ℕ → EuclideanSpace ℝ (Fin 2)}
    (hμ0 : Tendsto (fun n ↦ μ n 0) atTop atTop)
    (hμ1 : Tendsto (fun n ↦ μ n 1) atTop atTop) :
    Tendsto (fun n ↦ min (-precLambda σ₁ σ₂ ρ (μ n) 0) (-precLambda σ₁ σ₂ ρ (μ n) 1))
      atTop atBot := by
  have h1p : 0 < 1 + ρ := by linarith [(abs_lt.mp hρ).1]
  have h1m : 0 < 1 - ρ := by linarith [(abs_lt.mp hρ).2]
  have h1sq : 1 - ρ ^ 2 ≠ 0 := by nlinarith
  have hweighted : ∀ v : EuclideanSpace ℝ (Fin 2),
      σ₁ * precLambda σ₁ σ₂ ρ v 0 + σ₂ * precLambda σ₁ σ₂ ρ v 1 =
        v 0 / (σ₁ * (1 + ρ)) + v 1 / (σ₂ * (1 + ρ)) := by
    intro v
    simp only [precLambda_apply, Matrix.toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_two,
      bivarPrec_apply, precA_apply, precB_apply, precC_apply, Fin.isValue, one_ne_zero, ↓reduceIte]
    field_simp [hσ₁.ne', hσ₂.ne', h1sq, h1p.ne', h1m.ne']
    ring
  have hbound : ∀ n : ℕ,
      min (-precLambda σ₁ σ₂ ρ (μ n) 0) (-precLambda σ₁ σ₂ ρ (μ n) 1) ≤
        -((μ n 0 / (σ₁ * (1 + ρ)) + μ n 1 / (σ₂ * (1 + ρ))) / (σ₁ + σ₂)) := by
    intro n
    have hw := hweighted (μ n)
    by_cases h0 : (μ n 0 / (σ₁ * (1 + ρ)) + μ n 1 / (σ₂ * (1 + ρ))) / (σ₁ + σ₂) ≤
        precLambda σ₁ σ₂ ρ (μ n) 0
    · exact min_le_of_left_le (neg_le_neg h0)
    · push Not at h0
      have h1 : (μ n 0 / (σ₁ * (1 + ρ)) + μ n 1 / (σ₂ * (1 + ρ))) / (σ₁ + σ₂) ≤
          precLambda σ₁ σ₂ ρ (μ n) 1 := by
        rw [lt_div_iff₀ (add_pos hσ₁ hσ₂)] at h0
        rw [div_le_iff₀ (add_pos hσ₁ hσ₂)]
        nlinarith
      exact min_le_of_right_le (neg_le_neg h1)
  have hnum_top : Tendsto (fun n : ℕ ↦
      (μ n 0 / (σ₁ * (1 + ρ)) + μ n 1 / (σ₂ * (1 + ρ))) / (σ₁ + σ₂)) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    filter_upwards [(Filter.tendsto_atTop.mp (hμ0.atTop_div_const (mul_pos hσ₁ h1p)))
        (B * (σ₁ + σ₂) / 2),
      (Filter.tendsto_atTop.mp (hμ1.atTop_div_const (mul_pos hσ₂ h1p)))
        (B * (σ₁ + σ₂) / 2)] with n hn0 hn1
    rw [le_div_iff₀ (add_pos hσ₁ hσ₂)]
    linarith
  exact tendsto_atBot_mono hbound (tendsto_neg_atTop_atBot.comp hnum_top)

end Papers.arxiv_2610_28235
