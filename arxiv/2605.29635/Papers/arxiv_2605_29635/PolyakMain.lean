module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luxuan Li, Chunfeng Cui, Xiao Wang, "MoSSP:
   A Momentum-Based Single-Loop Stochastic Penalty Method for Nonconvex Constrained
   DC-Regularized Optimization", arXiv:2605.29635, https://arxiv.org/abs/2605.29635. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_29635.PolyakComplexity

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Main Convergence Rates and Oracle Complexity of MoSSP-P (`arXiv:2605.29635`)

Formalizes Section 3.2 and the end of Appendix C.4 (Lemma 3.1, negative-`F*` counterexample,
Theorem 3.2, and Corollary 3.4) of Luxuan Li, Chunfeng Cui, and Xiao Wang, *"MoSSP: A
Momentum-Based Single-Loop Stochastic Penalty Method for Nonconvex Constrained DC-Regularized
Optimization"* (`arXiv:2605.29635`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_29635.polyakRho`, `Papers.arxiv_2605_29635.polyakMu`,
  `Papers.arxiv_2605_29635.polyakAlpha`,
  `Papers.arxiv_2605_29635.hasMonotoneStepBounds_polyakSchedule`,
  `Papers.arxiv_2605_29635.hasPolyakCoupling_polyakSchedule`,
  `Papers.arxiv_2605_29635.exists_admissible_polyakConstants`: constant-in-`k` schedules and
  admissibility verification (`complexity_analysis.tex:701-705`).
- `Papers.arxiv_2605_29635.exists_lemma31_negative_F_star_counterexample`: negative-`F*`
  counterexample to the literal Lemma 3.1 bound
  omitting `- 𝓛*`.
- `Papers.arxiv_2605_29635.polyak_lemma31_repaired`: repaired Lemma 3.1 with `𝓛(w⁰) - 𝓛*`.
- `Papers.arxiv_2605_29635.polyak_rate_with_init_feasibility`,
  `Papers.arxiv_2605_29635.exists_polyak_rate_with_init_feasibility`,
  `Papers.arxiv_2605_29635.polyak_oracle_complexity_eps_stationary`,
  `Papers.arxiv_2605_29635.polyak_oracle_complexity_eps_kkt`: Theorem 3.2 (`O(ε⁻⁴)`).
- `Papers.arxiv_2605_29635.polyak_rate_without_init_feasibility`,
  `Papers.arxiv_2605_29635.polyak_corollary34_eps_stationary`,
  `Papers.arxiv_2605_29635.polyak_corollary34_eps_kkt`: Corollary 3.4 (`O(ε⁻⁵)`).
-/

public section

noncomputable section

namespace Papers.arxiv_2605_29635

open Filter MeasureTheory ProbabilityTheory Set Topology VariationalAnalysis
open scoped RealInnerProductSpace NNReal ENNReal Gradient Pointwise

/-! ### 1. Polyak Parameter Schedules & Admissibility (`complexity_analysis.tex:701-705`) -/

section Schedules

/-- Constant-in-`k` penalty schedule `ρ(K) := ρ₀ * K^l` for **MoSSP-P**. -/
def polyakRho (ρ₀ l : ℝ) (K : ℕ) : ℝ :=
  ρ₀ * (K : ℝ) ^ l

lemma polyakRho_def (ρ₀ l : ℝ) (K : ℕ) :
    polyakRho ρ₀ l K = ρ₀ * (K : ℝ) ^ l := by rfl

/-- Constant-in-`k` smoothing schedule `μ(K) := μ₀ / (K^τ * max L_f L̃)` for **MoSSP-P**. -/
def polyakMu (ρ₀ L_f G C L_c μ₀ τ : ℝ) (K : ℕ) : ℝ :=
  μ₀ / ((K : ℝ) ^ τ * max L_f (tildeL ρ₀ L_f G C L_c))

lemma polyakMu_def (ρ₀ L_f G C L_c μ₀ τ : ℝ) (K : ℕ) :
    polyakMu ρ₀ L_f G C L_c μ₀ τ K =
      μ₀ / ((K : ℝ) ^ τ * max L_f (tildeL ρ₀ L_f G C L_c)) := by rfl

/-- Constant-in-`k` Polyak momentum schedule `α(K) := α₀ * μ₀ / K^τ` for **MoSSP-P**. -/
def polyakAlpha (α₀ μ₀ τ : ℝ) (K : ℕ) : ℝ :=
  α₀ * μ₀ / (K : ℝ) ^ τ

lemma polyakAlpha_def (α₀ μ₀ τ : ℝ) (K : ℕ) :
    polyakAlpha α₀ μ₀ τ K = α₀ * μ₀ / (K : ℝ) ^ τ := by rfl

private lemma tildeL_pos_of_ass {n m : ℕ} {f : PrimalSpace n → ℝ}
    {c : PrimalSpace n → ConstraintSpace m} {h : PrimalSpace n → EReal}
    {g : PrimalSpace n → ℝ} {L_f L_c C G ρ₀ : ℝ}
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G) (hρ₀ : 0 < ρ₀) :
    0 < tildeL ρ₀ L_f G C L_c := by
  rw [tildeL_def]
  have h1 := mul_nonneg (inv_nonneg.mpr hρ₀.le) hAss.nonneg_Lf
  have h2 := sq_pos_of_pos hAss.pos_G
  have h3 := mul_nonneg hAss.pos_C.le hAss.nonneg_Lc
  linarith

private lemma max_Lf_tildeL_pos {n m : ℕ} {f : PrimalSpace n → ℝ}
    {c : PrimalSpace n → ConstraintSpace m} {h : PrimalSpace n → EReal}
    {g : PrimalSpace n → ℝ} {L_f L_c C G ρ₀ : ℝ}
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G) (hρ₀ : 0 < ρ₀) :
    0 < max L_f (tildeL ρ₀ L_f G C L_c) :=
  lt_of_lt_of_le (tildeL_pos_of_ass hAss hρ₀) (le_max_right _ _)

/-- Monotone step-bound admissibility for the constant-in-`k` **MoSSP-P** schedule. -/
theorem hasMonotoneStepBounds_polyakSchedule {n m : ℕ} {f : PrimalSpace n → ℝ}
    {c : PrimalSpace n → ConstraintSpace m} {h : PrimalSpace n → EReal}
    {g : PrimalSpace n → ℝ} {L_f L_c C G : ℝ}
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    {K : ℕ} (hK : 0 < K) {l τ ρ₀ μ₀ β : ℝ}
    (hl : 0 < l) (hlτ : l ≤ τ) (hρ₀ : 0 < ρ₀) (hμ₀ : 0 < μ₀)
    (hρμ : 4 * ρ₀ * μ₀ ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    HasMonotoneStepBounds (fun _ ↦ polyakRho ρ₀ l K)
      (fun _ ↦ polyakMu ρ₀ L_f G C L_c μ₀ τ K) ρ₀ L_f G C L_c β := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hK_one : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr hK
  have hM_pos := max_Lf_tildeL_pos hAss hρ₀
  have hKt_pos : 0 < (K : ℝ) ^ τ := Real.rpow_pos_of_pos hK_pos τ
  refine ⟨hρ₀, fun _ ↦ ?_, fun _ ↦ le_rfl, fun _ ↦ ?_, fun _ ↦ le_rfl, fun _ ↦ ?_,
    hβ0, hβ1⟩
  · rw [polyakRho_def]; exact le_mul_of_one_le_right hρ₀.le (Real.one_le_rpow hK_one hl.le)
  · rw [polyakMu_def]; positivity
  · rw [polyakMu_def, penaltySmoothConst_def, polyakRho_def]
    set M := max L_f (tildeL ρ₀ L_f G C L_c); set tL := tildeL ρ₀ L_f G C L_c
    have htL_pos := tildeL_pos_of_ass hAss hρ₀
    have htL_le : tL / M ≤ 1 := (div_le_one hM_pos).mpr (le_max_right _ _)
    have hKl_le : (K : ℝ) ^ l / (K : ℝ) ^ τ ≤ 1 :=
      (div_le_one hKt_pos).mpr (Real.rpow_le_rpow_of_exponent_le hK_one hlτ)
    rw [show μ₀ / ((K : ℝ) ^ τ * M) * (ρ₀ * (K : ℝ) ^ l * tL) =
      (ρ₀ * μ₀) * ((K : ℝ) ^ l / (K : ℝ) ^ τ) * (tL / M) by field_simp]
    have h1 := mul_le_of_le_one_right (mul_nonneg hρ₀.le hμ₀.le) hKl_le
    have h2 := (mul_le_of_le_one_right (by positivity) htL_le).trans h1
    linarith

/-- Polyak momentum coupling admissibility for the constant-in-`k` **MoSSP-P** schedule. -/
theorem hasPolyakCoupling_polyakSchedule {n m : ℕ} {f : PrimalSpace n → ℝ}
    {c : PrimalSpace n → ConstraintSpace m} {h : PrimalSpace n → EReal}
    {g : PrimalSpace n → ℝ} {L_f L_c C G : ℝ}
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    {K : ℕ} (hK : 0 < K) {l τ ρ₀ μ₀ γ α₀ : ℝ}
    (hlτ : l ≤ τ) (hρ₀ : 0 < ρ₀) (hμ₀ : 0 < μ₀) (hρμ : 4 * ρ₀ * μ₀ ≤ 1)
    (hγ1 : 1 ≤ γ) (hγLf : 8 * L_f ^ 2 ≤ γ)
    (hα₀ : α₀ = 2 * γ / max L_f (tildeL ρ₀ L_f G C L_c))
    (hαμ : α₀ * μ₀ < (K : ℝ) ^ τ) :
    HasPolyakCoupling (fun _ ↦ polyakRho ρ₀ l K)
      (fun _ ↦ polyakMu ρ₀ L_f G C L_c μ₀ τ K) (fun _ ↦ polyakAlpha α₀ μ₀ τ K)
      ρ₀ L_f G C L_c := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hK_one : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr hK
  have hM_pos := max_Lf_tildeL_pos hAss hρ₀
  have hKt_pos : 0 < (K : ℝ) ^ τ := Real.rpow_pos_of_pos hK_pos τ
  have hγ_pos : 0 < γ := lt_of_lt_of_le zero_lt_one hγ1
  have hα₀_pos : 0 < α₀ := by rw [hα₀]; positivity
  set M := max L_f (tildeL ρ₀ L_f G C L_c); set tL := tildeL ρ₀ L_f G C L_c
  refine ⟨fun _ ↦ by rw [polyakAlpha_def]; positivity,
    fun _ ↦ by rw [polyakAlpha_def, div_lt_one hKt_pos]; exact hαμ, fun _ ↦ ?_, fun _ ↦ ?_⟩
  · rw [polyakAlpha_def, polyakMu_def,
      show (α₀ * μ₀ / (K : ℝ) ^ τ)⁻¹ = (K : ℝ) ^ τ * M / (2 * γ * μ₀) by rw [hα₀]; field_simp,
      show (2 * (μ₀ / ((K : ℝ) ^ τ * M)))⁻¹ = (K : ℝ) ^ τ * M / (2 * μ₀) by field_simp]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith [hμ₀])
  · rw [penaltySmoothConst_def, polyakRho_def, polyakAlpha_def, polyakMu_def]
    have htL_le : tL / M ≤ 1 := (div_le_one hM_pos).mpr (le_max_right _ _)
    have hKl_le : (K : ℝ) ^ l / (K : ℝ) ^ τ ≤ 1 :=
      (div_le_one hKt_pos).mpr (Real.rpow_le_rpow_of_exponent_le hK_one hlτ)
    have h1 : ρ₀ * ((K : ℝ) ^ l / (K : ℝ) ^ τ) * (tL / M) ≤ 1 / (4 * μ₀) :=
      ((mul_le_of_le_one_right (by positivity) htL_le).trans
        (mul_le_of_le_one_right hρ₀.le hKl_le)).trans ((le_div_iff₀ (by positivity)).mpr
        (by linarith))
    have hL_term : ρ₀ * (K : ℝ) ^ l * tL ≤ (K : ℝ) ^ τ * M / (4 * μ₀) := by
      rw [show ρ₀ * (K : ℝ) ^ l * tL =
        (K : ℝ) ^ τ * M * (ρ₀ * ((K : ℝ) ^ l / (K : ℝ) ^ τ) * (tL / M)) by field_simp]
      exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring)
    have hLf_term : 2 / (α₀ * μ₀ / (K : ℝ) ^ τ) * L_f ^ 2 ≤ (K : ℝ) ^ τ * M / (8 * μ₀) := by
      rw [show 2 / (α₀ * μ₀ / (K : ℝ) ^ τ) * L_f ^ 2 =
        (L_f ^ 2 / γ) * ((K : ℝ) ^ τ * M / μ₀) by rw [hα₀]; field_simp]
      have hLf_div : L_f ^ 2 / γ ≤ 1 / 8 := (div_le_iff₀ hγ_pos).mpr (by linarith)
      exact (mul_le_mul_of_nonneg_right hLf_div (by positivity)).trans_eq (by ring)
    have hrhs : (3 / 4 : ℝ) * (2 * (μ₀ / ((K : ℝ) ^ τ * M)))⁻¹ =
        (K : ℝ) ^ τ * M / (4 * μ₀) + (K : ℝ) ^ τ * M / (8 * μ₀) := by field_simp; ring
    linarith

/-- Explicit construction of admissible **MoSSP-P** constants `(μ₀, γ, α₀)` for any `ρ₀ > 0`
and bounded-smooth problem data, ensuring `α₀ * μ₀ < 1` so `α(K) < 1` holds for all `K ≥ 1`. -/
theorem exists_admissible_polyakConstants {n m : ℕ} {f : PrimalSpace n → ℝ}
    {c : PrimalSpace n → ConstraintSpace m} {h : PrimalSpace n → EReal}
    {g : PrimalSpace n → ℝ} {L_f L_c C G : ℝ}
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    ∃ μ₀ γ α₀ : ℝ,
      0 < μ₀ ∧ 4 * ρ₀ * μ₀ ≤ 1 ∧ 4 * L_f * μ₀ ≤ 1 ∧
      1 ≤ γ ∧ 8 * L_f ^ 2 ≤ γ ∧
      α₀ = 2 * γ / max L_f (tildeL ρ₀ L_f G C L_c) ∧
      α₀ * μ₀ < 1 := by
  let M : ℝ := max L_f (tildeL ρ₀ L_f G C L_c)
  let γ : ℝ := max 1 (8 * L_f ^ 2)
  let μ₀ : ℝ := min (4 * ρ₀)⁻¹ (min (4 * (L_f + 1))⁻¹ (M / (4 * γ)))
  let α₀ : ℝ := 2 * γ / M
  have hM_pos := max_Lf_tildeL_pos hAss hρ₀
  have hM_ne : M ≠ 0 := hM_pos.ne'
  have hγ1 : 1 ≤ γ := le_max_left 1 (8 * L_f ^ 2)
  have hγ_pos : 0 < γ := lt_of_lt_of_le zero_lt_one hγ1
  have hLf_nn := hAss.nonneg_Lf
  have hμ₀_pos : 0 < μ₀ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hρμ : 4 * ρ₀ * μ₀ ≤ 1 := by
    have hle : μ₀ ≤ (4 * ρ₀)⁻¹ := min_le_left _ _
    have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 4 * ρ₀)
    rwa [mul_inv_cancel₀ (by positivity)] at hmul
  have hLμ : 4 * L_f * μ₀ ≤ 1 := by
    have hle : μ₀ ≤ (4 * (L_f + 1))⁻¹ := (min_le_right _ _).trans (min_le_left _ _)
    refine (mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 4 * L_f)).trans ?_
    rw [← div_eq_mul_inv, div_le_one (by positivity)]; linarith
  have hαμ : α₀ * μ₀ < 1 := by
    have hle : μ₀ ≤ M / (4 * γ) := (min_le_right _ _).trans (min_le_right _ _)
    have hα₀_pos : 0 < α₀ := by dsimp [α₀]; positivity
    have heq : α₀ * (M / (4 * γ)) = 1 / 2 := by dsimp [α₀]; field_simp; ring
    linarith [mul_le_mul_of_nonneg_left hle hα₀_pos.le]
  exact ⟨μ₀, γ, α₀, hμ₀_pos, hρμ, hLμ, hγ1, le_max_right _ _, rfl, hαμ⟩

end Schedules

/-! ### 2. Repaired Lemma 3.1 & Negative-`F*` Counterexample (`sections/algorithm.tex:109-151`) -/

section Lemma31AndCounterexample

private lemma three_term_max_bound {a₁ a₂ a₃ b₁ b₂ b₃ t₁ t₂ t₃ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ha₃ : 0 ≤ a₃) (ht₁ : 0 ≤ t₁)
    (hb₁ : b₁ ≤ a₁ * t₁) (hb₂ : b₂ ≤ a₂ * t₂) (hb₃ : b₃ ≤ a₃ * t₃) :
    b₁ + b₂ + b₃ ≤ (a₁ + a₂ + a₃) * max t₁ (max t₂ t₃) := by
  set T := max t₁ (max t₂ t₃)
  have hT₁ : t₁ ≤ T := le_max_left _ _
  have hT₂ : t₂ ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hT₃ : t₃ ≤ T := (le_max_right _ _).trans (le_max_right _ _)
  have hT_nn : 0 ≤ T := ht₁.trans hT₁
  have h1 := hb₁.trans (mul_le_mul_of_nonneg_left hT₁ ha₁)
  have h2 := hb₂.trans (mul_le_mul_of_nonneg_left hT₂ ha₂)
  have h3 := hb₃.trans (mul_le_mul_of_nonneg_left hT₃ ha₃)
  nlinarith

/-- **Repaired Lemma 3.1** (`sections/algorithm.tex:109-151`): asymptotic convergence bounds for
**MoSSP-P** under `0 < l ≤ τ`, replacing `(𝓛(w⁰) + 1)` by `(𝓛(w⁰) - 𝓛* + 1)` with explicit
`K`- and `w₀`-independent constants `C_crit, C_stat > 0`. -/
theorem polyak_lemma31_repaired {n m : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {ν : Measure Ξ} [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
    {f : PrimalSpace n → ℝ} {tf : PrimalSpace n → Ξ → ℝ}
    {c : PrimalSpace n → ConstraintSpace m} {h : PrimalSpace n → EReal}
    {g : PrimalSpace n → ℝ} {L_f L_c C G σ : ℝ}
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    (horacle : IsUnbiasedBoundedVarOracle ν tf f σ)
    {ξ : ℕ → Ω → Ξ} (hiid : IsIIDSampleSeq P ν ξ)
    {l τ ρ₀ μ₀ γ α₀ β : ℝ}
    (hl : 0 < l) (hlτ : l ≤ τ) (hρ₀ : 0 < ρ₀) (hμ₀ : 0 < μ₀) (hρμ : 4 * ρ₀ * μ₀ ≤ 1)
    (hγ1 : 1 ≤ γ) (hγLf : 8 * L_f ^ 2 ≤ γ)
    (hα₀ : α₀ = 2 * γ / max L_f (tildeL ρ₀ L_f G C L_c))
    (hαμ : α₀ * μ₀ < 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    ∃ C_crit > 0, ∃ C_stat > 0, ∀ (K : ℕ), 1 ≤ K → ∀ (w₀ : JointSpace n), h w₀.fst ≠ ⊤ →
      let ρ := fun _ : ℕ ↦ polyakRho ρ₀ l K
      let μ := fun _ : ℕ ↦ polyakMu ρ₀ L_f G C L_c μ₀ τ K
      let α := fun _ : ℕ ↦ polyakAlpha α₀ μ₀ τ K
      let w := mosspPIter tf c h g ρ μ α β w₀ ξ; let P_K := randomizedOutputMeasure P K
      let ΔΦ := potentialVal f c h g (ρ 0) (μ 0) w₀ - potentialLowerBound f h g G (μ 0)
      let E₀ := ∫ ω, ‖mosspPError f tf c h g ρ μ α β w₀ ξ 0 ω‖ ^ 2 ∂P
      max (∫ p, ‖mosspPResidual f tf c h g ρ μ α β w₀ ξ p.2.val p.1‖ ^ 2 ∂P_K)
          (∫ p, ‖(w (p.2.val + 1) p.1).fst -
              proxOp (μ 0) (realToEReal g) (w p.2.val p.1).snd‖ ^ 2 ∂P_K) ≤
        C_crit * max ((K : ℝ) ^ (τ - 1) * (ΔΦ + 1))
          (max ((K : ℝ) ^ (τ - 1) * E₀) ((K : ℝ) ^ (-τ))) ∧
      ∫ p, ‖constraintAdjoint c (w (p.2.val + 1) p.1).fst
          (c (w (p.2.val + 1) p.1).fst)‖ ^ 2 ∂P_K ≤
        C_stat * max ((K : ℝ) ^ (-2 * l + τ - 1) * (ΔΦ + 1))
          (max ((K : ℝ) ^ (-2 * l + τ - 1) * E₀) ((K : ℝ) ^ (-2 * l))) := by
  have hM_pos := max_Lf_tildeL_pos hAss hρ₀
  have hγ_pos : 0 < γ := lt_of_lt_of_le zero_lt_one hγ1
  have hα₀_pos : 0 < α₀ := by rw [hα₀]; positivity
  set M := max L_f (tildeL ρ₀ L_f G C L_c)
  let M₀_bar : ℝ := 1 / 16 + β⁻¹ ^ 2 + 1 / 3 * ((μ₀ / M) / β) ^ 2
  let M₁ : ℝ := 1 / 16 + β⁻¹ ^ 2
  let a₁ : ℝ := (96 * M₀_bar + 9) * (M / μ₀)
  let a₂ : ℝ := (48 * M₀_bar + 6) * (M / μ₀)
  let a₃ : ℝ := (48 * M₀_bar + 6) * (α₀ ^ 2 * μ₀ * M * σ ^ 2)
  let b₁ : ℝ := (192 * M₁ + 18) * (M / (μ₀ * ρ₀ ^ 2))
  let b₂ : ℝ := (12 + 96 * M₁) * (M / (μ₀ * ρ₀ ^ 2))
  let b₃ : ℝ := (12 + 96 * M₁) * (α₀ ^ 2 * μ₀ * M * σ ^ 2 / ρ₀ ^ 2) + 18 * G ^ 2 / ρ₀ ^ 2
  have ha_pos : 0 < a₁ + a₂ + a₃ := by
    have := horacle.pos_sigma; dsimp [a₁, a₂, a₃, M₀_bar]; positivity
  have hb_pos : 0 < b₁ + b₂ + b₃ := by
    have := horacle.pos_sigma; have := hAss.pos_G; dsimp [b₁, b₂, b₃, M₁]; positivity
  refine ⟨a₁ + a₂ + a₃, ha_pos, b₁ + b₂ + b₃, hb_pos, fun K hK w₀ hw₀ ↦ ?_⟩
  have hK_pos_nat : 0 < K := Nat.pos_of_ne_zero (Nat.ne_zero_of_lt hK)
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK_pos_nat
  have hK_one : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr hK_pos_nat
  have hKt_ge1 : (1 : ℝ) ≤ (K : ℝ) ^ τ := Real.one_le_rpow hK_one (lt_of_lt_of_le hl hlτ).le
  have hb := hasMonotoneStepBounds_polyakSchedule hAss hK_pos_nat hl hlτ hρ₀ hμ₀ hρμ hβ0 hβ1
  have hc := hasPolyakCoupling_polyakSchedule hAss hK_pos_nat hlτ hρ₀ hμ₀ hρμ hγ1 hγLf hα₀
    (lt_of_lt_of_le hαμ hKt_ge1)
  set ρConst := polyakRho ρ₀ l K; set μConst := polyakMu ρ₀ L_f G C L_c μ₀ τ K
  set αConst := polyakAlpha α₀ μ₀ τ K
  have hμ_le_bar : μConst ≤ μ₀ / M := by
    rw [show μConst = μ₀ / ((K : ℝ) ^ τ * M) from polyakMu_def _ _ _ _ _ _ _ K]
    exact div_le_div_of_nonneg_left hμ₀.le hM_pos (le_mul_of_one_le_left hM_pos.le hKt_ge1)
  have hM₀_le : 1 / 16 + β⁻¹ ^ 2 + 1 / 3 * (μConst / β) ^ 2 ≤ M₀_bar := by
    have h1 : 0 ≤ μConst / β := div_nonneg (hb.pos_mu 0).le hβ0.le
    have h2 : μConst / β ≤ (μ₀ / M) / β := div_le_div_of_nonneg_right hμ_le_bar hβ0.le
    dsimp [M₀_bar]; nlinarith
  have hΔΦ_nn : 0 ≤ potentialVal f c h g ρConst μConst w₀ - potentialLowerBound f h g G μConst :=
    sub_nonneg.mpr (potentialVal_ge_potentialLowerBound hAss
      (hb.pos_rho0.trans_le (hb.rho0_le 0)).le (hb.pos_mu 0) le_rfl hw₀)
  have hE₀_nn : 0 ≤ ∫ ω, ‖mosspPError f tf c h g (fun _ ↦ ρConst) (fun _ ↦ μConst)
      (fun _ ↦ αConst) β w₀ ξ 0 ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hKt_ne : (K : ℝ) ^ τ ≠ 0 := (Real.rpow_pos_of_pos hK_pos τ).ne'
  have hKl_ne : (K : ℝ) ^ l ≠ 0 := (Real.rpow_pos_of_pos hK_pos l).ne'
  have hK_ne : (K : ℝ) ≠ 0 := hK_pos.ne'
  have hinv_μK : (μConst * (K : ℝ))⁻¹ = (M / μ₀) * (K : ℝ) ^ (τ - 1) := by
    rw [Real.rpow_sub hK_pos τ 1, Real.rpow_one,
      show μConst = μ₀ / ((K : ℝ) ^ τ * M) from polyakMu_def _ _ _ _ _ _ _ K]; field_simp
  have hα_term : αConst ^ 2 * σ ^ 2 / μConst = (α₀ ^ 2 * μ₀ * M * σ ^ 2) * (K : ℝ) ^ (-τ) := by
    rw [Real.rpow_neg hK_pos.le,
      show μConst = μ₀ / ((K : ℝ) ^ τ * M) from polyakMu_def _ _ _ _ _ _ _ K,
      show αConst = α₀ * μ₀ / (K : ℝ) ^ τ from polyakAlpha_def _ _ _ K]; field_simp
  set ΔΦ := potentialVal f c h g ρConst μConst w₀ - potentialLowerBound f h g G μConst
  set E₀ := ∫ ω, ‖mosspPError f tf c h g (fun _ ↦ ρConst) (fun _ ↦ μConst)
    (fun _ ↦ αConst) β w₀ ξ 0 ω‖ ^ 2 ∂P
  constructor
  · have hcrit := polyak_criticality_measure_const_le hAss horacle hiid hb hc
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) w₀ hw₀ hK_pos_nat
    dsimp only at hcrit; set M₀ := 1 / 16 + β⁻¹ ^ 2 + 1 / 3 * (μConst / β) ^ 2
    have ht1 : (96 * M₀ + 9) / (μConst * K) * ΔΦ ≤ a₁ * ((K : ℝ) ^ (τ - 1) * (ΔΦ + 1)) := by
      rw [div_eq_mul_inv, hinv_μK]
      have h1 : (96 * M₀ + 9) * (M / μ₀ * (K : ℝ) ^ (τ - 1)) ≤ a₁ * (K : ℝ) ^ (τ - 1) :=
        (mul_le_mul_of_nonneg_right (show 96 * M₀ + 9 ≤ 96 * M₀_bar + 9 by linarith)
          (by positivity)).trans_eq (by dsimp [a₁]; ring)
      exact (mul_le_mul_of_nonneg_right h1 hΔΦ_nn).trans
        ((mul_le_mul_of_nonneg_left (show ΔΦ ≤ ΔΦ + 1 by linarith)
          (by dsimp [a₁, M₀_bar]; positivity)).trans_eq (by ring))
    have ht2 : (48 * M₀ + 6) / (μConst * K) * E₀ ≤ a₂ * ((K : ℝ) ^ (τ - 1) * E₀) := by
      rw [div_eq_mul_inv, hinv_μK]
      have h1 := mul_le_mul_of_nonneg_right (show 48 * M₀ + 6 ≤ 48 * M₀_bar + 6 by linarith)
        (by positivity : 0 ≤ M / μ₀ * (K : ℝ) ^ (τ - 1))
      exact (mul_le_mul_of_nonneg_right h1 hE₀_nn).trans_eq (by dsimp [a₂]; ring)
    have ht3 : (48 * M₀ + 6) * αConst ^ 2 * σ ^ 2 / μConst ≤ a₃ * (K : ℝ) ^ (-τ) := by
      rw [show (48 * M₀ + 6) * αConst ^ 2 * σ ^ 2 / μConst =
        (48 * M₀ + 6) * (αConst ^ 2 * σ ^ 2 / μConst) by ring, hα_term]
      exact (mul_le_mul_of_nonneg_right (show 48 * M₀ + 6 ≤ 48 * M₀_bar + 6 by linarith)
        (by positivity)).trans_eq (by dsimp [a₃]; ring)
    exact hcrit.trans (three_term_max_bound (by dsimp [a₁, M₀_bar]; positivity)
      (by dsimp [a₂, M₀_bar]; positivity)
      (by have := horacle.pos_sigma; dsimp [a₃, M₀_bar]; positivity)
      (by positivity) ht1 ht2 ht3)
  · have hstat := polyak_infeasible_stationarity_const_le hAss horacle hiid hb hc
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) w₀ hw₀ hK_pos_nat
    dsimp only at hstat
    have hinv_K2l : (ρConst ^ 2)⁻¹ = (ρ₀ ^ 2)⁻¹ * (K : ℝ) ^ (-2 * l) := by
      have hr : (K : ℝ) ^ (-2 * l) = (((K : ℝ) ^ l) ^ 2)⁻¹ := by
        rw [show (-2 * l : ℝ) = -(l * 2) by ring, Real.rpow_neg hK_pos.le,
          Real.rpow_mul hK_pos.le, Real.rpow_two]
      rw [hr, show ρConst = ρ₀ * (K : ℝ) ^ l from polyakRho_def _ _ K]; field_simp
    have hinv_μρK : (μConst * ρConst ^ 2 * (K : ℝ))⁻¹ =
        (M / (μ₀ * ρ₀ ^ 2)) * (K : ℝ) ^ (-2 * l + τ - 1) := by
      rw [show (μConst * ρConst ^ 2 * (K : ℝ))⁻¹ = (μConst * (K : ℝ))⁻¹ * (ρConst ^ 2)⁻¹ by ring,
        hinv_μK, hinv_K2l,
        show M / μ₀ * (K : ℝ) ^ (τ - 1) * ((ρ₀ ^ 2)⁻¹ * (K : ℝ) ^ (-2 * l)) =
          (M / (μ₀ * ρ₀ ^ 2)) * ((K : ℝ) ^ (τ - 1) * (K : ℝ) ^ (-2 * l)) by ring,
        ← Real.rpow_add hK_pos, show τ - 1 + -2 * l = -2 * l + τ - 1 by ring]
    have hstat_t1 : (192 * M₁ + 18) / (μConst * ρConst ^ 2 * K) * ΔΦ ≤
        b₁ * ((K : ℝ) ^ (-2 * l + τ - 1) * (ΔΦ + 1)) := by
      rw [show (192 * M₁ + 18) / (μConst * ρConst ^ 2 * K) = b₁ * (K : ℝ) ^ (-2 * l + τ - 1) by
        rw [div_eq_mul_inv, hinv_μρK]; dsimp [b₁]; ring]
      exact (mul_le_mul_of_nonneg_left (show ΔΦ ≤ ΔΦ + 1 by linarith)
        (by dsimp [b₁, M₁]; positivity)).trans_eq (by ring)
    have hstat_t2 : (12 + 96 * M₁) / (μConst * ρConst ^ 2 * K) * E₀ ≤
        b₂ * ((K : ℝ) ^ (-2 * l + τ - 1) * E₀) := by
      rw [div_eq_mul_inv, hinv_μρK]; exact le_of_eq (by dsimp [b₂]; ring)
    have hstat_t3 : (12 + 96 * M₁) * αConst ^ 2 * σ ^ 2 / (μConst * ρConst ^ 2) +
        18 * G ^ 2 / ρConst ^ 2 ≤ b₃ * (K : ℝ) ^ (-2 * l) := by
      have hKt_le : (K : ℝ) ^ (-τ) ≤ 1 := by
        rw [Real.rpow_neg hK_pos.le]; exact inv_le_one_of_one_le₀ hKt_ge1
      have h1 : (12 + 96 * M₁) * αConst ^ 2 * σ ^ 2 / (μConst * ρConst ^ 2) ≤
          ((12 + 96 * M₁) * (α₀ ^ 2 * μ₀ * M * σ ^ 2 / ρ₀ ^ 2)) * (K : ℝ) ^ (-2 * l) := by
        rw [show (12 + 96 * M₁) * αConst ^ 2 * σ ^ 2 / (μConst * ρConst ^ 2) =
            (12 + 96 * M₁) * (αConst ^ 2 * σ ^ 2 / μConst) * (ρConst ^ 2)⁻¹ by ring,
          hα_term, hinv_K2l]
        have := horacle.pos_sigma
        refine (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity) hKt_le)
          (by dsimp [M₁]; positivity)).trans_eq' (by ring)
      have h2 : 18 * G ^ 2 / ρConst ^ 2 = (18 * G ^ 2 / ρ₀ ^ 2) * (K : ℝ) ^ (-2 * l) := by
        rw [div_eq_mul_inv, hinv_K2l]; ring
      dsimp [b₃]; linarith
    have h4 := three_term_max_bound (by dsimp [b₁, M₁]; positivity) (by dsimp [b₂, M₁]; positivity)
      (by have := horacle.pos_sigma; have := hAss.pos_G; dsimp [b₃, M₁]; positivity)
      (by positivity) hstat_t1 hstat_t2 hstat_t3
    exact hstat.trans (by linarith)

private def err3E0 : PrimalSpace 1 := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
private def err3F (x : PrimalSpace 1) : ℝ := Real.sqrt ((x 0) ^ 2 + 1) - 101
private def err3D (t : ℝ) : ℝ := t / Real.sqrt (t ^ 2 + 1)

private lemma err3F_grad_props :
    Differentiable ℝ err3F ∧ (∀ x : PrimalSpace 1, ∇ err3F x = err3D (x 0) • err3E0) ∧
      (∀ x y : PrimalSpace 1, ‖∇ err3F x - ∇ err3F y‖ ≤ 1 * ‖x - y‖) ∧
      (∀ x : PrimalSpace 1, ‖∇ err3F x‖ ≤ 1) := by
  have he0 : ‖err3E0‖ = 1 := by simp [err3E0]
  have hnorm_mul : ∀ r : ℝ, ‖r • err3E0‖ = |r| := fun r ↦ by
    rw [norm_smul, he0, mul_one, Real.norm_eq_abs]
  have hproj : ∀ x : PrimalSpace 1,
      HasFDerivAt (fun y : PrimalSpace 1 ↦ y 0) (innerSL ℝ err3E0) x := fun x ↦ by
    rw [show (fun y : PrimalSpace 1 ↦ y 0) = innerSL ℝ err3E0 from
      funext fun y ↦ by simp [err3E0, innerSL_apply_apply, EuclideanSpace.inner_single_left]]
    exact (innerSL ℝ err3E0).hasFDerivAt
  have hφ : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Real.sqrt (s ^ 2 + 1) - 101) (err3D t) t :=
    fun t ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 + 1) (2 * t) t := by
        simpa using (hasDerivAt_pow 2 t).add_const 1
      have hsq : 0 < Real.sqrt (t ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
      refine ((h1.sqrt (by positivity)).sub_const 101).congr_deriv ?_
      dsimp [err3D]; field_simp
  have hgradAt : ∀ x : PrimalSpace 1, HasGradientAt err3F (err3D (x 0) • err3E0) x := fun x ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine ((hφ (x 0)).comp_hasFDerivAt x (hproj x)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [err3E0, innerSL_apply_apply, EuclideanSpace.inner_single_left]
  have hgrad : ∀ x : PrimalSpace 1, ∇ err3F x = err3D (x 0) • err3E0 :=
    fun x ↦ (hgradAt x).gradient
  have hderiv : ∀ t : ℝ, HasDerivAt err3D (1 / ((t ^ 2 + 1) * Real.sqrt (t ^ 2 + 1))) t :=
    fun t ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 + 1) (2 * t) t := by
        simpa using (hasDerivAt_pow 2 t).add_const 1
      have h2 := (h1.sqrt (by positivity)).congr_deriv
        (show 2 * t / (2 * Real.sqrt (t ^ 2 + 1)) = t / Real.sqrt (t ^ 2 + 1) by field_simp)
      refine (HasDerivAt.div (hasDerivAt_id t) h2
        (Real.sqrt_pos.mpr (by positivity)).ne').congr_deriv ?_
      have hsq2 : Real.sqrt (t ^ 2 + 1) ^ 2 = t ^ 2 + 1 := Real.sq_sqrt (by positivity)
      simp only [id_eq]; field_simp; rw [hsq2]; ring
  have hdlip : ∀ a b : ℝ, |err3D a - err3D b| ≤ 1 * |a - b| := fun a b ↦ by
    simpa only [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun t _ ↦ (hderiv t).differentiableAt)
      (fun t _ ↦ by
        rw [(hderiv t).deriv, Real.norm_of_nonneg (by positivity), one_div,
          inv_le_one₀ (by positivity)]
        have h2 : 1 ≤ Real.sqrt (t ^ 2 + 1) := Real.one_le_sqrt.mpr (by linarith [sq_nonneg t])
        nlinarith [sq_nonneg t])
      (Set.mem_univ b) (Set.mem_univ a)
  refine ⟨fun x ↦ (hgradAt x).differentiableAt, hgrad, fun x y ↦ ?_, fun x ↦ ?_⟩
  · rw [hgrad x, hgrad y, ← sub_smul, hnorm_mul]
    have hx : ∀ z : PrimalSpace 1, z = (z 0) • err3E0 := fun z ↦ by
      ext i; fin_cases i; simp [err3E0]
    have hxy : ‖x - y‖ = |x 0 - y 0| := by conv_lhs => rw [hx x, hx y, ← sub_smul, hnorm_mul]
    exact hxy ▸ hdlip (x 0) (y 0)
  · rw [hgrad x, hnorm_mul]; dsimp [err3D]
    rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity)),
      div_le_one (Real.sqrt_pos.mpr (by positivity)), ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith)

/-- **Negative-`F*` counterexample** (`sections/algorithm.tex:109-151`, Lemma 3.1): the literal
`\label{Eq: convergence rate of polyak}` expression omits `- 𝓛*` in `(𝓛_{ρ, μ}(w⁰) + 1)`.
On a 1D smooth convex unconstrained problem with `F* = -100 < -1` and `w⁰ = (1, 1)` where
`𝓛(w⁰) + 1 < 0`, every standing and schedule assumption holds while the literal RHS is
`C_O K^{-2/3}` and the LHS residual expectation is `Ω(K^{-1/3})`. -/
theorem exists_lemma31_negative_F_star_counterexample :
    ∃ (f : PrimalSpace 1 → ℝ) (tf : PrimalSpace 1 → Bool → ℝ)
      (c : PrimalSpace 1 → ConstraintSpace 1) (h : PrimalSpace 1 → EReal)
      (g : PrimalSpace 1 → ℝ) (L_f L_c C G σ l τ ρ₀ μ₀ γ α₀ β : ℝ)
      (ξ : ℕ → Unit → Bool) (w₀ : JointSpace 1),
      let P : Measure Unit := Measure.dirac ()
      let ν : Measure Bool := Measure.dirac true
      HasBoundedSmoothComponents f c h g L_f L_c C G ∧
      IsUnbiasedBoundedVarOracle ν tf f σ ∧ IsMeanSquaredSmoothOracle ν tf L_f ∧
      IsIIDSampleSeq P ν ξ ∧ w₀.fst = w₀.snd ∧ h w₀.fst ≠ ⊤ ∧
      0 < l ∧ l ≤ τ ∧ τ ≤ 2 * l ∧ 2 * l < 1 ∧
      0 < ρ₀ ∧ 0 < μ₀ ∧ 4 * ρ₀ * μ₀ ≤ 1 ∧ 4 * L_f * μ₀ ≤ 1 ∧
      1 ≤ γ ∧ 8 * L_f ^ 2 ≤ γ ∧ α₀ = 2 * γ / max L_f (tildeL ρ₀ L_f G C L_c) ∧
      0 < β ∧ β ≤ 1 ∧
      (∀ K : ℕ, 1 ≤ K →
        let ρ := fun _ : ℕ ↦ polyakRho ρ₀ l K
        let μ := fun _ : ℕ ↦ polyakMu ρ₀ L_f G C L_c μ₀ τ K
        let α := fun _ : ℕ ↦ polyakAlpha α₀ μ₀ τ K
        HasMonotoneStepBounds ρ μ ρ₀ L_f G C L_c β ∧
        HasPolyakCoupling ρ μ α ρ₀ L_f G C L_c) ∧
      ∀ C_O > 0, ∃ K₀ ≥ 1, ∀ K ≥ K₀,
        let ρ := fun _ : ℕ ↦ polyakRho ρ₀ l K
        let μ := fun _ : ℕ ↦ polyakMu ρ₀ L_f G C L_c μ₀ τ K
        let α := fun _ : ℕ ↦ polyakAlpha α₀ μ₀ τ K
        let w := mosspPIter tf c h g ρ μ α β w₀ ξ; let P_K := randomizedOutputMeasure P K
        C_O * max ((K : ℝ) ^ (τ - 1) * (potentialVal f c h g (ρ 0) (μ 0) w₀ + 1))
            (max ((K : ℝ) ^ (τ - 1) * ∫ ω, ‖mosspPError f tf c h g ρ μ α β w₀ ξ 0 ω‖ ^ 2 ∂P)
              ((K : ℝ) ^ (-τ))) <
          max (∫ p, ‖mosspPResidual f tf c h g ρ μ α β w₀ ξ p.2.val p.1‖ ^ 2 ∂P_K)
            (∫ p, ‖(w (p.2.val + 1) p.1).fst -
                proxOp (μ 0) (realToEReal g) (w p.2.val p.1).snd‖ ^ 2 ∂P_K) := by
  let c : PrimalSpace 1 → ConstraintSpace 1 := fun _ ↦ 0; let h : PrimalSpace 1 → EReal := fun _ ↦ 0
  let g : PrimalSpace 1 → ℝ := fun _ ↦ 0; let tf : PrimalSpace 1 → Bool → ℝ := fun x _ ↦ err3F x
  let ξ : ℕ → Unit → Bool := fun _ _ ↦ true; let w₀ : JointSpace 1 := mkJoint err3E0 err3E0
  let l : ℝ := 1 / 3; let τ : ℝ := 2 / 3; let ρ₀ : ℝ := 1; let μ₀ : ℝ := 1 / 16; let γ : ℝ := 8
  let α₀ : ℝ := 2 * γ / max 1 (tildeL ρ₀ 1 1 1 0)
  let P : Measure Unit := Measure.dirac (); let ν : Measure Bool := Measure.dirac true
  obtain ⟨hf_diff, hf_grad, hf_lip, hf_bd⟩ := err3F_grad_props
  have hg_eq : realToEReal g = h := funext fun x ↦ realToEReal_apply g x
  have hzero_prop : TauCeti.IsProper h := TauCeti.isProper_coe (fun _ ↦ 0)
  have hzero_lsc : LowerSemicontinuous h := continuous_const.lowerSemicontinuous
  have hzero_conv : Convex ℝ (VariationalAnalysis.epigraph h) := by
    rintro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ a b ha hb _
    rw [VariationalAnalysis.mem_epigraph_iff] at hx₁ hx₂ ⊢
    change ((0 : ℝ) : EReal) ≤ (r₁ : EReal) at hx₁; change ((0 : ℝ) : EReal) ≤ (r₂ : EReal) at hx₂
    rw [EReal.coe_le_coe_iff] at hx₁ hx₂
    change ((0 : ℝ) : EReal) ≤ ((a * r₁ + b * r₂ : ℝ) : EReal)
    rw [EReal.coe_le_coe_iff]; nlinarith
  have hzero_sub : ∀ x v : PrimalSpace 1, v ∈ generalSubdiff h x → v = 0 := fun x v hv ↦ by
    rw [generalSubdiff_eq_subdifferential_of_convex hzero_conv x,
      TauCeti.mem_subdifferential_iff] at hv
    have hv_le := hv.2.2 (x + v)
    simp only [h, add_sub_cancel_left, innerₗ_apply_apply, zero_add] at hv_le
    change ((⟪v, v⟫ : ℝ) : EReal) ≤ ((0 : ℝ) : EReal) at hv_le
    rw [EReal.coe_le_coe_iff, real_inner_self_eq_norm_sq] at hv_le
    exact norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg v]) (norm_nonneg v))
  have hc_adj : ∀ x : PrimalSpace 1, constraintAdjoint c x = 0 := fun x ↦ by
    rw [constraintAdjoint_def, fderiv_const_apply (0 : ConstraintSpace 1), map_zero]
  have hprimal_inf : sInf (Set.range (primalObj err3F h g)) = ((-100 : ℝ) : EReal) := by
    have h0 : primalObj err3F h g 0 = ((-100 : ℝ) : EReal) := by
      simp only [primalObj_apply, h, g, sub_zero, add_zero, EReal.coe_eq_coe_iff]
      dsimp [err3F]; norm_num
    refine le_antisymm (sInf_le ⟨0, h0⟩) (le_sInf ?_)
    rintro _ ⟨x, rfl⟩
    simp only [primalObj_apply, h, g, sub_zero, add_zero, EReal.coe_le_coe_iff]
    have h1 := Real.one_le_sqrt.mpr (by linarith [sq_nonneg (x 0)] : 1 ≤ (x 0) ^ 2 + 1)
    dsimp [err3F]; linarith
  have hAss : HasBoundedSmoothComponents err3F c h g 1 0 1 1 :=
    { proper_h := hzero_prop, lsc_h := hzero_lsc, convex_h := hzero_conv
      convex_g := convexOn_const 0 convex_univ
      feasible_nonempty := ⟨0, mem_feasibleSet_iff.mpr rfl⟩
      primal_bddBelow := hprimal_inf ▸ EReal.coe_ne_bot (-100)
      nonneg_Lf := zero_le_one, nonneg_Lc := le_rfl, pos_C := zero_lt_one, pos_G := zero_lt_one
      diff_f := hf_diff, lip_grad_f := hf_lip, diff_c := differentiable_const 0
      lip_adj_c := fun x y ↦ by simp [hc_adj x, hc_adj y], bound_grad_f := hf_bd
      bound_subdiff_h := fun x vh hvh ↦ by rw [hzero_sub x vh hvh]; norm_num
      bound_subdiff_g := fun x vg hvg ↦ by rw [hg_eq] at hvg; rw [hzero_sub x vg hvg]; norm_num
      bound_adj_c := fun x ↦ by simp [hc_adj x]
      bound_c := fun x ↦ by have hc0 : c x = 0 := rfl; rw [hc0, norm_zero]; norm_num }
  have hgrad_cont : Continuous (fun x : PrimalSpace 1 ↦ ∇ err3F x) :=
    (LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
      exact (hf_lip x y).trans_eq (one_mul _)).continuous
  have horacle : IsUnbiasedBoundedVarOracle ν tf err3F 1 :=
    { pos_sigma := zero_lt_one, measurable_grad := (hgrad_cont.comp continuous_fst).measurable
      memLp_grad := fun x ↦ memLp_const (∇ err3F x)
      unbiased := fun x ↦ by simp [ν, tf], var_le := fun x ↦ by simp [ν, tf] }
  have hmss : IsMeanSquaredSmoothOracle ν tf 1 :=
    { nonneg_Lf := zero_le_one, ae_diff := Filter.Eventually.of_forall fun _ ↦ hf_diff
      integrable_diff_sq := fun _ _ ↦ by dsimp [tf]; exact integrable_const _
      mean_sq_lip := fun x y ↦ by
        simp only [ν, tf, integral_dirac, one_pow, one_mul]
        exact sq_le_sq' (by linarith [norm_nonneg (∇ err3F x - ∇ err3F y), norm_nonneg (x - y)])
          ((hf_lip x y).trans_eq (one_mul _)) }
  have hiid : IsIIDSampleSeq P ν ξ :=
    { indep := by
        rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro t S _
        by_cases hall : ∀ i ∈ t, true ∈ S i
        · have hinter : (⋂ i ∈ t, (ξ i) ⁻¹' S i) = Set.univ := Set.eq_univ_iff_forall.mpr fun _ ↦
            Set.mem_iInter.mpr fun i ↦ Set.mem_iInter.mpr fun hi ↦ hall i hi
          rw [hinter, Finset.prod_eq_one fun i hi ↦ by
            have : (ξ i) ⁻¹' S i = Set.univ := by ext _; simp [ξ, hall i hi]
            rw [this]; simp [P]]; simp [P]
        · push Not at hall; obtain ⟨i₀, hi₀, hnot⟩ := hall
          have hsub : (ξ i₀) ⁻¹' S i₀ = ∅ := by ext _; simp [ξ, hnot]
          have hinter : (⋂ i ∈ t, (ξ i) ⁻¹' S i) = ∅ := Set.eq_empty_of_subset_empty fun _ hω ↦
            hsub ▸ (Set.mem_iInter.mp (Set.mem_iInter.mp hω i₀) hi₀)
          rw [hinter, Finset.prod_eq_zero hi₀ (by rw [hsub, measure_empty]), measure_empty]
      measurable := fun _ ↦ measurable_const
      map_eq := fun _ ↦ by
        change Measure.map (fun _ ↦ true) P = ν; rw [Measure.map_const]; simp [P, ν] }
  have hM_eq : max (1 : ℝ) (tildeL ρ₀ 1 1 1 0) = 2 := by rw [tildeL_def]; dsimp [ρ₀]; norm_num
  have hα₀_val : α₀ = 8 := by dsimp [α₀]; rw [hM_eq]; dsimp [γ]; norm_num
  have hsched : ∀ K : ℕ, 1 ≤ K →
      HasMonotoneStepBounds (fun _ ↦ polyakRho ρ₀ l K) (fun _ ↦ polyakMu ρ₀ 1 1 1 0 μ₀ τ K)
        ρ₀ 1 1 1 0 1 ∧
      HasPolyakCoupling (fun _ ↦ polyakRho ρ₀ l K) (fun _ ↦ polyakMu ρ₀ 1 1 1 0 μ₀ τ K)
        (fun _ ↦ polyakAlpha α₀ μ₀ τ K) ρ₀ 1 1 1 0 := fun K hK ↦ by
    have hK_pos : 0 < K := Nat.pos_of_ne_zero (Nat.ne_zero_of_lt hK)
    have hKt : (1 : ℝ) ≤ (K : ℝ) ^ τ :=
      Real.one_le_rpow (Nat.one_le_cast.mpr hK_pos) (by norm_num [τ])
    refine ⟨hasMonotoneStepBounds_polyakSchedule hAss hK_pos (by norm_num [l])
        (by norm_num [l, τ]) (by norm_num [ρ₀]) (by norm_num [μ₀]) (by norm_num [ρ₀, μ₀])
        zero_lt_one le_rfl,
      hasPolyakCoupling_polyakSchedule hAss hK_pos (by norm_num [l, τ]) (by norm_num [ρ₀])
        (by norm_num [μ₀]) (by norm_num [ρ₀, μ₀]) (by norm_num [γ]) (by norm_num [γ]) rfl ?_⟩
    rw [hα₀_val]; calc (8 : ℝ) * μ₀ = 1 / 2 := by dsimp [μ₀]; norm_num
      _ < 1 := by norm_num
      _ ≤ (K : ℝ) ^ τ := hKt
  refine ⟨err3F, tf, c, h, g, 1, 0, 1, 1, 1, l, τ, ρ₀, μ₀, γ, α₀, 1, ξ, w₀, hAss, horacle, hmss,
    hiid, by simp [w₀], by simp [h], by norm_num [l], by norm_num [l, τ], by norm_num [l, τ],
    by norm_num [l], by norm_num [ρ₀], by norm_num [μ₀], by norm_num [ρ₀, μ₀], by norm_num [μ₀],
    by norm_num [γ], by norm_num [γ], rfl, zero_lt_one, le_rfl, hsched, ?_⟩
  intro C_O _
  have hprox0 : ∀ r > 0, ∀ z : PrimalSpace 1, proxOp r h z = z := fun r hr z ↦ by
    rw [proxOp_def, TauCeti.proximalMap_eq_self_iff_forall_le hzero_prop hzero_conv hzero_lsc
      (Real.toNNReal_pos.mpr hr) z]; exact fun _ ↦ le_rfl
  refine ⟨Nat.ceil ((10 * C_O + 1) ^ 3) + 3, by omega, fun K hK ↦ ?_⟩
  have hK3 : 3 ≤ K := by omega
  have hK_pos_nat : 0 < K := by omega
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK_pos_nat
  have hK_one : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr hK_pos_nat
  let ρ := fun _ : ℕ ↦ polyakRho ρ₀ l K; let μ := fun _ : ℕ ↦ polyakMu ρ₀ 1 1 1 0 μ₀ τ K
  let α := fun _ : ℕ ↦ polyakAlpha α₀ μ₀ τ K; set μVal := μ 0; set αVal := α 0
  have hμ_eq : μVal = (32 * (K : ℝ) ^ τ)⁻¹ := by
    dsimp [μVal, μ]; rw [polyakMu_def, hM_eq]; dsimp [μ₀]; ring_nf
  have hμ_pos := (hsched K (by omega)).1.pos_mu 0
  have hα_pos := (hsched K (by omega)).2.pos_alpha 0
  have hα_lt1 := (hsched K (by omega)).2.alpha_lt_one 0
  have hstep : ∀ k : ℕ, (mosspPIter tf c h g ρ μ α 1 w₀ ξ k ()).snd =
      (mosspPIter tf c h g ρ μ α 1 w₀ ξ k ()).fst ∧
      (mosspPIter tf c h g ρ μ α 1 w₀ ξ (k + 1) ()).fst =
        (mosspPIter tf c h g ρ μ α 1 w₀ ξ k ()).fst -
          μVal • polyakMomentum tf c h g ρ μ α 1 w₀ ξ k () ∧
      ‖polyakMomentum tf c h g ρ μ α 1 w₀ ξ k ()‖ ≤ 1 := fun k ↦ by
    induction k with
    | zero =>
        have hxs : (mosspPIter tf c h g ρ μ α 1 w₀ ξ 0 ()).snd =
            (mosspPIter tf c h g ρ μ α 1 w₀ ξ 0 ()).fst := by simp [mosspPIter_zero, w₀]
        have hx1 : (mosspPIter tf c h g ρ μ α 1 w₀ ξ 1 ()).fst =
            (mosspPIter tf c h g ρ μ α 1 w₀ ξ 0 ()).fst -
              μVal • polyakMomentum tf c h g ρ μ α 1 w₀ ξ 0 () := by
          rw [mosspPIter_succ, mosspJointStep_fst, mosspStepX_apply, hprox0 μVal hμ_pos,
            polyakPenaltyEst_def, hc_adj, hxs]; simp [μVal]
        exact ⟨hxs, hx1, by rw [polyakMomentum_zero]; exact hf_bd _⟩
    | succ k ih =>
        have hz1 : (mosspPIter tf c h g ρ μ α 1 w₀ ξ (k + 1) ()).snd =
            (mosspPIter tf c h g ρ μ α 1 w₀ ξ (k + 1) ()).fst := by
          rw [mosspPIter_succ, mosspJointStep_snd, mosspJointStep_fst, mosspStepZ_apply,
            hg_eq, hprox0 μVal hμ_pos]; simp
        have hx2 : (mosspPIter tf c h g ρ μ α 1 w₀ ξ (k + 2) ()).fst =
            (mosspPIter tf c h g ρ μ α 1 w₀ ξ (k + 1) ()).fst -
              μVal • polyakMomentum tf c h g ρ μ α 1 w₀ ξ (k + 1) () := by
          rw [mosspPIter_succ, mosspJointStep_fst, mosspStepX_apply,
            show μ (k + 1) = μVal from rfl, hprox0 μVal hμ_pos,
            polyakPenaltyEst_def, hc_adj, hz1]; simp [μVal]
        have hs1 : ‖polyakMomentum tf c h g ρ μ α 1 w₀ ξ (k + 1) ()‖ ≤ 1 := by
          rw [polyakMomentum_succ]
          have htri := norm_add_le ((1 - αVal) • polyakMomentum tf c h g ρ μ α 1 w₀ ξ k ())
            (αVal • ∇ (fun y ↦ tf y (ξ (k + 1) ()))
              (mosspPIter tf c h g ρ μ α 1 w₀ ξ (k + 1) ()).fst)
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_pos.mpr hα_lt1).le,
            Real.norm_of_nonneg hα_pos.le] at htri
          have hg1 : ‖∇ (fun y ↦ tf y (ξ (k + 1) ()))
              (mosspPIter tf c h g ρ μ α 1 w₀ ξ (k + 1) ()).fst‖ ≤ 1 := hf_bd _
          nlinarith [ih.2.2, hα_pos.le, hα_lt1.le]
        exact ⟨hz1, hx2, hs1⟩
  have hx_drift : ∀ k : ℕ, 1 - (k : ℝ) * μVal ≤
      (mosspPIter tf c h g ρ μ α 1 w₀ ξ k ()).fst 0 := fun k ↦ by
    induction k with
    | zero => simp [mosspPIter_zero, w₀, err3E0]
    | succ k ih =>
        rw [(hstep k).2.1, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        have hbd : (polyakMomentum tf c h g ρ μ α 1 w₀ ξ k ()) 0 ≤ 1 := (le_abs_self _).trans
          ((PiLp.norm_apply_le _ 0).trans (hstep k).2.2)
        have hmul := mul_le_of_le_one_right hμ_pos.le hbd
        push_cast; linarith
  have hQ_grad : ∀ x, ∇ (quadPenalty err3F c (ρ 0)) x = ∇ err3F x := fun x ↦ by
    rw [gradient_quadPenalty hAss.diff_f hAss.diff_c (ρ 0) x, hc_adj x]; simp [c]
  have hu_eq : ∀ k : ℕ, mosspPResidual err3F tf c h g ρ μ α 1 w₀ ξ k () =
      ∇ err3F (mosspPIter tf c h g ρ μ α 1 w₀ ξ (k + 1) ()).fst := fun k ↦ by
    rw [mosspPResidual_def, mosspUnifiedResidual_def, hQ_grad, hg_eq, hprox0 μVal hμ_pos,
      polyakPenaltyEst_def, hc_adj, (hstep k).1, (hstep k).2.1]
    simp only [zero_apply, smul_zero, add_zero, sub_sub_cancel, smul_smul, μVal]
    rw [inv_mul_cancel₀ hμ_pos.ne', one_smul]; abel
  have he0_zero : ∫ ω, ‖mosspPError err3F tf c h g ρ μ α 1 w₀ ξ 0 ω‖ ^ 2 ∂P = 0 := by
    simp only [P, integral_dirac, mosspPError_def, polyakPenaltyEst_def, hc_adj,
      polyakMomentum_zero, mosspPIter_zero, hQ_grad]; simp [tf]
  have hpot0 : potentialVal err3F c h g (ρ 0) (μ 0) w₀ + 1 < 0 := by
    have hm0 : moreauEnv μVal (realToEReal g) w₀.snd = 0 := by
      rw [hg_eq]
      have heq := moreauEnv_eq_toReal_add_div_of_convex
        hzero_prop hzero_lsc hzero_conv hμ_pos w₀.snd
      rw [hprox0 μVal hμ_pos, sub_self, norm_zero] at heq; simpa [h] using heq
    rw [potentialVal_def, quadPenalty_apply, show (h w₀.fst).toReal = 0 by simp [h],
      show c w₀.fst = 0 from rfl, show w₀.fst - w₀.snd = 0 by simp [w₀], hm0]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero, zero_div, sub_zero, err3F, w₀, mkJoint_fst, show err3E0 0 = 1 by simp [err3E0]]
    have hsq2 : Real.sqrt (1 ^ 2 + 1) < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have hrhs_eq : C_O * max ((K : ℝ) ^ (τ - 1) * (potentialVal err3F c h g (ρ 0) (μ 0) w₀ + 1))
      (max ((K : ℝ) ^ (τ - 1) * ∫ ω, ‖mosspPError err3F tf c h g ρ μ α 1 w₀ ξ 0 ω‖ ^ 2 ∂P)
        ((K : ℝ) ^ (-τ))) = C_O * (K : ℝ) ^ (-τ) := by
    rw [he0_zero, mul_zero]
    have h1 : (K : ℝ) ^ (τ - 1) * (potentialVal err3F c h g (ρ 0) (μ 0) w₀ + 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hpot0.le
    have h2 : 0 ≤ (K : ℝ) ^ (-τ) := by positivity
    rw [max_eq_right h2, max_eq_right (h1.trans h2)]
  let N : ℕ := Nat.floor ((K : ℝ) ^ τ)
  have h2ltKτ : (2 : ℝ) < (K : ℝ) ^ τ := by
    have hr1 := Real.rpow_lt_rpow (by norm_num) (by norm_num : (8 : ℝ) < 9)
      (by norm_num : (0 : ℝ) < 1 / 3)
    have h2eq : (8 : ℝ) ^ (1 / 3 : ℝ) = 2 := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]; norm_num
    have h3eq : (9 : ℝ) ^ (1 / 3 : ℝ) = (3 : ℝ) ^ τ := by
      rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]; norm_num [τ]
    have h3leK : (3 : ℝ) ^ τ ≤ (K : ℝ) ^ τ :=
      Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hK3) (by norm_num [τ])
    linarith
  have hN_ge : (1 / 2 : ℝ) * (K : ℝ) ^ τ ≤ (N : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((K : ℝ) ^ τ); dsimp [N]; linarith
  have hN_le_K : N ≤ K := Nat.cast_le.mp ((Nat.floor_le (by positivity)).trans
    ((Real.rpow_le_rpow_of_exponent_le hK_one (by norm_num [τ] : τ ≤ 1)).trans_eq
      (Real.rpow_one _)))
  have hu_lb : ∀ k < N, (1 / 5 : ℝ) ≤
      ‖mosspPResidual err3F tf c h g ρ μ α 1 w₀ ξ k ()‖ ^ 2 := fun k hk ↦ by
    have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (K : ℝ) ^ τ :=
      (Nat.cast_le.mpr hk).trans (Nat.floor_le (by positivity))
    have hstep_le : ((k + 1 : ℕ) : ℝ) * μVal ≤ 1 / 32 := by
      rw [hμ_eq]; exact (mul_le_mul_of_nonneg_right hk1 (by positivity)).trans_eq (by field_simp)
    have hx_ge : (1 / 2 : ℝ) ≤ (mosspPIter tf c h g ρ μ α 1 w₀ ξ (k + 1) ()).fst 0 := by
      linarith [hx_drift (k + 1)]
    rw [hu_eq k, hf_grad, norm_smul, Real.norm_eq_abs, show ‖err3E0‖ = 1 by simp [err3E0], mul_one,
      sq_abs]
    set t := (mosspPIter tf c h g ρ μ α 1 w₀ ξ (k + 1) ()).fst 0
    have hsq : err3D t ^ 2 = t ^ 2 / (t ^ 2 + 1) := by
      dsimp [err3D]; rw [div_pow, Real.sq_sqrt (by positivity)]
    rw [hsq, le_div_iff₀ (by positivity)]; nlinarith
  have hIntU : ∀ k < K, Integrable
      (fun ω ↦ ‖mosspPResidual err3F tf c h g ρ μ α 1 w₀ ξ k ω‖ ^ 2) P :=
    fun _ _ ↦ Integrable.of_finite
  have hsum_lb : (1 / 10 : ℝ) * (K : ℝ) ^ (-(1 / 3 : ℝ)) ≤
      ∫ p, ‖mosspPResidual err3F tf c h g ρ μ α 1 w₀ ξ p.2.val p.1‖ ^ 2
        ∂(randomizedOutputMeasure P K) := by
    rw [integral_randomizedOutputMeasure hK_pos_nat hIntU]
    simp only [P, integral_dirac]
    have hsub : (N : ℝ) * (1 / 5) ≤
        ∑ k ∈ Finset.range K, ‖mosspPResidual err3F tf c h g ρ μ α 1 w₀ ξ k ()‖ ^ 2 := by
      rw [← nsmul_eq_mul, ← Finset.card_range N, ← Finset.sum_const]
      exact (Finset.sum_le_sum fun k hk ↦ hu_lb k (Finset.mem_range.mp hk)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN_le_K)
          (fun _ _ _ ↦ sq_nonneg _))
    have hmul := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right hN_ge (by norm_num)).trans hsub) (by positivity : 0 ≤ (K : ℝ)⁻¹)
    have hexp : (K : ℝ)⁻¹ * ((1 / 2 : ℝ) * (K : ℝ) ^ τ * (1 / 5)) =
        (1 / 10 : ℝ) * (K : ℝ) ^ (-(1 / 3 : ℝ)) := by
      have hk1 : (K : ℝ) ^ (-(1 / 3 : ℝ)) = (K : ℝ)⁻¹ * (K : ℝ) ^ τ := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hK_pos]; norm_num [τ]
      rw [hk1]; ring
    linarith
  have hK13_gt : 10 * C_O < (K : ℝ) ^ (1 / 3 : ℝ) := by
    have hpow : (10 * C_O + 1) ^ 3 ≤ (K : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
    have hr := Real.rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ 1 / 3)
    have hl : ((10 * C_O + 1) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) = 10 * C_O + 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    rw [hl] at hr; linarith
  have hstrict : C_O * (K : ℝ) ^ (-τ) < (1 / 10 : ℝ) * (K : ℝ) ^ (-(1 / 3 : ℝ)) := by
    rw [show (K : ℝ) ^ (-(1 / 3 : ℝ)) = (K : ℝ) ^ (1 / 3 : ℝ) * (K : ℝ) ^ (-τ) by
      rw [← Real.rpow_add hK_pos]; norm_num [τ]]
    linarith [mul_lt_mul_of_pos_right hK13_gt (Real.rpow_pos_of_pos hK_pos (-τ))]
  dsimp only; rw [hrhs_eq]
  exact (hstrict.trans_le hsum_lb).trans_le (le_max_left _ _)

end Lemma31AndCounterexample

/-! ### 3. Shared Rate and Complexity Helpers -/

section RateHelpers

variable {n m : ℕ} {f : PrimalSpace n → ℝ} {c : PrimalSpace n → ConstraintSpace m}
  {h : PrimalSpace n → EReal} {g : PrimalSpace n → ℝ} {L_f L_c C G : ℝ}

private lemma potential_init_excess_le
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    {ρ₀ μ₀ l τ : ℝ} (hρ₀ : 0 < ρ₀) (hμ₀ : 0 < μ₀) (hτ : 0 ≤ τ)
    {K : ℕ} (hK : 1 ≤ K) (x₀ : PrimalSpace n) (hx₀ : h x₀ ≠ ⊤) :
    potentialVal f c h g (polyakRho ρ₀ l K) (polyakMu ρ₀ L_f G C L_c μ₀ τ K) (mkJoint x₀ x₀) -
      potentialLowerBound f h g G (polyakMu ρ₀ L_f G C L_c μ₀ τ K) + 1 ≤
      ((primalObj f h g x₀).toReal - primalInf f h g) + (polyakRho ρ₀ l K) / 2 * ‖c x₀‖ ^ 2 +
        G ^ 2 * (μ₀ / max L_f (tildeL ρ₀ L_f G C L_c)) + 1 := by
  have hM_pos := max_Lf_tildeL_pos hAss hρ₀
  set M := max L_f (tildeL ρ₀ L_f G C L_c)
  set μConst := polyakMu ρ₀ L_f G C L_c μ₀ τ K
  have hK_one : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr (by omega)
  have hμ_pos : 0 < μConst := by dsimp [μConst]; rw [polyakMu_def]; positivity
  have hμ_le : μConst ≤ μ₀ / M := by
    dsimp [μConst]; rw [polyakMu_def]
    exact div_le_div_of_nonneg_left hμ₀.le hM_pos
      (le_mul_of_one_le_left hM_pos.le (Real.one_le_rpow hK_one hτ))
  have hprimal : f x₀ + (h x₀).toReal - g x₀ = (primalObj f h g x₀).toReal := by
    have hcoe : h x₀ = ((h x₀).toReal : EReal) :=
      (EReal.coe_toReal hx₀ (hAss.proper_h.ne_bot x₀)).symm
    rw [primalObj_apply, hcoe, ← EReal.coe_add]; simp only [EReal.toReal_coe]; ring
  have hpot := potentialVal_w0_sub_lowerBound_le hAss hμ_pos x₀
    (ρ := polyakRho ρ₀ l K) (μBar := μConst)
  rw [hprimal] at hpot
  linarith [show G ^ 2 * (μConst + μConst) / 2 ≤ G ^ 2 * (μ₀ / M) by nlinarith]

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {P : Measure Ω} {ν : Measure Ξ} [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
  {tf : PrimalSpace n → Ξ → ℝ} {σ : ℝ}

private lemma expected_norm_c_sq_le_inv_delta_sq_mul
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    (horacle : IsUnbiasedBoundedVarOracle ν tf f σ)
    {ξ : ℕ → Ω → Ξ} (hiid : IsIIDSampleSeq P ν ξ)
    {ρ μ α : ℕ → ℝ} (hμ : ∀ j, 0 < μ j) (β : ℝ) (w₀ : JointSpace n) {K : ℕ} (hK : 0 < K)
    {δ : ℝ} (hns : IsNonsingularAlongIterates P c
      (fun k ω ↦ (mosspPIter tf c h g ρ μ α β w₀ ξ k ω).fst) δ) :
    ∫ p, ‖c (mosspPIter tf c h g ρ μ α β w₀ ξ (p.2.val + 1) p.1).fst‖ ^ 2
        ∂(randomizedOutputMeasure P K) ≤
      (∫ p, ‖constraintAdjoint c (mosspPIter tf c h g ρ μ α β w₀ ξ (p.2.val + 1) p.1).fst
          (c (mosspPIter tf c h g ρ μ α β w₀ ξ (p.2.val + 1) p.1).fst)‖ ^ 2
          ∂(randomizedOutputMeasure P K)) / δ ^ 2 := by
  obtain ⟨hδ, hns_ae⟩ := (isNonsingularAlongIterates_def P c _ δ).mp hns
  have hIntC := integrable_randomizedOutputMeasure hK fun k _ ↦
    integrable_norm_mosspP_c_sq (ρ := ρ) (α := α) hAss horacle hiid hμ β w₀ k
  have hIntAdj := integrable_randomizedOutputMeasure hK fun k _ ↦
    integrable_norm_mosspP_constraintAdjoint_self_sq
      (ρ := ρ) (α := α) hAss horacle hiid hμ β w₀ k
  have hae : ∀ᵐ p ∂(randomizedOutputMeasure P K),
      ‖c (mosspPIter tf c h g ρ μ α β w₀ ξ (p.2.val + 1) p.1).fst‖ ^ 2 ≤
        ‖constraintAdjoint c (mosspPIter tf c h g ρ μ α β w₀ ξ (p.2.val + 1) p.1).fst
          (c (mosspPIter tf c h g ρ μ α β w₀ ξ (p.2.val + 1) p.1).fst)‖ ^ 2 / δ ^ 2 := by
    filter_upwards [ae_randomizedOutputMeasure fun k _ ↦ hns_ae (k + 1)] with p hp
    rw [le_div_iff₀ (sq_pos_of_pos hδ)]
    have hsq := sq_le_sq' (by
      linarith [mul_nonneg hδ.le
        (norm_nonneg (c (mosspPIter tf c h g ρ μ α β w₀ ξ (p.2.val + 1) p.1).fst)),
        norm_nonneg (constraintAdjoint c
          (mosspPIter tf c h g ρ μ α β w₀ ξ (p.2.val + 1) p.1).fst
          (c (mosspPIter tf c h g ρ μ α β w₀ ξ (p.2.val + 1) p.1).fst))]) hp
    rw [mul_pow] at hsq; linarith
  exact (integral_mono_ae hIntC (hIntAdj.div_const _) hae).trans_eq (integral_div _ _)

private lemma polyak_eps_common_witnesses
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    (horacle : IsUnbiasedBoundedVarOracle ν tf f σ)
    {ξ : ℕ → Ω → Ξ} (hiid : IsIIDSampleSeq P ν ξ)
    {ρ₀ β : ℝ} {ρ μ α : ℕ → ℝ} (hb : HasMonotoneStepBounds ρ μ ρ₀ L_f G C L_c β)
    (w₀ : JointSpace n) {K : ℕ} (hK : 0 < K) :
    IsProbabilityMeasure (randomizedOutputMeasure P K) ∧
      Integrable (fun p : Ω × Fin K ↦
        ‖randomizedStep (mosspPResidual f tf c h g ρ μ α β w₀ ξ) p‖ ^ 2)
        (randomizedOutputMeasure P K) ∧
      Integrable (fun p : Ω × Fin K ↦
        ‖randomizedOutput (fun k ω ↦ (mosspPIter tf c h g ρ μ α β w₀ ξ k ω).fst) p -
          randomizedStep (fun k ω ↦ proxOp (μ k) (realToEReal g)
            (mosspPIter tf c h g ρ μ α β w₀ ξ k ω).snd) p‖ ^ 2)
        (randomizedOutputMeasure P K) ∧
      ∀ᵐ p ∂(randomizedOutputMeasure P K),
        InKKTInclusionAt f c h g
          (randomizedOutput (fun k ω ↦ (mosspPIter tf c h g ρ μ α β w₀ ξ k ω).fst) p)
          (randomizedStep (fun k ω ↦ proxOp (μ k) (realToEReal g)
            (mosspPIter tf c h g ρ μ α β w₀ ξ k ω).snd) p)
          (randomizedStep (mosspPResidual f tf c h g ρ μ α β w₀ ξ) p)
          (randomizedStep (fun k ω ↦ ρ k • c
            (mosspPIter tf c h g ρ μ α β w₀ ξ (k + 1) ω).fst) p) := by
  simp only [randomizedStep_apply, randomizedOutput_apply]
  refine ⟨isProbabilityMeasure_randomizedOutputMeasure P hK,
    integrable_randomizedOutputMeasure hK (fun k _ ↦
      integrable_norm_mosspPResidual_sq hAss horacle hiid
        (hb.pos_rho0.trans_le (hb.rho0_le k)).le hb.pos_mu β w₀),
    integrable_randomizedOutputMeasure hK (fun k _ ↦
      integrable_norm_mosspP_prox_diff_sq hAss horacle hiid hb.pos_mu β w₀ k),
    ae_randomizedOutputMeasure (fun k _ ↦
      ae_mosspPResidual_inKKTInclusionAt hAss hb.pos_mu β w₀ ξ k)⟩

private lemma polyak_eps_stationary_of_bounds
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    (horacle : IsUnbiasedBoundedVarOracle ν tf f σ)
    {ξ : ℕ → Ω → Ξ} (hiid : IsIIDSampleSeq P ν ξ)
    {ρ₀ β ε : ℝ} {ρ μ α : ℕ → ℝ} (hb : HasMonotoneStepBounds ρ μ ρ₀ L_f G C L_c β)
    (hμ_const : ∀ k, μ k = μ 0) (w₀ : JointSpace n) {K : ℕ} (hK : 0 < K)
    (hcrit : max (∫ p, ‖mosspPResidual f tf c h g ρ μ α β w₀ ξ p.2.val p.1‖ ^ 2
          ∂(randomizedOutputMeasure P K))
        (∫ p, ‖(mosspPIter tf c h g ρ μ α β w₀ ξ (p.2.val + 1) p.1).fst -
            proxOp (μ 0) (realToEReal g)
              (mosspPIter tf c h g ρ μ α β w₀ ξ p.2.val p.1).snd‖ ^ 2
          ∂(randomizedOutputMeasure P K)) ≤ ε ^ 2)
    (hstat : ∫ p, ‖constraintAdjoint c (mosspPIter tf c h g ρ μ α β w₀ ξ (p.2.val + 1) p.1).fst
          (c (mosspPIter tf c h g ρ μ α β w₀ ξ (p.2.val + 1) p.1).fst)‖ ^ 2
        ∂(randomizedOutputMeasure P K) ≤ ε ^ 2) :
    IsStochasticEpsStationary (randomizedOutputMeasure P K) f c h g ε
      (randomizedOutput (fun k ω ↦ (mosspPIter tf c h g ρ μ α β w₀ ξ k ω).fst)) := by
  obtain ⟨hprob, hI1, hI2, hae⟩ := polyak_eps_common_witnesses hAss horacle hiid hb w₀ hK (α := α)
  rw [isStochasticEpsStationary_def]
  refine ⟨hprob, _, _, _, hI1, hI2, ?_, hae, ?_, ?_⟩
  · simp only [randomizedOutput_apply]
    exact integrable_randomizedOutputMeasure hK fun k _ ↦
      integrable_norm_mosspP_constraintAdjoint_self_sq (ρ := ρ) (α := α)
        hAss horacle hiid hb.pos_mu β w₀ k
  · simpa only [randomizedStep_apply, randomizedOutput_apply, hμ_const] using hcrit
  · simpa only [randomizedOutput_apply] using hstat

private lemma polyak_eps_kkt_of_bounds
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    (horacle : IsUnbiasedBoundedVarOracle ν tf f σ)
    {ξ : ℕ → Ω → Ξ} (hiid : IsIIDSampleSeq P ν ξ)
    {ρ₀ β ε : ℝ} {ρ μ α : ℕ → ℝ} (hb : HasMonotoneStepBounds ρ μ ρ₀ L_f G C L_c β)
    (hμ_const : ∀ k, μ k = μ 0) (w₀ : JointSpace n) {K : ℕ} (hK : 0 < K)
    (hcrit : max (∫ p, ‖mosspPResidual f tf c h g ρ μ α β w₀ ξ p.2.val p.1‖ ^ 2
          ∂(randomizedOutputMeasure P K))
        (∫ p, ‖(mosspPIter tf c h g ρ μ α β w₀ ξ (p.2.val + 1) p.1).fst -
            proxOp (μ 0) (realToEReal g)
              (mosspPIter tf c h g ρ μ α β w₀ ξ p.2.val p.1).snd‖ ^ 2
          ∂(randomizedOutputMeasure P K)) ≤ ε ^ 2)
    (hfeas : ∫ p, ‖c (mosspPIter tf c h g ρ μ α β w₀ ξ (p.2.val + 1) p.1).fst‖ ^ 2
        ∂(randomizedOutputMeasure P K) ≤ ε ^ 2) :
    IsStochasticEpsKKT (randomizedOutputMeasure P K) f c h g ε
      (randomizedOutput (fun k ω ↦ (mosspPIter tf c h g ρ μ α β w₀ ξ k ω).fst)) := by
  obtain ⟨hprob, hI1, hI2, hae⟩ := polyak_eps_common_witnesses hAss horacle hiid hb w₀ hK (α := α)
  rw [isStochasticEpsKKT_def]
  refine ⟨hprob, _, _, _, hI1, hI2, ?_, hae, ?_, ?_⟩
  · simp only [randomizedOutput_apply]
    exact integrable_randomizedOutputMeasure hK fun k _ ↦
      integrable_norm_mosspP_c_sq (ρ := ρ) (α := α) hAss horacle hiid hb.pos_mu β w₀ k
  · simpa only [randomizedStep_apply, randomizedOutput_apply, hμ_const] using hcrit
  · simpa only [randomizedOutput_apply] using hfeas

private lemma polyak_choose_schedule_of_rate
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    {l τ q p r ρ₀ μ₀ γ α₀ β C_max ε : ℝ}
    (hl : 0 < l) (hlτ : l ≤ τ) (hq : 0 < q) (hp : q⁻¹ = p) (hr : -(2 * p) = r)
    (hρ₀ : 0 < ρ₀) (hμ₀ : 0 < μ₀) (hρμ : 4 * ρ₀ * μ₀ ≤ 1)
    (hγ1 : 1 ≤ γ) (hγLf : 8 * L_f ^ 2 ≤ γ)
    (hα₀ : α₀ = 2 * γ / max L_f (tildeL ρ₀ L_f G C L_c))
    (hαμ : α₀ * μ₀ < 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hC : 0 < C_max) (hε : 0 < ε) :
    ∃ K : ℕ, 1 ≤ K ∧ 0 < K ∧
      HasMonotoneStepBounds (fun _ ↦ polyakRho ρ₀ l K)
        (fun _ ↦ polyakMu ρ₀ L_f G C L_c μ₀ τ K) ρ₀ L_f G C L_c β ∧
      HasPolyakCoupling (fun _ ↦ polyakRho ρ₀ l K)
        (fun _ ↦ polyakMu ρ₀ L_f G C L_c μ₀ τ K) (fun _ ↦ polyakAlpha α₀ μ₀ τ K)
        ρ₀ L_f G C L_c ∧
      C_max * (K : ℝ) ^ (-q) ≤ ε ^ 2 ∧
      (polyakOracleCalls K : ℝ) ≤ C_max ^ p * ε ^ r + 1 ∧
      (ε ≤ 1 → (polyakOracleCalls K : ℝ) ≤ (C_max ^ p + 1) * ε ^ r) := by
  set K := max 1 (Nat.ceil (C_max ^ q⁻¹ * ε ^ (-(2 * q⁻¹))))
  have h1K : 1 ≤ K := le_max_left _ _
  have hK_pos_nat : 0 < K := Nat.pos_of_ne_zero (Nat.ne_zero_of_lt h1K)
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK_pos_nat
  have hK_one : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr hK_pos_nat
  have hB_pos : 0 < C_max ^ q⁻¹ * ε ^ (-(2 * q⁻¹)) := by positivity
  have hK_ge : C_max ^ q⁻¹ * ε ^ (-(2 * q⁻¹)) ≤ (K : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have hKq : C_max * ε ^ (-2 : ℝ) ≤ (K : ℝ) ^ q := by
    have hpow := Real.rpow_le_rpow hB_pos.le hK_ge hq.le
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hC.le,
      ← Real.rpow_mul hε.le, inv_mul_cancel₀ hq.ne', Real.rpow_one,
      show -(2 * q⁻¹) * q = (-2 : ℝ) by field_simp] at hpow
    exact hpow
  have hrate : C_max * (K : ℝ) ^ (-q) ≤ ε ^ 2 := by
    rw [Real.rpow_neg hK_pos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hK_pos q)]
    have hε2 : (ε ^ (-2 : ℝ))⁻¹ = ε ^ 2 := by
      rw [Real.rpow_neg hε.le, inv_inv, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
    calc C_max = (C_max * ε ^ (-2 : ℝ)) * ε ^ 2 := by
          rw [mul_assoc, show ε ^ (-2 : ℝ) * ε ^ 2 = 1 by
            rw [← hε2, mul_inv_cancel₀ (by positivity)], mul_one]
      _ ≤ (K : ℝ) ^ q * ε ^ 2 := mul_le_mul_of_nonneg_right hKq (sq_nonneg ε)
      _ = ε ^ 2 * (K : ℝ) ^ q := mul_comm _ _
  have hK_ub : (K : ℝ) ≤ C_max ^ q⁻¹ * ε ^ (-(2 * q⁻¹)) + 1 := by
    by_cases hle1 : C_max ^ q⁻¹ * ε ^ (-(2 * q⁻¹)) ≤ 1
    · have hc : Nat.ceil (C_max ^ q⁻¹ * ε ^ (-(2 * q⁻¹))) ≤ 1 :=
        Nat.ceil_le.mpr (by exact_mod_cast hle1)
      have hK1 : K = 1 := by omega
      rw [hK1]; norm_num; exact hB_pos.le
    · have hc1 : 1 ≤ Nat.ceil (C_max ^ q⁻¹ * ε ^ (-(2 * q⁻¹))) :=
        Nat.one_le_cast.mp ((lt_of_not_ge hle1).le.trans (Nat.le_ceil _))
      have hKeq : K = Nat.ceil (C_max ^ q⁻¹ * ε ^ (-(2 * q⁻¹))) := max_eq_right hc1
      rw [hKeq]; exact (Nat.ceil_lt_add_one hB_pos.le).le
  have hK_ub1 : ε ≤ 1 → (K : ℝ) ≤ (C_max ^ q⁻¹ + 1) * ε ^ (-(2 * q⁻¹)) := fun hε1 ↦ by
    have h1le : 1 ≤ ε ^ (-(2 * q⁻¹)) := by
      rw [Real.rpow_neg hε.le]
      exact one_le_inv_iff₀.mpr
        ⟨Real.rpow_pos_of_pos hε _, Real.rpow_le_one hε.le hε1 (by positivity)⟩
    linarith
  have hKt_ge1 := Real.one_le_rpow hK_one (lt_of_lt_of_le hl hlτ).le
  exact ⟨K, h1K, hK_pos_nat,
    hasMonotoneStepBounds_polyakSchedule hAss hK_pos_nat hl hlτ hρ₀ hμ₀ hρμ hβ0 hβ1,
    hasPolyakCoupling_polyakSchedule hAss hK_pos_nat hlτ hρ₀ hμ₀ hρμ hγ1 hγLf hα₀
      (lt_of_lt_of_le hαμ hKt_ge1),
    hrate, by simpa [polyakOracleCalls_eq, ← hr, ← hp] using hK_ub,
    fun hε1 ↦ by simpa [polyakOracleCalls_eq, ← hr, ← hp] using hK_ub1 hε1⟩

private lemma polyak_rate_of_excess
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    (horacle : IsUnbiasedBoundedVarOracle ν tf f σ)
    {ξ : ℕ → Ω → Ξ} (hiid : IsIIDSampleSeq P ν ξ)
    {l τ r ρ₀ μ₀ γ α₀ β P₀ : ℝ}
    (hl : 0 < l) (hτ_eq : τ = 2 * l) (hr0 : 0 ≤ r) (hrτ : r + τ - 1 ≤ -τ)
    (hρ₀ : 0 < ρ₀) (hμ₀ : 0 < μ₀) (hρμ : 4 * ρ₀ * μ₀ ≤ 1)
    (hγ1 : 1 ≤ γ) (hγLf : 8 * L_f ^ 2 ≤ γ)
    (hα₀ : α₀ = 2 * γ / max L_f (tildeL ρ₀ L_f G C L_c))
    (hαμ : α₀ * μ₀ < 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hP₀ : 1 ≤ P₀) :
    ∃ C₁ > 0, ∃ C₂ > 0,
      (∀ (K : ℕ), 1 ≤ K → ∀ (w₀ : JointSpace n), h w₀.fst ≠ ⊤ →
        potentialVal f c h g (polyakRho ρ₀ l K) (polyakMu ρ₀ L_f G C L_c μ₀ τ K) w₀ -
          potentialLowerBound f h g G (polyakMu ρ₀ L_f G C L_c μ₀ τ K) + 1 ≤
          P₀ * (K : ℝ) ^ r →
        let ρ := fun _ : ℕ ↦ polyakRho ρ₀ l K
        let μ := fun _ : ℕ ↦ polyakMu ρ₀ L_f G C L_c μ₀ τ K
        let α := fun _ : ℕ ↦ polyakAlpha α₀ μ₀ τ K
        let w := mosspPIter tf c h g ρ μ α β w₀ ξ; let P_K := randomizedOutputMeasure P K
        max (∫ p, ‖mosspPResidual f tf c h g ρ μ α β w₀ ξ p.2.val p.1‖ ^ 2 ∂P_K)
            (∫ p, ‖(w (p.2.val + 1) p.1).fst -
                proxOp (μ 0) (realToEReal g) (w p.2.val p.1).snd‖ ^ 2 ∂P_K) ≤
          C₁ * (K : ℝ) ^ (-τ) ∧
        ∫ p, ‖constraintAdjoint c (w (p.2.val + 1) p.1).fst
            (c (w (p.2.val + 1) p.1).fst)‖ ^ 2 ∂P_K ≤ C₂ * (K : ℝ) ^ (-τ)) ∧
      ∀ δ > 0, ∃ C₃ > 0, ∀ (K : ℕ), 1 ≤ K → ∀ (w₀ : JointSpace n), h w₀.fst ≠ ⊤ →
        potentialVal f c h g (polyakRho ρ₀ l K) (polyakMu ρ₀ L_f G C L_c μ₀ τ K) w₀ -
          potentialLowerBound f h g G (polyakMu ρ₀ L_f G C L_c μ₀ τ K) + 1 ≤
          P₀ * (K : ℝ) ^ r →
        let ρ := fun _ : ℕ ↦ polyakRho ρ₀ l K
        let μ := fun _ : ℕ ↦ polyakMu ρ₀ L_f G C L_c μ₀ τ K
        let α := fun _ : ℕ ↦ polyakAlpha α₀ μ₀ τ K
        IsNonsingularAlongIterates P c (fun k ω ↦ (mosspPIter tf c h g ρ μ α β w₀ ξ k ω).fst) δ →
        ∫ p, ‖c (mosspPIter tf c h g ρ μ α β w₀ ξ (p.2.val + 1) p.1).fst‖ ^ 2
            ∂(randomizedOutputMeasure P K) ≤ C₃ * (K : ℝ) ^ (-τ) := by
  obtain ⟨C_crit, hCc_pos, C_stat, hCs_pos, hlem⟩ := polyak_lemma31_repaired hAss horacle hiid
    hl (show l ≤ τ by linarith) hρ₀ hμ₀ hρμ hγ1 hγLf hα₀ hαμ hβ0 hβ1
  let B₀ : ℝ := max P₀ (max (σ ^ 2) 1)
  have hB₀_ge1 : 1 ≤ B₀ := (le_max_right _ _).trans (le_max_right _ _)
  have hB₀_pos : 0 < B₀ := lt_of_lt_of_le zero_lt_one hB₀_ge1
  have hP₀_le : P₀ ≤ B₀ := le_max_left _ _
  have hσ_le : σ ^ 2 ≤ B₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hmain : ∀ (K : ℕ), 1 ≤ K → ∀ (w₀ : JointSpace n), h w₀.fst ≠ ⊤ →
      potentialVal f c h g (polyakRho ρ₀ l K) (polyakMu ρ₀ L_f G C L_c μ₀ τ K) w₀ -
        potentialLowerBound f h g G (polyakMu ρ₀ L_f G C L_c μ₀ τ K) + 1 ≤ P₀ * (K : ℝ) ^ r →
      let ρ := fun _ : ℕ ↦ polyakRho ρ₀ l K
      let μ := fun _ : ℕ ↦ polyakMu ρ₀ L_f G C L_c μ₀ τ K
      let α := fun _ : ℕ ↦ polyakAlpha α₀ μ₀ τ K
      let w := mosspPIter tf c h g ρ μ α β w₀ ξ; let P_K := randomizedOutputMeasure P K
      max (∫ p, ‖mosspPResidual f tf c h g ρ μ α β w₀ ξ p.2.val p.1‖ ^ 2 ∂P_K)
          (∫ p, ‖(w (p.2.val + 1) p.1).fst -
              proxOp (μ 0) (realToEReal g) (w p.2.val p.1).snd‖ ^ 2 ∂P_K) ≤
        (C_crit * B₀) * (K : ℝ) ^ (-τ) ∧
      ∫ p, ‖constraintAdjoint c (w (p.2.val + 1) p.1).fst
          (c (w (p.2.val + 1) p.1).fst)‖ ^ 2 ∂P_K ≤ (C_stat * B₀) * (K : ℝ) ^ (-τ) :=
    fun K hK w₀ hw₀ hΔΦ ↦ by
      have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
      have hK_one : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr (by omega)
      obtain ⟨hc1, hc2⟩ := hlem K hK w₀ hw₀
      have hE₀ := expected_norm_mosspPError_zero_le hAss horacle hiid
        (fun _ ↦ polyakRho ρ₀ l K) (fun _ ↦ polyakMu ρ₀ L_f G C L_c μ₀ τ K)
        (fun _ ↦ polyakAlpha α₀ μ₀ τ K) β w₀
      have hpow : ∀ a b : ℝ, a ≤ b → (K : ℝ) ^ a ≤ (K : ℝ) ^ b := fun _ _ hab ↦
        Real.rpow_le_rpow_of_exponent_le hK_one hab
      have hterm1 : ∀ s : ℝ, s + r ≤ -τ →
          (K : ℝ) ^ s * (potentialVal f c h g (polyakRho ρ₀ l K)
            (polyakMu ρ₀ L_f G C L_c μ₀ τ K) w₀ -
            potentialLowerBound f h g G (polyakMu ρ₀ L_f G C L_c μ₀ τ K) + 1) ≤
            B₀ * (K : ℝ) ^ (-τ) := fun s hs ↦ by
        calc (K : ℝ) ^ s * _ ≤ (K : ℝ) ^ s * (P₀ * (K : ℝ) ^ r) :=
              mul_le_mul_of_nonneg_left hΔΦ (by positivity)
          _ = P₀ * (K : ℝ) ^ (s + r) := by rw [Real.rpow_add hK_pos]; ring
          _ ≤ B₀ * (K : ℝ) ^ (-τ) := mul_le_mul hP₀_le (hpow _ _ hs) (by positivity) hB₀_pos.le
      have hterm2 : ∀ s : ℝ, s ≤ -τ →
          (K : ℝ) ^ s * ∫ ω, ‖mosspPError f tf c h g (fun _ ↦ polyakRho ρ₀ l K)
            (fun _ ↦ polyakMu ρ₀ L_f G C L_c μ₀ τ K)
            (fun _ ↦ polyakAlpha α₀ μ₀ τ K) β w₀ ξ 0 ω‖ ^ 2 ∂P ≤
            B₀ * (K : ℝ) ^ (-τ) := fun s hs ↦
        ((mul_le_mul_of_nonneg_left hE₀ (by positivity)).trans_eq (mul_comm _ _)).trans
          (mul_le_mul hσ_le (hpow _ _ hs) (by positivity) hB₀_pos.le)
      have hm1 := max_le (hterm1 (τ - 1) (by linarith))
        (max_le (hterm2 (τ - 1) (by linarith)) (le_mul_of_one_le_left (by positivity) hB₀_ge1))
      have hm2_3 : (K : ℝ) ^ (-2 * l) ≤ B₀ * (K : ℝ) ^ (-τ) := by
        rw [show (-2 * l : ℝ) = -τ by linarith]
        exact le_mul_of_one_le_left (by positivity) hB₀_ge1
      have hm2 := max_le (hterm1 (-2 * l + τ - 1) (by linarith))
        (max_le (hterm2 (-2 * l + τ - 1) (by linarith)) hm2_3)
      exact ⟨(hc1.trans (mul_le_mul_of_nonneg_left hm1 hCc_pos.le)).trans_eq (by ring),
        (hc2.trans (mul_le_mul_of_nonneg_left hm2 hCs_pos.le)).trans_eq (by ring)⟩
  refine ⟨C_crit * B₀, mul_pos hCc_pos hB₀_pos, C_stat * B₀, mul_pos hCs_pos hB₀_pos,
    hmain, fun δ _ ↦ ⟨C_stat * B₀ / δ ^ 2, by positivity, fun K hK w₀ hw₀ hpot hns ↦ ?_⟩⟩
  have hK_pos : 0 < K := Nat.pos_of_ne_zero (Nat.ne_zero_of_lt hK)
  have hμ : ∀ _ : ℕ, 0 < polyakMu ρ₀ L_f G C L_c μ₀ τ K := fun _ ↦ by
    rw [polyakMu_def]; have := max_Lf_tildeL_pos hAss hρ₀; positivity
  exact (expected_norm_c_sq_le_inv_delta_sq_mul hAss horacle hiid hμ β w₀ hK_pos hns).trans
    ((div_le_div_of_nonneg_right (hmain K hK w₀ hw₀ hpot).2 (sq_nonneg δ)).trans_eq (by ring))

end RateHelpers

/-! ### 4. Theorem 3.2: `O(K⁻¹/²)` Rate and `O(ε⁻⁴)` Complexity with Warm Start -/

section Theorem32

/-- **Theorem 3.2** (explicit `O(K⁻¹/²)` convergence rate under warm-start initial feasibility):
setting `l = 1/4` and `τ = 1/2`, if `w₀ = (x₀, x₀)` satisfies `‖c(x₀)‖² ≤ c₀ K⁻¹/⁴` and
`F(x₀) - F* ≤ F₀`, then criticality and infeasible stationarity decay as `O(K⁻¹/²)`, and under
`IsNonsingularAlongIterates` constraint violation decays as `O(K⁻¹/²)` with constants
independent of `K` and `w₀`. -/
theorem polyak_rate_with_init_feasibility {n m : ℕ} {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω} {ν : Measure Ξ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
    {f : PrimalSpace n → ℝ} {tf : PrimalSpace n → Ξ → ℝ}
    {c : PrimalSpace n → ConstraintSpace m} {h : PrimalSpace n → EReal}
    {g : PrimalSpace n → ℝ} {L_f L_c C G σ : ℝ}
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    (horacle : IsUnbiasedBoundedVarOracle ν tf f σ)
    {ξ : ℕ → Ω → Ξ} (hiid : IsIIDSampleSeq P ν ξ)
    {ρ₀ μ₀ γ α₀ β : ℝ} (hρ₀ : 0 < ρ₀) (hμ₀ : 0 < μ₀) (hρμ : 4 * ρ₀ * μ₀ ≤ 1)
    (hγ1 : 1 ≤ γ) (hγLf : 8 * L_f ^ 2 ≤ γ)
    (hα₀ : α₀ = 2 * γ / max L_f (tildeL ρ₀ L_f G C L_c))
    (hαμ : α₀ * μ₀ < 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {c₀ F₀ : ℝ} (hc₀ : 0 ≤ c₀) (hF₀ : 0 ≤ F₀) :
    ∃ C₁ > 0, ∃ C₂ > 0,
      (∀ (K : ℕ), 1 ≤ K → ∀ (w₀ : JointSpace n),
        w₀.fst = w₀.snd → h w₀.fst ≠ ⊤ → ‖c w₀.fst‖ ^ 2 ≤ c₀ * (K : ℝ) ^ (-(1 / 4 : ℝ)) →
        (primalObj f h g w₀.fst).toReal - primalInf f h g ≤ F₀ →
        let ρ := fun _ : ℕ ↦ polyakRho ρ₀ (1 / 4) K
        let μ := fun _ : ℕ ↦ polyakMu ρ₀ L_f G C L_c μ₀ (1 / 2) K
        let α := fun _ : ℕ ↦ polyakAlpha α₀ μ₀ (1 / 2) K
        let w := mosspPIter tf c h g ρ μ α β w₀ ξ; let P_K := randomizedOutputMeasure P K
        max (∫ p, ‖mosspPResidual f tf c h g ρ μ α β w₀ ξ p.2.val p.1‖ ^ 2 ∂P_K)
            (∫ p, ‖(w (p.2.val + 1) p.1).fst -
                proxOp (μ 0) (realToEReal g) (w p.2.val p.1).snd‖ ^ 2 ∂P_K) ≤
          C₁ * (K : ℝ) ^ (-(1 / 2 : ℝ)) ∧
        ∫ p, ‖constraintAdjoint c (w (p.2.val + 1) p.1).fst
            (c (w (p.2.val + 1) p.1).fst)‖ ^ 2 ∂P_K ≤ C₂ * (K : ℝ) ^ (-(1 / 2 : ℝ))) ∧
      ∀ δ > 0, ∃ C₃ > 0, ∀ (K : ℕ), 1 ≤ K → ∀ (w₀ : JointSpace n),
        w₀.fst = w₀.snd → h w₀.fst ≠ ⊤ → ‖c w₀.fst‖ ^ 2 ≤ c₀ * (K : ℝ) ^ (-(1 / 4 : ℝ)) →
        (primalObj f h g w₀.fst).toReal - primalInf f h g ≤ F₀ →
        let ρ := fun _ : ℕ ↦ polyakRho ρ₀ (1 / 4) K
        let μ := fun _ : ℕ ↦ polyakMu ρ₀ L_f G C L_c μ₀ (1 / 2) K
        let α := fun _ : ℕ ↦ polyakAlpha α₀ μ₀ (1 / 2) K
        IsNonsingularAlongIterates P c
          (fun k ω ↦ (mosspPIter tf c h g ρ μ α β w₀ ξ k ω).fst) δ →
        ∫ p, ‖c (mosspPIter tf c h g ρ μ α β w₀ ξ (p.2.val + 1) p.1).fst‖ ^ 2
            ∂(randomizedOutputMeasure P K) ≤ C₃ * (K : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hM_pos := max_Lf_tildeL_pos hAss hρ₀
  let P₀ : ℝ := F₀ + ρ₀ * c₀ / 2 + G ^ 2 * (μ₀ / max L_f (tildeL ρ₀ L_f G C L_c)) + 1
  have hP₀ : 1 ≤ P₀ := by
    have := hAss.pos_G; dsimp [P₀]; linarith [show 0 ≤ F₀ + ρ₀ * c₀ / 2 +
      G ^ 2 * (μ₀ / max L_f (tildeL ρ₀ L_f G C L_c)) by positivity]
  obtain ⟨C₁, hC₁, C₂, hC₂, hmain, hns⟩ := polyak_rate_of_excess hAss horacle hiid
    (l := 1 / 4) (τ := 1 / 2) (r := 0) (by norm_num) (by norm_num) le_rfl (by norm_num)
    hρ₀ hμ₀ hρμ hγ1 hγLf hα₀ hαμ hβ0 hβ1 hP₀
  have hpot : ∀ (K : ℕ), 1 ≤ K → ∀ (w₀ : JointSpace n), w₀.fst = w₀.snd → h w₀.fst ≠ ⊤ →
      ‖c w₀.fst‖ ^ 2 ≤ c₀ * (K : ℝ) ^ (-(1 / 4 : ℝ)) →
      (primalObj f h g w₀.fst).toReal - primalInf f h g ≤ F₀ →
      potentialVal f c h g (polyakRho ρ₀ (1 / 4) K)
          (polyakMu ρ₀ L_f G C L_c μ₀ (1 / 2) K) w₀ -
        potentialLowerBound f h g G (polyakMu ρ₀ L_f G C L_c μ₀ (1 / 2) K) + 1 ≤
        P₀ * (K : ℝ) ^ (0 : ℝ) := fun K hK w₀ hfst hw₀ hc_init hF_init ↦ by
    have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
    have hw_eq : mkJoint w₀.fst w₀.fst = w₀ := by
      rw [mkJoint_def, show (w₀.fst, w₀.fst) = w₀.ofLp from Prod.ext rfl hfst, WithLp.toLp_ofLp]
    have hex := potential_init_excess_le hAss hρ₀ hμ₀ (by norm_num) hK w₀.fst hw₀
      (l := 1 / 4) (τ := 1 / 2)
    rw [hw_eq] at hex
    have hρc : polyakRho ρ₀ (1 / 4) K / 2 * ‖c w₀.fst‖ ^ 2 ≤ ρ₀ * c₀ / 2 := by
      refine (mul_le_mul_of_nonneg_left hc_init (by rw [polyakRho_def]; positivity)).trans_eq ?_
      rw [polyakRho_def, Real.rpow_neg hK_pos.le]
      have hK14 : (K : ℝ) ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hK_pos _).ne'
      field_simp
    rw [Real.rpow_zero, mul_one]; dsimp [P₀]; linarith
  exact ⟨C₁, hC₁, C₂, hC₂,
    fun K hK w₀ hfst hw₀ hci hFi ↦ hmain K hK w₀ hw₀ (hpot K hK w₀ hfst hw₀ hci hFi),
    fun δ hδ ↦ let ⟨C₃, hC₃, hbound⟩ := hns δ hδ
      ⟨C₃, hC₃, fun K hK w₀ hfst hw₀ hci hFi hnsi ↦
        hbound K hK w₀ hw₀ (hpot K hK w₀ hfst hw₀ hci hFi) hnsi⟩⟩

/-- Existence version of **Theorem 3.2**: constructs admissible `(μ₀, γ, α₀)` for any `ρ₀ > 0`
and `0 < β ≤ 1` yielding the `O(K⁻¹/²)` convergence rate under warm-start feasibility. -/
theorem exists_polyak_rate_with_init_feasibility {n m : ℕ} {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω} {ν : Measure Ξ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
    {f : PrimalSpace n → ℝ} {tf : PrimalSpace n → Ξ → ℝ}
    {c : PrimalSpace n → ConstraintSpace m} {h : PrimalSpace n → EReal}
    {g : PrimalSpace n → ℝ} {L_f L_c C G σ : ℝ}
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    (horacle : IsUnbiasedBoundedVarOracle ν tf f σ)
    {ξ : ℕ → Ω → Ξ} (hiid : IsIIDSampleSeq P ν ξ)
    {ρ₀ β : ℝ} (hρ₀ : 0 < ρ₀) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {c₀ F₀ : ℝ} (hc₀ : 0 ≤ c₀) (hF₀ : 0 ≤ F₀) :
    ∃ μ₀ γ α₀ : ℝ, 0 < μ₀ ∧ 4 * ρ₀ * μ₀ ≤ 1 ∧ 4 * L_f * μ₀ ≤ 1 ∧ 1 ≤ γ ∧
      8 * L_f ^ 2 ≤ γ ∧ α₀ = 2 * γ / max L_f (tildeL ρ₀ L_f G C L_c) ∧ α₀ * μ₀ < 1 ∧
      ∃ C₁ > 0, ∃ C₂ > 0,
        (∀ (K : ℕ), 1 ≤ K → ∀ (w₀ : JointSpace n),
          w₀.fst = w₀.snd → h w₀.fst ≠ ⊤ → ‖c w₀.fst‖ ^ 2 ≤ c₀ * (K : ℝ) ^ (-(1 / 4 : ℝ)) →
          (primalObj f h g w₀.fst).toReal - primalInf f h g ≤ F₀ →
          let ρ := fun _ : ℕ ↦ polyakRho ρ₀ (1 / 4) K
          let μ := fun _ : ℕ ↦ polyakMu ρ₀ L_f G C L_c μ₀ (1 / 2) K
          let α := fun _ : ℕ ↦ polyakAlpha α₀ μ₀ (1 / 2) K
          let w := mosspPIter tf c h g ρ μ α β w₀ ξ; let P_K := randomizedOutputMeasure P K
          max (∫ p, ‖mosspPResidual f tf c h g ρ μ α β w₀ ξ p.2.val p.1‖ ^ 2 ∂P_K)
              (∫ p, ‖(w (p.2.val + 1) p.1).fst -
                  proxOp (μ 0) (realToEReal g) (w p.2.val p.1).snd‖ ^ 2 ∂P_K) ≤
            C₁ * (K : ℝ) ^ (-(1 / 2 : ℝ)) ∧
          ∫ p, ‖constraintAdjoint c (w (p.2.val + 1) p.1).fst
              (c (w (p.2.val + 1) p.1).fst)‖ ^ 2 ∂P_K ≤ C₂ * (K : ℝ) ^ (-(1 / 2 : ℝ))) ∧
        ∀ δ > 0, ∃ C₃ > 0, ∀ (K : ℕ), 1 ≤ K → ∀ (w₀ : JointSpace n),
          w₀.fst = w₀.snd → h w₀.fst ≠ ⊤ → ‖c w₀.fst‖ ^ 2 ≤ c₀ * (K : ℝ) ^ (-(1 / 4 : ℝ)) →
          (primalObj f h g w₀.fst).toReal - primalInf f h g ≤ F₀ →
          let ρ := fun _ : ℕ ↦ polyakRho ρ₀ (1 / 4) K
          let μ := fun _ : ℕ ↦ polyakMu ρ₀ L_f G C L_c μ₀ (1 / 2) K
          let α := fun _ : ℕ ↦ polyakAlpha α₀ μ₀ (1 / 2) K
          IsNonsingularAlongIterates P c
            (fun k ω ↦ (mosspPIter tf c h g ρ μ α β w₀ ξ k ω).fst) δ →
          ∫ p, ‖c (mosspPIter tf c h g ρ μ α β w₀ ξ (p.2.val + 1) p.1).fst‖ ^ 2
              ∂(randomizedOutputMeasure P K) ≤ C₃ * (K : ℝ) ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨μ₀, γ, α₀, hμ₀, hρμ, hLμ, hγ1, hγLf, hα₀, hαμ⟩ :=
    exists_admissible_polyakConstants hAss hρ₀
  obtain ⟨C₁, hC₁, C₂, hC₂, hmain, hns⟩ := polyak_rate_with_init_feasibility hAss horacle hiid
    hρ₀ hμ₀ hρμ hγ1 hγLf hα₀ hαμ hβ0 hβ1 hc₀ hF₀
  exact ⟨μ₀, γ, α₀, hμ₀, hρμ, hLμ, hγ1, hγLf, hα₀, hαμ, C₁, hC₁, C₂, hC₂, hmain, hns⟩

/-- **Theorem 3.2** (`O(ε⁻⁴)` oracle complexity for a stochastic `ε`-stationary point):
under warm-start approximate feasibility `‖c(x₀(K))‖² ≤ c₀ K⁻¹/⁴` and bounded excess objective,
**MoSSP-P** finds a stochastic `ε`-stationary point in `O(ε⁻⁴)` stochastic gradient calls. -/
theorem polyak_oracle_complexity_eps_stationary {n m : ℕ} {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω} {ν : Measure Ξ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
    {f : PrimalSpace n → ℝ} {tf : PrimalSpace n → Ξ → ℝ}
    {c : PrimalSpace n → ConstraintSpace m} {h : PrimalSpace n → EReal}
    {g : PrimalSpace n → ℝ} {L_f L_c C G σ : ℝ}
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    (horacle : IsUnbiasedBoundedVarOracle ν tf f σ)
    {ξ : ℕ → Ω → Ξ} (hiid : IsIIDSampleSeq P ν ξ)
    {c₀ F₀ : ℝ} (hc₀ : 0 ≤ c₀) (hF₀ : 0 ≤ F₀) (x₀ : ℕ → PrimalSpace n)
    (hx₀ : ∀ K : ℕ, 1 ≤ K → h (x₀ K) ≠ ⊤ ∧ ‖c (x₀ K)‖ ^ 2 ≤ c₀ * (K : ℝ) ^ (-(1 / 4 : ℝ)) ∧
      (primalObj f h g (x₀ K)).toReal - primalInf f h g ≤ F₀) :
    ∃ C_ord > 0, ∀ ε > 0, ∃ (K : ℕ) (ρ μ α : ℕ → ℝ) (β : ℝ),
      1 ≤ K ∧ 0 < β ∧ β ≤ 1 ∧ HasMonotoneStepBounds ρ μ 1 L_f G C L_c β ∧
      HasPolyakCoupling ρ μ α 1 L_f G C L_c ∧
      IsStochasticEpsStationary (randomizedOutputMeasure P K) f c h g ε
        (randomizedOutput (fun k ω ↦
          (mosspPIter tf c h g ρ μ α β (mkJoint (x₀ K) (x₀ K)) ξ k ω).fst)) ∧
      (polyakOracleCalls K : ℝ) ≤ C_ord * ε ^ (-4 : ℝ) + 1 ∧
      (ε ≤ 1 → (polyakOracleCalls K : ℝ) ≤ (C_ord + 1) * ε ^ (-4 : ℝ)) := by
  obtain ⟨μ₀, γ, α₀, hμ₀, hρμ, _, hγ1, hγLf, hα₀, hαμ⟩ :=
    exists_admissible_polyakConstants hAss zero_lt_one
  obtain ⟨C₁, hC₁, C₂, _, hrate, _⟩ := polyak_rate_with_init_feasibility hAss horacle hiid
    zero_lt_one hμ₀ hρμ hγ1 hγLf hα₀ hαμ zero_lt_one le_rfl hc₀ hF₀
  set C_max := max C₁ C₂
  have hCm_pos : 0 < C_max := lt_of_lt_of_le hC₁ (le_max_left _ _)
  refine ⟨C_max ^ (2 : ℝ), by positivity, fun ε hε ↦ ?_⟩
  obtain ⟨K, h1K, hK_pos, hb, hc, hK_rate, hK_ub, hK_ub1⟩ :=
    polyak_choose_schedule_of_rate hAss (l := 1 / 4) (τ := 1 / 2) (q := 1 / 2) (p := 2) (r := -4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) zero_lt_one hμ₀ hρμ
      hγ1 hγLf hα₀ hαμ zero_lt_one le_rfl hCm_pos hε
  obtain ⟨hcrit0, hstat0⟩ := hrate K h1K (mkJoint (x₀ K) (x₀ K))
    (by simp only [mkJoint_fst, mkJoint_snd]) (by simpa only [mkJoint_fst] using (hx₀ K h1K).1)
    (by simpa only [mkJoint_fst] using (hx₀ K h1K).2.1)
    (by simpa only [mkJoint_fst] using (hx₀ K h1K).2.2)
  exact ⟨K, _, _, _, 1, h1K, zero_lt_one, le_rfl, hb, hc,
    polyak_eps_stationary_of_bounds hAss horacle hiid hb (fun _ ↦ rfl) _ hK_pos
      (hcrit0.trans
        ((mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans hK_rate))
      (hstat0.trans
        ((mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans hK_rate)),
    hK_ub, hK_ub1⟩

/-- **Theorem 3.2** (`O(ε⁻⁴)` oracle complexity for a stochastic `ε`-KKT point):
under warm-start approximate feasibility and uniform constraint nonsingularity
`IsNonsingularAlongIterates`, **MoSSP-P** finds a stochastic `ε`-KKT point in `O(ε⁻⁴)`
stochastic gradient calls. -/
theorem polyak_oracle_complexity_eps_kkt {n m : ℕ} {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω} {ν : Measure Ξ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
    {f : PrimalSpace n → ℝ} {tf : PrimalSpace n → Ξ → ℝ}
    {c : PrimalSpace n → ConstraintSpace m} {h : PrimalSpace n → EReal}
    {g : PrimalSpace n → ℝ} {L_f L_c C G σ : ℝ}
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    (horacle : IsUnbiasedBoundedVarOracle ν tf f σ)
    {ξ : ℕ → Ω → Ξ} (hiid : IsIIDSampleSeq P ν ξ)
    {ρ₀ μ₀ γ α₀ β : ℝ} (hρ₀ : 0 < ρ₀) (hμ₀ : 0 < μ₀) (hρμ : 4 * ρ₀ * μ₀ ≤ 1)
    (hγ1 : 1 ≤ γ) (hγLf : 8 * L_f ^ 2 ≤ γ)
    (hα₀ : α₀ = 2 * γ / max L_f (tildeL ρ₀ L_f G C L_c))
    (hαμ : α₀ * μ₀ < 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {c₀ F₀ : ℝ} (hc₀ : 0 ≤ c₀) (hF₀ : 0 ≤ F₀) (x₀ : ℕ → PrimalSpace n)
    (hx₀ : ∀ K : ℕ, 1 ≤ K → h (x₀ K) ≠ ⊤ ∧ ‖c (x₀ K)‖ ^ 2 ≤ c₀ * (K : ℝ) ^ (-(1 / 4 : ℝ)) ∧
      (primalObj f h g (x₀ K)).toReal - primalInf f h g ≤ F₀)
    {δ : ℝ} (hns : ∀ K : ℕ, 1 ≤ K →
      IsNonsingularAlongIterates P c
        (fun k ω ↦ (mosspPIter tf c h g (fun _ ↦ polyakRho ρ₀ (1 / 4) K)
          (fun _ ↦ polyakMu ρ₀ L_f G C L_c μ₀ (1 / 2) K)
          (fun _ ↦ polyakAlpha α₀ μ₀ (1 / 2) K) β
          (mkJoint (x₀ K) (x₀ K)) ξ k ω).fst) δ) :
    ∃ C_ord > 0, ∀ ε > 0, ∃ (K : ℕ) (ρ μ α : ℕ → ℝ),
      1 ≤ K ∧ HasMonotoneStepBounds ρ μ ρ₀ L_f G C L_c β ∧
      HasPolyakCoupling ρ μ α ρ₀ L_f G C L_c ∧
      IsStochasticEpsKKT (randomizedOutputMeasure P K) f c h g ε
        (randomizedOutput (fun k ω ↦
          (mosspPIter tf c h g ρ μ α β (mkJoint (x₀ K) (x₀ K)) ξ k ω).fst)) ∧
      (polyakOracleCalls K : ℝ) ≤ C_ord * ε ^ (-4 : ℝ) + 1 ∧
      (ε ≤ 1 → (polyakOracleCalls K : ℝ) ≤ (C_ord + 1) * ε ^ (-4 : ℝ)) := by
  have hδ : 0 < δ := ((isNonsingularAlongIterates_def P c _ δ).mp (hns 1 le_rfl)).1
  obtain ⟨C₁, hC₁, _, _, hrate, hns_rate⟩ := polyak_rate_with_init_feasibility hAss horacle hiid
    hρ₀ hμ₀ hρμ hγ1 hγLf hα₀ hαμ hβ0 hβ1 hc₀ hF₀
  obtain ⟨C₃, _, hfeas⟩ := hns_rate δ hδ
  set C_max := max C₁ C₃
  have hCm_pos : 0 < C_max := lt_of_lt_of_le hC₁ (le_max_left _ _)
  refine ⟨C_max ^ (2 : ℝ), by positivity, fun ε hε ↦ ?_⟩
  obtain ⟨K, h1K, hK_pos, hb, hc, hK_rate, hK_ub, hK_ub1⟩ :=
    polyak_choose_schedule_of_rate hAss (l := 1 / 4) (τ := 1 / 2) (q := 1 / 2) (p := 2) (r := -4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hρ₀ hμ₀ hρμ hγ1 hγLf
      hα₀ hαμ hβ0 hβ1 hCm_pos hε
  have hfst : (mkJoint (x₀ K) (x₀ K)).fst = (mkJoint (x₀ K) (x₀ K)).snd := by
    simp only [mkJoint_fst, mkJoint_snd]
  have h1 : h (mkJoint (x₀ K) (x₀ K)).fst ≠ ⊤ := by simpa only [mkJoint_fst] using (hx₀ K h1K).1
  have h2 : ‖c (mkJoint (x₀ K) (x₀ K)).fst‖ ^ 2 ≤ c₀ * (K : ℝ) ^ (-(1 / 4 : ℝ)) := by
    simpa only [mkJoint_fst] using (hx₀ K h1K).2.1
  have h3 : (primalObj f h g (mkJoint (x₀ K) (x₀ K)).fst).toReal - primalInf f h g ≤ F₀ := by
    simpa only [mkJoint_fst] using (hx₀ K h1K).2.2
  exact ⟨K, _, _, _, h1K, hb, hc,
    polyak_eps_kkt_of_bounds hAss horacle hiid hb (fun _ ↦ rfl) _ hK_pos
      ((hrate K h1K _ hfst h1 h2 h3).1.trans
        ((mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans hK_rate))
      ((hfeas K h1K _ hfst h1 h2 h3 (hns K h1K)).trans
        ((mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans hK_rate)),
    hK_ub, hK_ub1⟩

end Theorem32

/-! ### 5. Corollary 3.4: `O(K⁻²/⁵)` Rate and `O(ε⁻⁵)` Complexity without Warm Start -/

section Corollary34

/-- **Corollary 3.4** (explicit `O(K⁻²/⁵)` rate without initial approximate feasibility):
for any fixed `x₀ ∈ dom h` and `w₀ = (x₀, x₀)`, setting `l = 1/5` and `τ = 2/5` yields
`O(K⁻²/⁵)` decay of criticality, infeasible stationarity, and (under `IsNonsingularAlongIterates`)
constraint violation. -/
theorem polyak_rate_without_init_feasibility {n m : ℕ} {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω} {ν : Measure Ξ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
    {f : PrimalSpace n → ℝ} {tf : PrimalSpace n → Ξ → ℝ}
    {c : PrimalSpace n → ConstraintSpace m} {h : PrimalSpace n → EReal}
    {g : PrimalSpace n → ℝ} {L_f L_c C G σ : ℝ}
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    (horacle : IsUnbiasedBoundedVarOracle ν tf f σ)
    {ξ : ℕ → Ω → Ξ} (hiid : IsIIDSampleSeq P ν ξ)
    {ρ₀ μ₀ γ α₀ β : ℝ} (hρ₀ : 0 < ρ₀) (hμ₀ : 0 < μ₀) (hρμ : 4 * ρ₀ * μ₀ ≤ 1)
    (hγ1 : 1 ≤ γ) (hγLf : 8 * L_f ^ 2 ≤ γ)
    (hα₀ : α₀ = 2 * γ / max L_f (tildeL ρ₀ L_f G C L_c))
    (hαμ : α₀ * μ₀ < 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (x₀ : PrimalSpace n) (hx₀ : h x₀ ≠ ⊤) :
    let w₀ := mkJoint x₀ x₀
    ∃ C₁ > 0, ∃ C₂ > 0,
      (∀ (K : ℕ), 1 ≤ K →
        let ρ := fun _ : ℕ ↦ polyakRho ρ₀ (1 / 5) K
        let μ := fun _ : ℕ ↦ polyakMu ρ₀ L_f G C L_c μ₀ (2 / 5) K
        let α := fun _ : ℕ ↦ polyakAlpha α₀ μ₀ (2 / 5) K
        let w := mosspPIter tf c h g ρ μ α β w₀ ξ; let P_K := randomizedOutputMeasure P K
        max (∫ p, ‖mosspPResidual f tf c h g ρ μ α β w₀ ξ p.2.val p.1‖ ^ 2 ∂P_K)
            (∫ p, ‖(w (p.2.val + 1) p.1).fst -
                proxOp (μ 0) (realToEReal g) (w p.2.val p.1).snd‖ ^ 2 ∂P_K) ≤
          C₁ * (K : ℝ) ^ (-(2 / 5 : ℝ)) ∧
        ∫ p, ‖constraintAdjoint c (w (p.2.val + 1) p.1).fst
            (c (w (p.2.val + 1) p.1).fst)‖ ^ 2 ∂P_K ≤ C₂ * (K : ℝ) ^ (-(2 / 5 : ℝ))) ∧
      ∀ δ > 0, ∃ C₃ > 0, ∀ (K : ℕ), 1 ≤ K →
        let ρ := fun _ : ℕ ↦ polyakRho ρ₀ (1 / 5) K
        let μ := fun _ : ℕ ↦ polyakMu ρ₀ L_f G C L_c μ₀ (2 / 5) K
        let α := fun _ : ℕ ↦ polyakAlpha α₀ μ₀ (2 / 5) K
        IsNonsingularAlongIterates P c
          (fun k ω ↦ (mosspPIter tf c h g ρ μ α β w₀ ξ k ω).fst) δ →
        ∫ p, ‖c (mosspPIter tf c h g ρ μ α β w₀ ξ (p.2.val + 1) p.1).fst‖ ^ 2
            ∂(randomizedOutputMeasure P K) ≤ C₃ * (K : ℝ) ^ (-(2 / 5 : ℝ)) := by
  have hM_pos := max_Lf_tildeL_pos hAss hρ₀
  let F₀ : ℝ := max ((primalObj f h g x₀).toReal - primalInf f h g) 0
  let P₀ : ℝ := F₀ + ρ₀ * C ^ 2 / 2 + G ^ 2 * (μ₀ / max L_f (tildeL ρ₀ L_f G C L_c)) + 1
  have hP₀ : 1 ≤ P₀ := by
    have := hAss.pos_G; have := hAss.pos_C; have : 0 ≤ F₀ := le_max_right _ _
    dsimp [P₀]; linarith [show 0 ≤ F₀ + ρ₀ * C ^ 2 / 2 +
      G ^ 2 * (μ₀ / max L_f (tildeL ρ₀ L_f G C L_c)) by positivity]
  obtain ⟨C₁, hC₁, C₂, hC₂, hmain, hns⟩ := polyak_rate_of_excess hAss horacle hiid
    (l := 1 / 5) (τ := 2 / 5) (r := 1 / 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hρ₀ hμ₀ hρμ hγ1 hγLf hα₀ hαμ hβ0 hβ1 hP₀
  have hpot : ∀ (K : ℕ), 1 ≤ K →
      potentialVal f c h g (polyakRho ρ₀ (1 / 5) K)
          (polyakMu ρ₀ L_f G C L_c μ₀ (2 / 5) K) (mkJoint x₀ x₀) -
        potentialLowerBound f h g G (polyakMu ρ₀ L_f G C L_c μ₀ (2 / 5) K) + 1 ≤
        P₀ * (K : ℝ) ^ (1 / 5 : ℝ) := fun K hK ↦ by
    have hK15 := Real.one_le_rpow (Nat.one_le_cast.mpr (by omega)) (by norm_num : (0 : ℝ) ≤ 1 / 5)
    have hex := potential_init_excess_le hAss hρ₀ hμ₀ (by norm_num) hK x₀ hx₀
      (l := 1 / 5) (τ := 2 / 5)
    have hF_le : (primalObj f h g x₀).toReal - primalInf f h g ≤ F₀ := le_max_left _ _
    have hc_le : ‖c x₀‖ ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hAss.bound_c x₀) 2
    have hρc : polyakRho ρ₀ (1 / 5) K / 2 * ‖c x₀‖ ^ 2 ≤
        (ρ₀ * C ^ 2 / 2) * (K : ℝ) ^ (1 / 5 : ℝ) :=
      (mul_le_mul_of_nonneg_left hc_le (by rw [polyakRho_def]; positivity)).trans_eq
        (by rw [polyakRho_def]; ring)
    have hbase : F₀ + G ^ 2 * (μ₀ / max L_f (tildeL ρ₀ L_f G C L_c)) + 1 ≤
        (F₀ + G ^ 2 * (μ₀ / max L_f (tildeL ρ₀ L_f G C L_c)) + 1) * (K : ℝ) ^ (1 / 5 : ℝ) := by
      have := hAss.pos_G; have : 0 ≤ F₀ := le_max_right _ _
      exact le_mul_of_one_le_right (by positivity) hK15
    dsimp [P₀]; linarith
  have hx_ne : h (mkJoint x₀ x₀).fst ≠ ⊤ := by simpa only [mkJoint_fst] using hx₀
  exact ⟨C₁, hC₁, C₂, hC₂, fun K hK ↦ hmain K hK (mkJoint x₀ x₀) hx_ne (hpot K hK),
    fun δ hδ ↦ let ⟨C₃, hC₃, hbound⟩ := hns δ hδ
      ⟨C₃, hC₃, fun K hK hns_it ↦ hbound K hK (mkJoint x₀ x₀) hx_ne (hpot K hK) hns_it⟩⟩

/-- **Corollary 3.4** (`O(ε⁻⁵)` oracle complexity for a stochastic `ε`-stationary point):
without initial approximate feasibility, **MoSSP-P** finds a stochastic `ε`-stationary point in
`O(ε⁻⁵)` stochastic gradient calls from any fixed `x₀ ∈ dom h`. -/
theorem polyak_corollary34_eps_stationary {n m : ℕ} {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω} {ν : Measure Ξ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
    {f : PrimalSpace n → ℝ} {tf : PrimalSpace n → Ξ → ℝ}
    {c : PrimalSpace n → ConstraintSpace m} {h : PrimalSpace n → EReal}
    {g : PrimalSpace n → ℝ} {L_f L_c C G σ : ℝ}
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    (horacle : IsUnbiasedBoundedVarOracle ν tf f σ)
    {ξ : ℕ → Ω → Ξ} (hiid : IsIIDSampleSeq P ν ξ)
    (x₀ : PrimalSpace n) (hx₀ : h x₀ ≠ ⊤) :
    ∃ C_ord > 0, ∀ ε > 0, ∃ (K : ℕ) (ρ μ α : ℕ → ℝ) (β : ℝ),
      1 ≤ K ∧ 0 < β ∧ β ≤ 1 ∧ HasMonotoneStepBounds ρ μ 1 L_f G C L_c β ∧
      HasPolyakCoupling ρ μ α 1 L_f G C L_c ∧
      IsStochasticEpsStationary (randomizedOutputMeasure P K) f c h g ε
        (randomizedOutput (fun k ω ↦
          (mosspPIter tf c h g ρ μ α β (mkJoint x₀ x₀) ξ k ω).fst)) ∧
      (polyakOracleCalls K : ℝ) ≤ C_ord * ε ^ (-5 : ℝ) + 1 ∧
      (ε ≤ 1 → (polyakOracleCalls K : ℝ) ≤ (C_ord + 1) * ε ^ (-5 : ℝ)) := by
  obtain ⟨μ₀, γ, α₀, hμ₀, hρμ, _, hγ1, hγLf, hα₀, hαμ⟩ :=
    exists_admissible_polyakConstants hAss zero_lt_one
  obtain ⟨C₁, hC₁, C₂, _, hrate, _⟩ := polyak_rate_without_init_feasibility hAss horacle hiid
    zero_lt_one hμ₀ hρμ hγ1 hγLf hα₀ hαμ zero_lt_one le_rfl x₀ hx₀
  set C_max := max C₁ C₂
  have hCm_pos : 0 < C_max := lt_of_lt_of_le hC₁ (le_max_left _ _)
  refine ⟨C_max ^ (5 / 2 : ℝ), by positivity, fun ε hε ↦ ?_⟩
  obtain ⟨K, h1K, hK_pos, hb, hc, hK_rate, hK_ub, hK_ub1⟩ :=
    polyak_choose_schedule_of_rate hAss (l := 1 / 5) (τ := 2 / 5) (q := 2 / 5) (p := 5 / 2)
      (r := -5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) zero_lt_one
      hμ₀ hρμ hγ1 hγLf hα₀ hαμ zero_lt_one le_rfl hCm_pos hε
  obtain ⟨hcrit0, hstat0⟩ := hrate K h1K
  exact ⟨K, _, _, _, 1, h1K, zero_lt_one, le_rfl, hb, hc,
    polyak_eps_stationary_of_bounds hAss horacle hiid hb (fun _ ↦ rfl) _ hK_pos
      (hcrit0.trans
        ((mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans hK_rate))
      (hstat0.trans
        ((mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans hK_rate)),
    hK_ub, hK_ub1⟩

/-- **Corollary 3.4** (`O(ε⁻⁵)` oracle complexity for a stochastic `ε`-KKT point):
without initial approximate feasibility, assuming uniform constraint nonsingularity
`IsNonsingularAlongIterates`, **MoSSP-P** finds a stochastic `ε`-KKT point in `O(ε⁻⁵)`
stochastic gradient calls from any fixed `x₀ ∈ dom h`. -/
theorem polyak_corollary34_eps_kkt {n m : ℕ} {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω} {ν : Measure Ξ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
    {f : PrimalSpace n → ℝ} {tf : PrimalSpace n → Ξ → ℝ}
    {c : PrimalSpace n → ConstraintSpace m} {h : PrimalSpace n → EReal}
    {g : PrimalSpace n → ℝ} {L_f L_c C G σ : ℝ}
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    (horacle : IsUnbiasedBoundedVarOracle ν tf f σ)
    {ξ : ℕ → Ω → Ξ} (hiid : IsIIDSampleSeq P ν ξ)
    {ρ₀ μ₀ γ α₀ β : ℝ} (hρ₀ : 0 < ρ₀) (hμ₀ : 0 < μ₀) (hρμ : 4 * ρ₀ * μ₀ ≤ 1)
    (hγ1 : 1 ≤ γ) (hγLf : 8 * L_f ^ 2 ≤ γ)
    (hα₀ : α₀ = 2 * γ / max L_f (tildeL ρ₀ L_f G C L_c))
    (hαμ : α₀ * μ₀ < 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (x₀ : PrimalSpace n) (hx₀ : h x₀ ≠ ⊤) {δ : ℝ}
    (hns : ∀ K : ℕ, 1 ≤ K →
      IsNonsingularAlongIterates P c
        (fun k ω ↦ (mosspPIter tf c h g (fun _ ↦ polyakRho ρ₀ (1 / 5) K)
          (fun _ ↦ polyakMu ρ₀ L_f G C L_c μ₀ (2 / 5) K)
          (fun _ ↦ polyakAlpha α₀ μ₀ (2 / 5) K) β (mkJoint x₀ x₀) ξ k ω).fst) δ) :
    ∃ C_ord > 0, ∀ ε > 0, ∃ (K : ℕ) (ρ μ α : ℕ → ℝ),
      1 ≤ K ∧ HasMonotoneStepBounds ρ μ ρ₀ L_f G C L_c β ∧
      HasPolyakCoupling ρ μ α ρ₀ L_f G C L_c ∧
      IsStochasticEpsKKT (randomizedOutputMeasure P K) f c h g ε
        (randomizedOutput (fun k ω ↦
          (mosspPIter tf c h g ρ μ α β (mkJoint x₀ x₀) ξ k ω).fst)) ∧
      (polyakOracleCalls K : ℝ) ≤ C_ord * ε ^ (-5 : ℝ) + 1 ∧
      (ε ≤ 1 → (polyakOracleCalls K : ℝ) ≤ (C_ord + 1) * ε ^ (-5 : ℝ)) := by
  have hδ : 0 < δ := ((isNonsingularAlongIterates_def P c _ δ).mp (hns 1 le_rfl)).1
  obtain ⟨C₁, hC₁, _, _, hrate, hns_rate⟩ := polyak_rate_without_init_feasibility hAss horacle hiid
    hρ₀ hμ₀ hρμ hγ1 hγLf hα₀ hαμ hβ0 hβ1 x₀ hx₀
  obtain ⟨C₃, _, hfeas⟩ := hns_rate δ hδ
  set C_max := max C₁ C₃
  have hCm_pos : 0 < C_max := lt_of_lt_of_le hC₁ (le_max_left _ _)
  refine ⟨C_max ^ (5 / 2 : ℝ), by positivity, fun ε hε ↦ ?_⟩
  obtain ⟨K, h1K, hK_pos, hb, hc, hK_rate, hK_ub, hK_ub1⟩ :=
    polyak_choose_schedule_of_rate hAss (l := 1 / 5) (τ := 2 / 5) (q := 2 / 5) (p := 5 / 2)
      (r := -5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hρ₀ hμ₀ hρμ
      hγ1 hγLf hα₀ hαμ hβ0 hβ1 hCm_pos hε
  exact ⟨K, _, _, _, h1K, hb, hc,
    polyak_eps_kkt_of_bounds hAss horacle hiid hb (fun _ ↦ rfl) _ hK_pos
      ((hrate K h1K).1.trans
        ((mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans hK_rate))
      ((hfeas K h1K (hns K h1K)).trans
        ((mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans hK_rate)),
    hK_ub, hK_ub1⟩

end Corollary34

end Papers.arxiv_2605_29635

end
