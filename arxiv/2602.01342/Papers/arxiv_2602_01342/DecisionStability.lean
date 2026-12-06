module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Poushali Sengupta, Mayank Raikwar, Sabita
   Maharjan, Frank Eliassen, Yan Zhang, "Adaptive Quantum-Safe Cryptography for 6G Vehicular
   Networks via Context-Aware Optimization", arXiv:2602.01342v1, https://arxiv.org/abs/2602.01342,
   DOI: https://doi.org/10.14722/futureg.2026.240099. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_01342.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Decision Stability and Robustness Under Small Prediction Error

Formalization of Theorem 5.1 (**Decision Stability**, `main.tex:889-892`, proof
`main.tex:1406-1435`) and Lemma A.1 (**Robustness Under Small Prediction Error**,
`main.tex:1489-1492`, proof `main.tex:1495-1510`) of `arXiv:2602.01342v1`.

## Main results

* `Papers.arxiv_2602_01342.loss_lt_of_two_mul_lt_gap`: strict order preservation of candidate
  losses under the sharp condition `2 * K * ε < Δ_min`.
* `Papers.arxiv_2602_01342.robustness_under_small_prediction_error` and
  `robustness_under_small_prediction_error_minLossGap`: sharp repaired form of Lemma A.1 under
  `2 * K * ε < Δ_min` (showing `a_t = a⋆`).
* `Papers.arxiv_2602_01342.robustness_under_pairwise_lipschitz`: factor-of-1 variant when
  pairwise loss differences `x ↦ L(a, x) - L(b, x)` are `K_diff`-Lipschitz.
* `Papers.arxiv_2602_01342.decision_stability_on_interval`,
  `decision_stability_of_drift_ball`, and `decision_stability_one_step`: sharp repaired forms of
  Theorem 5.1 (**Decision Stability**) across context-stable intervals.
* `Papers.arxiv_2602_01342.counterexample_literal_robustness`,
  `counterexample_literal_decision_stability`, and `counterexample_boundary_equality`:
  counterexamples on a strictly positive `CostModel` satisfying (A1)–(A4) refuting the literal
  factor-of-1 bound `K * ε < Δ_min` and showing sharpness of `2 * K * ε < Δ_min`.
* `Papers.arxiv_2602_01342.decision_stability_nonvacuity`: unconditional non-degenerate 4-action
  joint-hypothesis witness over `EuclideanSpace ℝ (Fin 2)`.
-/

public section

namespace Papers.arxiv_2602_01342

open scoped NNReal

section Perturbation

variable {α E : Type*} [PseudoMetricSpace E]

/-- Under Assumption (A1) (`K`-Lipschitz loss) and Assumption (A3) (`dist xHat x ≤ ε`), the
predicted loss differs from the true loss by at most `K * ε` (`main.tex:1417, 1497`). -/
theorem abs_loss_sub_le {M : CostModel α E} {w : ObjectiveWeights} {a : α} {K : ℝ≥0}
    (hLip : LipschitzWith K (M.loss w a)) {xHat x : E} {ε : ℝ} (hErr : dist xHat x ≤ ε) :
    |M.loss w a xHat - M.loss w a x| ≤ (K : ℝ) * ε := by
  have h := hLip.dist_le_mul_of_le hErr
  rwa [Real.dist_eq] at h

/-- Under Assumption (A4) (`HasLossGap A L Δ` with `0 < Δ`), every finite nonempty candidate set
admits a unique strict minimizer `a⋆`. -/
theorem exists_isUniqueMinimizer_of_hasLossGap {A : Finset α} (hA : A.Nonempty) {L : α → ℝ}
    {Δ : ℝ} (hΔpos : 0 < Δ) (hGap : HasLossGap A L Δ) :
    ∃ aStar, IsUniqueMinimizer A L aStar := by
  obtain ⟨aStar, haStar⟩ := exists_isMinimizer hA L
  refine ⟨aStar, (isUniqueMinimizer_iff).mpr ⟨haStar.mem, fun b hb hne => ?_⟩⟩
  have hle : L aStar ≤ L b := haStar.le hb
  have hsep : Δ ≤ |L aStar - L b| := hGap.le_abs_sub haStar.mem hb hne.symm
  have habs : |L aStar - L b| = L b - L aStar := by
    rw [abs_of_nonpos (sub_nonpos.mpr hle)]
    ring
  linarith

/-- If every candidate loss is `K`-Lipschitz, `dist xHat x ≤ ε`, `HasLossGap A (L · x) Δ`, and
`2 * K * ε < Δ`, then the strict ordering of candidate losses is preserved between `x` and `xHat`
(repaired step of `main.tex:1424-1426`). -/
theorem loss_lt_of_two_mul_lt_gap {M : CostModel α E} {w : ObjectiveWeights} {A : Finset α}
    {K : ℝ≥0} (hLip : ∀ a ∈ A, LipschitzWith K (M.loss w a)) {xHat x : E} {ε Δ : ℝ}
    (hErr : dist xHat x ≤ ε) (hGap : HasLossGap A (fun a => M.loss w a x) Δ)
    (hCond : 2 * (K : ℝ) * ε < Δ) {a b : α} (ha : a ∈ A) (hb : b ∈ A)
    (hlt : M.loss w a x < M.loss w b x) :
    M.loss w a xHat < M.loss w b xHat := by
  have hne : a ≠ b := fun heq => by subst heq; exact lt_irrefl _ hlt
  have hsep : Δ ≤ |M.loss w a x - M.loss w b x| := hGap.le_abs_sub ha hb hne
  have habs : |M.loss w a x - M.loss w b x| = M.loss w b x - M.loss w a x := by
    rw [abs_of_neg (sub_neg.mpr hlt)]
    ring
  have haErr : |M.loss w a xHat - M.loss w a x| ≤ (K : ℝ) * ε :=
    abs_loss_sub_le (hLip a ha) hErr
  have hbErr : |M.loss w b xHat - M.loss w b x| ≤ (K : ℝ) * ε :=
    abs_loss_sub_le (hLip b hb) hErr
  have haUp : M.loss w a xHat ≤ M.loss w a x + (K : ℝ) * ε := by
    linarith [(abs_le.mp haErr).2]
  have hbDown : M.loss w b x - (K : ℝ) * ε ≤ M.loss w b xHat := by
    linarith [(abs_le.mp hbErr).1]
  linarith

/-- **Lemma A.1 (Robustness Under Small Prediction Error, repaired)** (`main.tex:1489-1492`):
under Assumptions (A1), (A3), and (A4) with the sharp condition `2 * K * ε < Δ`, the unique
oracle-optimal candidate `a⋆ = argmin_{a ∈ A} L(a, X_{t+1})` is also the unique minimizer of the
predicted loss `L(·, X̂_{t+1})`, so every APMOEA minimizer `a_t` equals `a⋆`. -/
theorem robustness_under_small_prediction_error {M : CostModel α E} {w : ObjectiveWeights}
    {A : Finset α} {K : ℝ≥0} (hLip : ∀ a ∈ A, LipschitzWith K (M.loss w a))
    {xHat x : E} {ε Δ : ℝ} (hErr : dist xHat x ≤ ε)
    (hGap : HasLossGap A (fun a => M.loss w a x) Δ) (hCond : 2 * (K : ℝ) * ε < Δ)
    {aStar aT : α}
    (hOracle : IsMinimizer A (fun a => M.loss w a x) aStar)
    (hApmoea : IsMinimizer A (fun a => M.loss w a xHat) aT) :
    IsUniqueMinimizer A (fun a => M.loss w a xHat) aStar ∧ aT = aStar := by
  have hε : 0 ≤ ε := dist_nonneg.trans hErr
  have hΔpos : 0 < Δ := by
    have hKε : 0 ≤ 2 * (K : ℝ) * ε := by positivity
    linarith
  have hUniqueTrue : IsUniqueMinimizer A (fun a => M.loss w a x) aStar := by
    obtain ⟨u, hu⟩ := exists_isUniqueMinimizer_of_hasLossGap ⟨aStar, hOracle.mem⟩ hΔpos hGap
    have heq : aStar = u := hu.eq_of_isMinimizer hOracle
    rwa [heq]
  have hUniqueHat : IsUniqueMinimizer A (fun a => M.loss w a xHat) aStar := by
    refine (isUniqueMinimizer_iff).mpr ⟨hOracle.mem, fun b hb hne => ?_⟩
    exact loss_lt_of_two_mul_lt_gap hLip hErr hGap hCond hOracle.mem hb
      (hUniqueTrue.lt hb hne)
  exact ⟨hUniqueHat, hUniqueHat.eq_of_isMinimizer hApmoea⟩

/-- Direct corollary of `robustness_under_small_prediction_error` formulated with the exact
minimum pairwise gap `minLossGap A hA (fun a => M.loss w a x)` (`main.tex:1421-1422`). -/
theorem robustness_under_small_prediction_error_minLossGap
    {M : CostModel α E} {w : ObjectiveWeights} {A : Finset α} (hA : A.offDiag.Nonempty)
    {K : ℝ≥0} (hLip : ∀ a ∈ A, LipschitzWith K (M.loss w a))
    {xHat x : E} {ε : ℝ} (hErr : dist xHat x ≤ ε)
    (hCond : 2 * (K : ℝ) * ε < minLossGap A hA (fun a => M.loss w a x))
    {aStar aT : α}
    (hOracle : IsMinimizer A (fun a => M.loss w a x) aStar)
    (hApmoea : IsMinimizer A (fun a => M.loss w a xHat) aT) :
    IsUniqueMinimizer A (fun a => M.loss w a xHat) aStar ∧ aT = aStar :=
  robustness_under_small_prediction_error hLip hErr (hasLossGap_minLossGap A hA _) hCond
    hOracle hApmoea

/-- Pairwise-difference Lipschitz refinement of Lemma A.1: if every pairwise loss difference
`x ↦ L(b, x) - L(a, x)` is `K_diff`-Lipschitz, then the factor-of-1 inequality `K_diff * ε < Δ`
suffices directly (note `K_diff ≤ 2 * K` in general). -/
theorem robustness_under_pairwise_lipschitz {M : CostModel α E} {w : ObjectiveWeights}
    {A : Finset α} {kDiff : ℝ≥0}
    (hDiffLip : ∀ a ∈ A, ∀ b ∈ A, LipschitzWith kDiff (fun y => M.loss w b y - M.loss w a y))
    {xHat x : E} {ε Δ : ℝ} (hErr : dist xHat x ≤ ε)
    (hGap : HasLossGap A (fun a => M.loss w a x) Δ) (hCond : (kDiff : ℝ) * ε < Δ)
    {aStar aT : α}
    (hOracle : IsMinimizer A (fun a => M.loss w a x) aStar)
    (hApmoea : IsMinimizer A (fun a => M.loss w a xHat) aT) :
    IsUniqueMinimizer A (fun a => M.loss w a xHat) aStar ∧ aT = aStar := by
  have hε : 0 ≤ ε := dist_nonneg.trans hErr
  have hΔpos : 0 < Δ := by
    have hKε : 0 ≤ (kDiff : ℝ) * ε := by positivity
    linarith
  have hUniqueTrue : IsUniqueMinimizer A (fun a => M.loss w a x) aStar := by
    obtain ⟨u, hu⟩ := exists_isUniqueMinimizer_of_hasLossGap ⟨aStar, hOracle.mem⟩ hΔpos hGap
    have heq : aStar = u := hu.eq_of_isMinimizer hOracle
    rwa [heq]
  have hUniqueHat : IsUniqueMinimizer A (fun a => M.loss w a xHat) aStar := by
    refine (isUniqueMinimizer_iff).mpr ⟨hOracle.mem, fun b hb hne => ?_⟩
    have hlt : M.loss w aStar x < M.loss w b x := hUniqueTrue.lt hb hne
    have hsep : Δ ≤ |M.loss w aStar x - M.loss w b x| := hGap.le_abs_sub hOracle.mem hb hne.symm
    have habs : |M.loss w aStar x - M.loss w b x| = M.loss w b x - M.loss w aStar x := by
      rw [abs_of_neg (sub_neg.mpr hlt)]
      ring
    have hpert :
        |(M.loss w b xHat - M.loss w aStar xHat) - (M.loss w b x - M.loss w aStar x)| ≤
          (kDiff : ℝ) * ε := by
      have h := (hDiffLip aStar hOracle.mem b hb).dist_le_mul_of_le hErr
      rwa [Real.dist_eq] at h
    have hlow : (M.loss w b x - M.loss w aStar x) - (kDiff : ℝ) * ε ≤
        M.loss w b xHat - M.loss w aStar xHat := by
      linarith [(abs_le.mp hpert).1]
    linarith
  exact ⟨hUniqueHat, hUniqueHat.eq_of_isMinimizer hApmoea⟩

/-- **Theorem 5.1 (Decision Stability on a context-stable interval, repaired)**
(`main.tex:889-892`):
if over an interval `I` the true oracle minimizer `a⋆` is invariant, each step has prediction
error `dist (xHat t) (xTrue t) ≤ ε`, and the loss gap satisfies `2 * K * ε < Δ`, then APMOEA
selects the same algorithm `a_t = a⋆` for every `t ∈ I`. -/
theorem decision_stability_on_interval {ι : Type*} {M : CostModel α E} {w : ObjectiveWeights}
    {A : Finset α} {K : ℝ≥0} (hLip : ∀ a ∈ A, LipschitzWith K (M.loss w a))
    {I : Set ι} {xTrue xHat : ι → E} {ε Δ : ℝ} {aStar : α} {aSel : ι → α}
    (hOracle : ∀ t ∈ I, IsMinimizer A (fun a => M.loss w a (xTrue t)) aStar)
    (hGap : ∀ t ∈ I, HasLossGap A (fun a => M.loss w a (xTrue t)) Δ)
    (hErr : ∀ t ∈ I, dist (xHat t) (xTrue t) ≤ ε)
    (hCond : 2 * (K : ℝ) * ε < Δ)
    (hApmoea : ∀ t ∈ I, IsMinimizer A (fun a => M.loss w a (xHat t)) (aSel t)) :
    (∀ t ∈ I, aSel t = aStar) ∧ (∀ t₁ ∈ I, ∀ t₂ ∈ I, aSel t₁ = aSel t₂) := by
  have hEq : ∀ t ∈ I, aSel t = aStar := fun t ht =>
    (robustness_under_small_prediction_error hLip (hErr t ht) (hGap t ht) hCond
      (hOracle t ht) (hApmoea t ht)).2
  exact ⟨hEq, fun t₁ ht₁ t₂ ht₂ => (hEq t₁ ht₁).trans (hEq t₂ ht₂).symm⟩

/-- **Theorem 5.1 (Decision Stability via metric drift ball, repaired)** (`main.tex:889-892`):
if over an interval `I` the true context stays within distance `ρ` of a reference context `x₀`,
prediction error is at most `ε`, and `2 * K * (ρ + ε) < Δ₀` where `Δ₀` is the loss gap at `x₀`,
then both the oracle minimizer and APMOEA's predicted selection stay constant and equal to the
unique reference minimizer `a⋆` for all `t ∈ I`. -/
theorem decision_stability_of_drift_ball {ι : Type*} {M : CostModel α E} {w : ObjectiveWeights}
    {A : Finset α} {K : ℝ≥0} (hLip : ∀ a ∈ A, LipschitzWith K (M.loss w a))
    {I : Set ι} {x₀ : E} {xTrue xHat : ι → E} {ρ ε Δ₀ : ℝ} {aStar : α} {aSel : ι → α}
    (hRef : IsMinimizer A (fun a => M.loss w a x₀) aStar)
    (hGap₀ : HasLossGap A (fun a => M.loss w a x₀) Δ₀)
    (hDrift : ∀ t ∈ I, dist (xTrue t) x₀ ≤ ρ)
    (hErr : ∀ t ∈ I, dist (xHat t) (xTrue t) ≤ ε)
    (hCond : 2 * (K : ℝ) * (ρ + ε) < Δ₀)
    (hApmoea : ∀ t ∈ I, IsMinimizer A (fun a => M.loss w a (xHat t)) (aSel t)) :
    (∀ t ∈ I, IsUniqueMinimizer A (fun a => M.loss w a (xTrue t)) aStar) ∧
      (∀ t ∈ I, aSel t = aStar) ∧
      (∀ t₁ ∈ I, ∀ t₂ ∈ I, aSel t₁ = aSel t₂) := by
  have hSel : ∀ t ∈ I, aSel t = aStar := by
    intro t ht
    have hDist : dist (xHat t) x₀ ≤ ρ + ε :=
      (dist_triangle (xHat t) (xTrue t) x₀).trans (add_le_add (hErr t ht) (hDrift t ht) |>
        fun h => by linarith)
    exact (robustness_under_small_prediction_error hLip hDist hGap₀ hCond
      hRef (hApmoea t ht)).2
  have hTrue : ∀ t ∈ I, IsUniqueMinimizer A (fun a => M.loss w a (xTrue t)) aStar := by
    intro t ht
    have hε : 0 ≤ ε := dist_nonneg.trans (hErr t ht)
    have hCondρ : 2 * (K : ℝ) * ρ < Δ₀ := by
      have hKε : 0 ≤ 2 * (K : ℝ) * ε := by positivity
      linarith
    obtain ⟨aT, haT⟩ := exists_isMinimizer ⟨aStar, hRef.mem⟩ (fun a => M.loss w a (xTrue t))
    exact (robustness_under_small_prediction_error hLip (hDrift t ht) hGap₀ hCondρ hRef haT).1
  exact ⟨hTrue, hSel, fun t₁ ht₁ t₂ ht₂ => (hSel t₁ ht₁).trans (hSel t₂ ht₂).symm⟩

/-- One-step stability under Assumptions (A2) (`dist xNext xCur ≤ δ`) and (A3)
(`dist xHatNext xNext ≤ ε`): when `2 * K * (δ + ε) < Δ`, APMOEA's predicted selection at `t + 1`
matches the oracle minimizer at `t`. -/
theorem decision_stability_one_step {M : CostModel α E} {w : ObjectiveWeights} {A : Finset α}
    {K : ℝ≥0} (hLip : ∀ a ∈ A, LipschitzWith K (M.loss w a))
    {xCur xNext xHatNext : E} {δ ε Δ : ℝ} {aStar aNext : α}
    (hCur : IsMinimizer A (fun a => M.loss w a xCur) aStar)
    (hGap : HasLossGap A (fun a => M.loss w a xCur) Δ)
    (hDrift : dist xNext xCur ≤ δ)
    (hErr : dist xHatNext xNext ≤ ε)
    (hCond : 2 * (K : ℝ) * (δ + ε) < Δ)
    (hPred : IsMinimizer A (fun a => M.loss w a xHatNext) aNext) :
    aNext = aStar := by
  have hDist : dist xHatNext xCur ≤ δ + ε := by
    have htri := dist_triangle xHatNext xNext xCur
    linarith
  exact (robustness_under_small_prediction_error hLip hDist hGap hCond hCur hPred).2

end Perturbation

section Counterexamples

/-- Clamping function `x ↦ max (-1) (min 1 x)`, which is `1`-Lipschitz everywhere on `ℝ` and
bounded in `[-1, 1]`. -/
private def clampUnit (x : ℝ) : ℝ :=
  max (-1) (min 1 x)

private theorem lipschitzWith_clampUnit : LipschitzWith 1 clampUnit :=
  (LipschitzWith.id.const_min (1 : ℝ)).const_max (-1 : ℝ)

private theorem clampUnit_eq_of_mem {x : ℝ} (hlo : -1 ≤ x) (hhi : x ≤ 1) :
    clampUnit x = x := by
  simp only [clampUnit, min_eq_right hhi, max_eq_right hlo]

private theorem clampUnit_neg_one_le (x : ℝ) : -1 ≤ clampUnit x :=
  le_max_left _ _

private theorem clampUnit_le_one (x : ℝ) : clampUnit x ≤ 1 :=
  max_le (by norm_num) (min_le_left _ _)

/-- Strictly positive objective weights `(1/2, 1/2, 1, 1)` used in the factor-of-2 counterexample.
-/
private noncomputable def cexWeights : ObjectiveWeights where
  wLat := 1 / 2
  wComp := 1 / 2
  wComm := 1
  wSec := 1

private theorem cexWeights_allPos : cexWeights.AllPos := by
  rw [ObjectiveWeights.allPos_iff]
  norm_num [cexWeights]

/-- Strictly positive 2-action cost model over `ℝ` where both `T_lat` and `C_comp` are `1`-Lipschitz
everywhere, `L(0, x) = 10 + clampUnit x`, and `L(1, x) = 11 - clampUnit x`. -/
private def cexModel : CostModel (Fin 2) ℝ where
  tEnc _ := 1
  tDec _ := 1
  tNet a x := if a = 0 then 8 + clampUnit x else 9 - clampUnit x
  cComp a x := if a = 0 then 10 + clampUnit x else 11 - clampUnit x
  sComm _ := 2
  sigmaSec _ := 2

private theorem cexModel_loss_zero (x : ℝ) :
    cexModel.loss cexWeights 0 x = 10 + clampUnit x := by
  simp only [CostModel.loss_eq, CostModel.latency_eq, cexModel, cexWeights, ↓reduceIte]
  ring

private theorem cexModel_loss_one (x : ℝ) :
    cexModel.loss cexWeights 1 x = 11 - clampUnit x := by
  simp only [CostModel.loss_eq, CostModel.latency_eq, cexModel, cexWeights,
    show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
  ring

private theorem cexModel_components_pos (a : Fin 2) (x : ℝ) :
    0 < cexModel.latency a x ∧ 0 < cexModel.cComp a x ∧
      0 < cexModel.sComm a ∧ 0 < cexModel.sigmaSec a := by
  have hlo := clampUnit_neg_one_le x
  have hhi := clampUnit_le_one x
  rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [CostModel.latency_eq, cexModel, ↓reduceIte] <;> linarith
  · refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [CostModel.latency_eq, cexModel, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte] <;>
      linarith

private theorem cexModel_lipschitz_components (a : Fin 2) :
    LipschitzWith 1 (cexModel.latency a) ∧ LipschitzWith 1 (cexModel.cComp a) := by
  have hclamp : ∀ x y, |clampUnit x - clampUnit y| ≤ |x - y| := by
    intro x y
    have h := lipschitzWith_clampUnit.dist_le_mul x y
    simpa [Real.dist_eq] using h
  rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
  · refine ⟨cexModel.lipschitzWith_latency 0 ?_, ?_⟩
    · rw [lipschitzWith_iff_dist_le_mul]
      intro x y
      have hsub : (8 + clampUnit x) - (8 + clampUnit y) = clampUnit x - clampUnit y := by ring
      simpa [cexModel, Real.dist_eq, hsub] using hclamp x y
    · rw [lipschitzWith_iff_dist_le_mul]
      intro x y
      have hsub : (10 + clampUnit x) - (10 + clampUnit y) = clampUnit x - clampUnit y := by ring
      simpa [cexModel, Real.dist_eq, hsub] using hclamp x y
  · refine ⟨cexModel.lipschitzWith_latency 1 ?_, ?_⟩
    · rw [lipschitzWith_iff_dist_le_mul]
      intro x y
      simp only [cexModel, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, Real.dist_eq,
        NNReal.coe_one, one_mul]
      rw [show (9 - clampUnit x) - (9 - clampUnit y) = -(clampUnit x - clampUnit y) by ring,
        abs_neg]
      exact hclamp x y
    · rw [lipschitzWith_iff_dist_le_mul]
      intro x y
      simp only [cexModel, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, Real.dist_eq,
        NNReal.coe_one, one_mul]
      rw [show (11 - clampUnit x) - (11 - clampUnit y) = -(clampUnit x - clampUnit y) by ring,
        abs_neg]
      exact hclamp x y

private theorem cexModel_lipschitz_loss (a : Fin 2) :
    LipschitzWith 1 (cexModel.loss cexWeights a) := by
  have h := cexModel.lipschitzWith_loss cexWeights a
    (cexModel_lipschitz_components a).1 (cexModel_lipschitz_components a).2
  have hK : CostModel.lossLipschitzConst cexWeights 1 1 = 1 := by
    ext
    simp [CostModel.coe_lossLipschitzConst, cexWeights]
    norm_num
  rwa [hK] at h

private theorem cexModel_hasLossGap_zero :
    HasLossGap (Finset.univ : Finset (Fin 2)) (fun a => cexModel.loss cexWeights a 0) 1 := by
  rw [hasLossGap_iff]
  intro a _ b _ hab
  have h01 : |cexModel.loss cexWeights 0 0 - cexModel.loss cexWeights 1 0| = 1 := by
    rw [cexModel_loss_zero, cexModel_loss_one, clampUnit_eq_of_mem (by norm_num) (by norm_num)]
    norm_num
  have h10 : |cexModel.loss cexWeights 1 0 - cexModel.loss cexWeights 0 0| = 1 := by
    rw [abs_sub_comm, h01]
  rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl <;>
    rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
  · exact absurd rfl hab
  · linarith
  · linarith
  · exact absurd rfl hab

/-- **Counterexample to literal Lemma A.1** (`main.tex:1489-1492`): under all standing assumptions
(A1)–(A4) (strictly positive weights and positive costs, uniform component Lipschitz constant `1`,
combined loss Lipschitz constant `K = 1`, exact gap `Δ_min = 1 > 0`, prediction error
`ε = 3/4` satisfying the literal condition `K * ε < Δ_min`), the unique oracle minimizer is `0`
while the unique APMOEA minimizer on the predicted context is `1 ≠ 0`. -/
theorem counterexample_literal_robustness :
    ∃ (M : CostModel (Fin 2) ℝ) (w : ObjectiveWeights) (A : Finset (Fin 2))
      (hA : A.offDiag.Nonempty) (K : ℝ≥0) (x xHat : ℝ) (ε : ℝ) (aStar aT : Fin 2),
      w.AllPos ∧
      (∀ a ∈ A, ∀ y, 0 < M.latency a y ∧ 0 < M.cComp a y ∧ 0 < M.sComm a ∧ 0 < M.sigmaSec a) ∧
      (∀ a ∈ A, LipschitzWith K (M.loss w a)) ∧
      dist xHat x ≤ ε ∧
      0 < minLossGap A hA (fun a => M.loss w a x) ∧
      (K : ℝ) * ε < minLossGap A hA (fun a => M.loss w a x) ∧
      IsUniqueMinimizer A (fun a => M.loss w a x) aStar ∧
      IsUniqueMinimizer A (fun a => M.loss w a xHat) aT ∧
      aT ≠ aStar := by
  let A : Finset (Fin 2) := Finset.univ
  have hA : A.offDiag.Nonempty :=
    ⟨(0, 1), Finset.mem_offDiag.mpr ⟨by simp [A], by simp [A], by decide⟩⟩
  have hgap : 1 ≤ minLossGap A hA (fun a => cexModel.loss cexWeights a 0) :=
    le_minLossGap_of_hasLossGap hA cexModel_hasLossGap_zero
  refine ⟨cexModel, cexWeights, A, hA, 1, 0, 3 / 4, 3 / 4, 0, 1,
    cexWeights_allPos, fun a _ y => cexModel_components_pos a y,
    fun a _ => cexModel_lipschitz_loss a, ?_, by linarith, by norm_num; linarith, ?_, ?_, by decide⟩
  · rw [Real.dist_eq]
    norm_num
  · rw [isUniqueMinimizer_iff]
    refine ⟨by simp [A], fun b _ hne => ?_⟩
    rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
    · exact absurd rfl hne
    · rw [cexModel_loss_zero, cexModel_loss_one, clampUnit_eq_of_mem (by norm_num) (by norm_num)]
      norm_num
  · rw [isUniqueMinimizer_iff]
    refine ⟨by simp [A], fun b _ hne => ?_⟩
    rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
    · rw [cexModel_loss_zero, cexModel_loss_one, clampUnit_eq_of_mem (by norm_num) (by norm_num)]
      norm_num
    · exact absurd rfl hne

/-- **Counterexample to literal Theorem 5.1** (`main.tex:889-892`): on a constant-context
(zero-drift, `δ = 0`) interval `t ∈ {0, 1}` with `K = 1`, `Δ_min = 1`, and prediction error
`ε = 3/4` satisfying `K * ε < Δ_min`, APMOEA's unique predicted minimizer switches from `0` at
`t = 0` to `1` at `t = 1`. -/
theorem counterexample_literal_decision_stability :
    ∃ (M : CostModel (Fin 2) ℝ) (w : ObjectiveWeights) (A : Finset (Fin 2))
      (K : ℝ≥0) (xTrue xHat : Fin 2 → ℝ) (ε Δ : ℝ) (aSel : Fin 2 → Fin 2),
      w.AllPos ∧
      (∀ a ∈ A, LipschitzWith K (M.loss w a)) ∧
      (∀ t₁ t₂, dist (xTrue t₁) (xTrue t₂) = 0) ∧
      (∀ t, dist (xHat t) (xTrue t) ≤ ε) ∧
      0 < Δ ∧
      (∀ t, HasLossGap A (fun a => M.loss w a (xTrue t)) Δ) ∧
      (K : ℝ) * ε < Δ ∧
      (∀ t, IsUniqueMinimizer A (fun a => M.loss w a (xHat t)) (aSel t)) ∧
      aSel 0 ≠ aSel 1 := by
  let A : Finset (Fin 2) := Finset.univ
  let xTrue : Fin 2 → ℝ := fun _ => 0
  let xHat : Fin 2 → ℝ := fun t => if t = 0 then 0 else 3 / 4
  let aSel : Fin 2 → Fin 2 := fun t => if t = 0 then 0 else 1
  refine ⟨cexModel, cexWeights, A, 1, xTrue, xHat, 3 / 4, 1, aSel,
    cexWeights_allPos, fun a _ => cexModel_lipschitz_loss a,
    fun _ _ => by simp [xTrue], ?_, by norm_num, fun _ => cexModel_hasLossGap_zero,
    by norm_num, ?_, by decide⟩
  · intro t
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simp only [xTrue, xHat, ↓reduceIte, Real.dist_eq]; norm_num
    · simp only [xTrue, xHat, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, Real.dist_eq]; norm_num
  · intro t
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · rw [isUniqueMinimizer_iff]
      refine ⟨by simp [A], fun b _ hne => ?_⟩
      rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
      · exact absurd rfl hne
      · simp only [xHat, aSel, ↓reduceIte]
        rw [cexModel_loss_zero, cexModel_loss_one, clampUnit_eq_of_mem (by norm_num) (by norm_num)]
        norm_num
    · rw [isUniqueMinimizer_iff]
      refine ⟨by simp [A], fun b _ hne => ?_⟩
      rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
      · simp only [xHat, aSel, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
        rw [cexModel_loss_zero, cexModel_loss_one, clampUnit_eq_of_mem (by norm_num) (by norm_num)]
        norm_num
      · exact absurd rfl hne

/-- Sharpness at the exact boundary `2 * K * ε = Δ_min`: with `K = 1`, `Δ_min = 1`, and
`ε = 1/2`, both algorithms attain equal predicted loss (`10.5`), so `1 ≠ 0` is also a minimizer
of `L(·, X̂)` while `0` is the unique oracle minimizer of `L(·, X)`. -/
theorem counterexample_boundary_equality :
    ∃ (M : CostModel (Fin 2) ℝ) (w : ObjectiveWeights) (A : Finset (Fin 2))
      (K : ℝ≥0) (x xHat : ℝ) (ε Δ : ℝ),
      w.AllPos ∧
      (∀ a ∈ A, LipschitzWith K (M.loss w a)) ∧
      dist xHat x ≤ ε ∧
      0 < Δ ∧
      HasLossGap A (fun a => M.loss w a x) Δ ∧
      2 * (K : ℝ) * ε = Δ ∧
      IsUniqueMinimizer A (fun a => M.loss w a x) 0 ∧
      IsMinimizer A (fun a => M.loss w a xHat) 1 := by
  let A : Finset (Fin 2) := Finset.univ
  refine ⟨cexModel, cexWeights, A, 1, 0, 1 / 2, 1 / 2, 1,
    cexWeights_allPos, fun a _ => cexModel_lipschitz_loss a,
    by rw [Real.dist_eq]; norm_num, by norm_num, cexModel_hasLossGap_zero, by norm_num, ?_, ?_⟩
  · rw [isUniqueMinimizer_iff]
    refine ⟨by simp [A], fun b _ hne => ?_⟩
    rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
    · exact absurd rfl hne
    · rw [cexModel_loss_zero, cexModel_loss_one, clampUnit_eq_of_mem (by norm_num) (by norm_num)]
      norm_num
  · rw [isMinimizer_iff]
    refine ⟨by simp [A], fun b _ => ?_⟩
    rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
    · rw [cexModel_loss_zero, cexModel_loss_one, clampUnit_eq_of_mem (by norm_num) (by norm_num)]
      norm_num
    · exact le_rfl

end Counterexamples

section Nonvacuity

/-- Non-degenerate 4-profile PQC cost model (Kyber, Dilithium, McEliece, SPHINCS+) over
`EuclideanSpace ℝ (Fin 2)` (representing speed and SNR variations). -/
private noncomputable def witnessModel : CostModel (Fin 4) (EuclideanSpace ℝ (Fin 2)) where
  tEnc a := match a with
    | 0 => 1 / 4
    | 1 => 2 / 5
    | 2 => 1 / 20
    | 3 => 9 / 10
  tDec a := match a with
    | 0 => 7 / 20
    | 1 => 9 / 20
    | 2 => 3 / 50
    | 3 => 11 / 10
  tNet a x := match a with
    | 0 => 1 + (1 / 2) * x 0
    | 1 => 2 + (1 / 2) * x 0
    | 2 => 4 + (1 / 2) * x 0
    | 3 => 6 + (1 / 2) * x 0
  cComp a x := match a with
    | 0 => 1 + (1 / 2) * x 1
    | 1 => 2 + (1 / 2) * x 1
    | 2 => 3 + (1 / 2) * x 1
    | 3 => 5 + (1 / 2) * x 1
  sComm a := match a with
    | 0 => 2
    | 1 => 4
    | 2 => 240
    | 3 => 17
  sigmaSec a := match a with
    | 0 => 128
    | 1 => 128
    | 2 => 128
    | 3 => 128

private theorem lipschitzWith_coord_half (i : Fin 2) (c : ℝ) :
    LipschitzWith (1 / 2 : ℝ≥0) (fun x : EuclideanSpace ℝ (Fin 2) => c + (1 / 2) * x i) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  have hproj : |x i - y i| ≤ dist x y := by
    have h := PiLp.norm_apply_le (x - y) i
    simpa [dist_eq_norm, Real.norm_eq_abs] using h
  have hsub : (c + 1 / 2 * x i) - (c + 1 / 2 * y i) = (1 / 2) * (x i - y i) := by ring
  rw [Real.dist_eq, hsub, abs_mul]
  have hhalf : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
  rw [hhalf]
  push_cast
  linarith

/-- Unconditional non-degenerate joint-hypothesis witness for Theorem 5.1
(`decision_stability_of_drift_ball`) and Lemma A.1
(`robustness_under_small_prediction_error`) on 4 PQC profiles over
`EuclideanSpace ℝ (Fin 2)` with genuinely varying contexts and nonzero prediction errors. -/
theorem decision_stability_nonvacuity :
    ∃ (M : CostModel (Fin 4) (EuclideanSpace ℝ (Fin 2))) (w : ObjectiveWeights)
      (A : Finset (Fin 4)) (hA : A.offDiag.Nonempty) (K : ℝ≥0)
      (x₀ : EuclideanSpace ℝ (Fin 2)) (xTrue xHat : ℕ → EuclideanSpace ℝ (Fin 2))
      (ρ ε Δ₀ : ℝ) (aStar : Fin 4),
      w.AllPos ∧
      A.card = 4 ∧
      (∀ a ∈ A, LipschitzWith K (M.loss w a)) ∧
      IsMinimizer A (fun a => M.loss w a x₀) aStar ∧
      0 < Δ₀ ∧
      HasLossGap A (fun a => M.loss w a x₀) Δ₀ ∧
      Δ₀ ≤ minLossGap A hA (fun a => M.loss w a x₀) ∧
      xTrue 0 ≠ xTrue 1 ∧
      (∀ t, xHat t ≠ xTrue t) ∧
      (∀ t, dist (xTrue t) x₀ ≤ ρ) ∧
      (∀ t, dist (xHat t) (xTrue t) ≤ ε) ∧
      2 * (K : ℝ) * (ρ + ε) < Δ₀ ∧
      (∀ t, IsUniqueMinimizer A (fun a => M.loss w a (xHat t)) aStar) := by
  let w : ObjectiveWeights := ⟨1, 1, 1 / 2, 1 / 128⟩
  let A : Finset (Fin 4) := Finset.univ
  have hA : A.offDiag.Nonempty :=
    ⟨(0, 1), Finset.mem_offDiag.mpr ⟨by simp [A], by simp [A], by decide⟩⟩
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 / 16 : ℝ)
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 / 16 : ℝ)
  let xTrue : ℕ → EuclideanSpace ℝ (Fin 2) := fun t => if t % 2 = 0 then x₀ else x₀ + e0
  let xHat : ℕ → EuclideanSpace ℝ (Fin 2) := fun t => xTrue t + e1
  have hNormE0 : ‖e0‖ = 1 / 16 := by
    rw [EuclideanSpace.norm_eq]
    simp [e0]
  have hNormE1 : ‖e1‖ = 1 / 16 := by
    rw [EuclideanSpace.norm_eq]
    simp [e1]
  have hLip : ∀ a ∈ A, LipschitzWith 1 (witnessModel.loss w a) := by
    intro a _
    have hLat : LipschitzWith (1 / 2 : ℝ≥0) (witnessModel.latency a) := by
      refine witnessModel.lipschitzWith_latency a ?_
      rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 by omega) with rfl | rfl | rfl | rfl
      · exact lipschitzWith_coord_half 0 1
      · exact lipschitzWith_coord_half 0 2
      · exact lipschitzWith_coord_half 0 4
      · exact lipschitzWith_coord_half 0 6
    have hComp : LipschitzWith (1 / 2 : ℝ≥0) (witnessModel.cComp a) := by
      rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 by omega) with rfl | rfl | rfl | rfl
      · exact lipschitzWith_coord_half 1 1
      · exact lipschitzWith_coord_half 1 2
      · exact lipschitzWith_coord_half 1 3
      · exact lipschitzWith_coord_half 1 5
    have h := witnessModel.lipschitzWith_loss w a hLat hComp
    have hK : CostModel.lossLipschitzConst w (1 / 2) (1 / 2) = 1 := by
      ext
      simp [CostModel.coe_lossLipschitzConst, w]
      norm_num
    rwa [hK] at h
  have hVal0 : witnessModel.loss w 0 x₀ = 13 / 5 := by
    simp [CostModel.loss_eq, CostModel.latency_eq, witnessModel, w, x₀]; norm_num
  have hVal1 : witnessModel.loss w 1 x₀ = 117 / 20 := by
    simp [CostModel.loss_eq, CostModel.latency_eq, witnessModel, w, x₀]; norm_num
  have hVal2 : witnessModel.loss w 2 x₀ = 12611 / 100 := by
    simp [CostModel.loss_eq, CostModel.latency_eq, witnessModel, w, x₀]; norm_num
  have hVal3 : witnessModel.loss w 3 x₀ = 41 / 2 := by
    simp [CostModel.loss_eq, CostModel.latency_eq, witnessModel, w, x₀]; norm_num
  have hMin0 : IsMinimizer A (fun a => witnessModel.loss w a x₀) 0 := by
    rw [isMinimizer_iff]
    refine ⟨by simp [A], fun b _ => ?_⟩
    rcases (show b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 by omega) with rfl | rfl | rfl | rfl
    · exact le_rfl
    · rw [hVal0, hVal1]; norm_num
    · rw [hVal0, hVal2]; norm_num
    · rw [hVal0, hVal3]; norm_num
  have hGap : HasLossGap A (fun a => witnessModel.loss w a x₀) 1 := by
    rw [hasLossGap_iff]
    intro a _ b _ hab
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 by omega) with rfl | rfl | rfl | rfl <;>
      rcases (show b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 by omega) with rfl | rfl | rfl | rfl
    · exact absurd rfl hab
    · rw [hVal0, hVal1]; norm_num
    · rw [hVal0, hVal2]; norm_num
    · rw [hVal0, hVal3]; norm_num
    · rw [hVal1, hVal0]; norm_num
    · exact absurd rfl hab
    · rw [hVal1, hVal2]; norm_num
    · rw [hVal1, hVal3]; norm_num
    · rw [hVal2, hVal0]; norm_num
    · rw [hVal2, hVal1]; norm_num
    · exact absurd rfl hab
    · rw [hVal2, hVal3]; norm_num
    · rw [hVal3, hVal0]; norm_num
    · rw [hVal3, hVal1]; norm_num
    · rw [hVal3, hVal2]; norm_num
    · exact absurd rfl hab
  have hDrift : ∀ t, dist (xTrue t) x₀ ≤ 1 / 8 := by
    intro t
    by_cases ht : t % 2 = 0
    · simp only [xTrue, ht, ↓reduceIte, dist_self]; norm_num
    · simp only [xTrue, ht, ↓reduceIte, dist_eq_norm, add_sub_cancel_left, hNormE0]; norm_num
  have hErr : ∀ t, dist (xHat t) (xTrue t) ≤ 1 / 8 := by
    intro t
    simp only [xHat, dist_eq_norm, add_sub_cancel_left, hNormE1]
    norm_num
  have hTrueNe : xTrue 0 ≠ xTrue 1 := by
    intro heq
    have h0 : (xTrue 0) 0 = (xTrue 1) 0 := congrArg (fun v => v 0) heq
    simp [xTrue, x₀, e0] at h0
  have hHatNe : ∀ t, xHat t ≠ xTrue t := by
    intro t heq
    have h1 : (xHat t) 1 = (xTrue t) 1 := congrArg (fun v => v 1) heq
    have h2 : (xTrue t) 1 + e1 1 = (xTrue t) 1 := by
      simpa only [xHat, PiLp.add_apply] using h1
    have h3 : e1 1 = 0 := by linarith
    simp [e1] at h3
  refine ⟨witnessModel, w, A, hA, 1, x₀, xTrue, xHat, 1 / 8, 1 / 8, 1, 0,
    by rw [ObjectiveWeights.allPos_iff]; norm_num [w], by simp [A], hLip, hMin0,
    by norm_num, hGap, le_minLossGap_of_hasLossGap hA hGap, hTrueNe, hHatNe, hDrift, hErr,
    by norm_num, ?_⟩
  intro t
  have hDist : dist (xHat t) x₀ ≤ 1 / 8 + 1 / 8 := by
    have htri := dist_triangle (xHat t) (xTrue t) x₀
    linarith [hErr t, hDrift t]
  obtain ⟨aT, haT⟩ :=
    exists_isMinimizer (A := A) ⟨0, Finset.mem_univ 0⟩ (fun a => witnessModel.loss w a (xHat t))
  exact (robustness_under_small_prediction_error hLip hDist hGap (by norm_num) hMin0 haT).1

end Nonvacuity

end Papers.arxiv_2602_01342
