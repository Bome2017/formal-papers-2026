module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yassine Maziane, Ammar Mahran, Artavazd
   Maranjyan, Peter Richtárik, "LOSCAR-SGD: Local SGD with Communication-Computation Overlap and
   Delay-Corrected Sparse Model Averaging", arXiv:2605.20866 (v1),
   https://arxiv.org/abs/2605.20866. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2605_20866.Convergence
public import Papers.arxiv_2605_20866.Counterexample

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Repaired Round and Wall-Clock Time Complexity for LOSCAR-SGD

Formalizes the sharp repaired Corollary 4.2 (`\label{corollary:time_complexity}`,
`draft.tex:762-776` and `2183-2212`) with the corrected $1 / \varepsilon^2$ variance-term
scaling, the uniform random round-selection probability space `randomRoundMeasure`, the repaired
round-complexity and wall-clock time-complexity bounds, and the uniform-random-round corollary
of the literal `ε`-denominator counterexample (`arXiv:2605.20866v1`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Effective drift and repaired stepsize**: `effectiveDriftX`, `repairedStepsize`,
  `repairedStepsize_pos`, `repairedStepsize_le_base`, `repairedStepsize_variance_term_le`,
  `repairedStepsize_drift_term_le`, `inv_repairedStepsize_le`.
- **Uniform random round selection**: `randomRoundMeasure`,
  `isProbabilityMeasure_randomRoundMeasure`, `integral_randomRoundMeasure`,
  `integral_randomRoundMeasure_eq_range`.
- **Repaired Corollary 4.2**: `repaired_round_complexity_rate`,
  `repaired_wall_clock_time_complexity`.
- **Uniform-random-round counterexample corollary**:
  `not_literal_corollary_time_complexity_randomRound`.

## Source correspondence

Anchored to `draft.tex` (`arXiv:2605.20866v1`):
- `Corollary 4.2` (`\label{corollary:time_complexity}`, `draft.tex:762-776`, `2183-2212`,
  repaired with `ε^2` denominator in the variance term):
  `effectiveDriftX`, `repairedStepsize`, `randomRoundMeasure`, `repaired_round_complexity_rate`,
  `repaired_wall_clock_time_complexity`.
- Literal `ε`-denominator counterexample
  (`Counterexample.not_literal_corollary_time_complexity`):
  `not_literal_corollary_time_complexity_randomRound`.

## Formalization Notes

Documents the repaired $\varepsilon^2$ variance-term denominator for Corollary 4.2
(see `README.md#formalization-notes`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace Papers.arxiv_2605_20866

/-! ### Effective drift constant `X` -/

/-- Effective drift quantity
$X = \Psi_H + H_{\max} \frac{B S_N + D S_Q}{1 - c}$ controlling the round and wall-clock time
complexity bounds. -/
def effectiveDriftX (n d K : ℕ) (τWorker : Fin n → ℕ) (M ζ : ℕ) (α β : ℝ) : ℝ :=
  psiDrift (totalLocalSteps τWorker M ζ) +
    (maxSteps (totalLocalSteps τWorker M ζ) : ℝ) *
      ((preCommCoeff d K α β * sumSqSteps (preCommSteps τWorker M) +
        overlapCoeff d K β * sumSqSteps (overlapSteps τWorker ζ)) /
       (1 - disagreementDecay d K α β))

theorem effectiveDriftX_def (n d K : ℕ) (τWorker : Fin n → ℕ) (M ζ : ℕ) (α β : ℝ) :
    effectiveDriftX n d K τWorker M ζ α β =
      psiDrift (totalLocalSteps τWorker M ζ) +
        (maxSteps (totalLocalSteps τWorker M ζ) : ℝ) *
          ((preCommCoeff d K α β * sumSqSteps (preCommSteps τWorker M) +
            overlapCoeff d K β * sumSqSteps (overlapSteps τWorker ζ)) /
           (1 - disagreementDecay d K α β)) := by
  rw [effectiveDriftX]

/-- Nonnegativity of `effectiveDriftX` when `1 ≤ K ≤ d`, `α, β > 0`, and `c < 1`. -/
theorem effectiveDriftX_nonneg {n d K : ℕ} (τWorker : Fin n → ℕ) (M ζ : ℕ) {α β : ℝ}
    (hK_pos : 1 ≤ K) (hKd : K ≤ d) (hα : 0 < α) (hβ : 0 < β)
    (hc : disagreementDecay d K α β < 1) :
    0 ≤ effectiveDriftX n d K τWorker M ζ α β := by
  rw [effectiveDriftX_def]
  have hpsi := psiDrift_nonneg (totalLocalSteps τWorker M ζ)
  have hB := preCommCoeff_nonneg hK_pos hKd hα hβ
  have hD := overlapCoeff_nonneg hK_pos hKd hβ
  have hSN := sumSqSteps_nonneg (preCommSteps τWorker M)
  have hSQ := sumSqSteps_nonneg (overlapSteps τWorker ζ)
  have h1c : 0 < 1 - disagreementDecay d K α β := sub_pos.mpr hc
  positivity

/-! ### Repaired optimal stepsize `η` -/

/-- Repaired balanced constant stepsize
$\hat\eta = \min\{\frac{1}{8 L H_{\max}}, \frac{\varepsilon n}{16 L \sigma^2},
\frac{\sqrt{\varepsilon n \bar H}}{2 \sqrt{6} L G \sqrt{X}}\}$,
treating the variance (resp. drift) branch as $+\infty$ when $\sigma = 0$ (resp. $X \le 0$). -/
def repairedStepsize (n : ℕ) (L σ G X Hbar Hmax ε : ℝ) : ℝ :=
  let base := 1 / (8 * L * Hmax)
  let termSigma := if σ = 0 then base else min base (ε * (n : ℝ) / (16 * L * σ ^ 2))
  if X ≤ 0 then termSigma
  else min termSigma
    (Real.sqrt (ε * (n : ℝ) * Hbar) / (2 * Real.sqrt 6 * L * G * Real.sqrt X))

theorem repairedStepsize_def (n : ℕ) (L σ G X Hbar Hmax ε : ℝ) :
    repairedStepsize n L σ G X Hbar Hmax ε =
      let base := 1 / (8 * L * Hmax)
      let termSigma := if σ = 0 then base else min base (ε * (n : ℝ) / (16 * L * σ ^ 2))
      if X ≤ 0 then termSigma
      else min termSigma
        (Real.sqrt (ε * (n : ℝ) * Hbar) / (2 * Real.sqrt 6 * L * G * Real.sqrt X)) := by
  rw [repairedStepsize]

private lemma inv_min_le_add {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (min a b)⁻¹ ≤ a⁻¹ + b⁻¹ := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab]; linarith [inv_nonneg.mpr hb.le]
  · rw [min_eq_right hba]; linarith [inv_nonneg.mpr ha.le]

/-- Positivity of `repairedStepsize` under positive worker count and problem constants. -/
theorem repairedStepsize_pos (n : ℕ) (L σ G X Hbar Hmax ε : ℝ) (hn : 1 ≤ n) (hL : 0 < L)
    (hG : 0 < G) (hHbar : 0 < Hbar) (hHmax : 0 < Hmax) (hε : 0 < ε) :
    0 < repairedStepsize n L σ G X Hbar Hmax ε := by
  rw [repairedStepsize_def]
  dsimp only
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  split_ifs with hX hσ
  · positivity
  · exact lt_min (by positivity) (div_pos (mul_pos hε hn_pos) (by positivity))
  · have : 0 < X := lt_of_not_ge hX
    exact lt_min (by positivity) (div_pos (Real.sqrt_pos.mpr (by positivity)) (by positivity))
  · have : 0 < X := lt_of_not_ge hX
    exact lt_min (lt_min (by positivity) (div_pos (mul_pos hε hn_pos) (by positivity)))
      (div_pos (Real.sqrt_pos.mpr (by positivity)) (by positivity))

/-- Upper bound on `repairedStepsize` by the base stability stepsize `1 / (8 * L * Hmax)`. -/
theorem repairedStepsize_le_base (n : ℕ) (L σ G X Hbar Hmax ε : ℝ) :
    repairedStepsize n L σ G X Hbar Hmax ε ≤ 1 / (8 * L * Hmax) := by
  rw [repairedStepsize_def]
  dsimp only
  split_ifs <;> simp

/-- Variance-term bound `4 * L * η * σ^2 / n ≤ ε / 4` for `η = repairedStepsize ...`. -/
theorem repairedStepsize_variance_term_le (n : ℕ) (L σ G X Hbar Hmax ε : ℝ)
    (hn : 1 ≤ n) (hL : 0 < L) (hε : 0 < ε) :
    4 * L * repairedStepsize n L σ G X Hbar Hmax ε * σ ^ 2 / (n : ℝ) ≤ ε / 4 := by
  by_cases hσ : σ = 0
  · simp only [hσ, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div]
    linarith
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hη_le : repairedStepsize n L σ G X Hbar Hmax ε ≤ ε * (n : ℝ) / (16 * L * σ ^ 2) := by
      rw [repairedStepsize_def]
      dsimp only
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hσ]
      split_ifs
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (min_le_right _ _)
    have hcoeff_nn : 0 ≤ 4 * L * σ ^ 2 / (n : ℝ) := by positivity
    calc
      4 * L * repairedStepsize n L σ G X Hbar Hmax ε * σ ^ 2 / (n : ℝ) =
          repairedStepsize n L σ G X Hbar Hmax ε * (4 * L * σ ^ 2 / (n : ℝ)) := by ring
      _ ≤ (ε * (n : ℝ) / (16 * L * σ ^ 2)) * (4 * L * σ ^ 2 / (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hη_le hcoeff_nn
      _ = ε / 4 := by field_simp [hL.ne', hσ, hn_pos.ne']; ring

/-- Drift-term bound `6 * L^2 * η^2 * G^2 * X / (n * Hbar) ≤ ε / 4` for
`η = repairedStepsize ...`. -/
theorem repairedStepsize_drift_term_le (n : ℕ) (L σ G X Hbar Hmax ε : ℝ)
    (hn : 1 ≤ n) (hL : 0 < L) (hG : 0 < G) (hHbar : 0 < Hbar) (hHmax : 0 < Hmax) (hε : 0 < ε) :
    6 * L ^ 2 * (repairedStepsize n L σ G X Hbar Hmax ε) ^ 2 * G ^ 2 * X /
        ((n : ℝ) * Hbar) ≤ ε / 4 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  by_cases hX : X ≤ 0
  · have hcoeff_nn :
        0 ≤ 6 * L ^ 2 * (repairedStepsize n L σ G X Hbar Hmax ε) ^ 2 * G ^ 2 /
          ((n : ℝ) * Hbar) := by positivity
    have hle_zero :
        6 * L ^ 2 * (repairedStepsize n L σ G X Hbar Hmax ε) ^ 2 * G ^ 2 * X /
          ((n : ℝ) * Hbar) ≤ 0 := by
      rw [show 6 * L ^ 2 * (repairedStepsize n L σ G X Hbar Hmax ε) ^ 2 * G ^ 2 * X /
          ((n : ℝ) * Hbar) =
          (6 * L ^ 2 * (repairedStepsize n L σ G X Hbar Hmax ε) ^ 2 * G ^ 2 /
            ((n : ℝ) * Hbar)) * X by ring]
      exact mul_nonpos_of_nonneg_of_nonpos hcoeff_nn hX
    linarith
  · rw [not_le] at hX
    have hη_pos := repairedStepsize_pos n L σ G X Hbar Hmax ε hn hL hG hHbar hHmax hε
    have hη_le :
        repairedStepsize n L σ G X Hbar Hmax ε ≤
          Real.sqrt (ε * (n : ℝ) * Hbar) / (2 * Real.sqrt 6 * L * G * Real.sqrt X) := by
      rw [repairedStepsize_def]
      dsimp only
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hX)]
      exact min_le_right _ _
    have hsq_eq :
        (Real.sqrt (ε * (n : ℝ) * Hbar) / (2 * Real.sqrt 6 * L * G * Real.sqrt X)) ^ 2 =
          ε * (n : ℝ) * Hbar / (24 * L ^ 2 * G ^ 2 * X) := by
      rw [div_pow, Real.sq_sqrt (by positivity), mul_pow, mul_pow, mul_pow, mul_pow,
        Real.sq_sqrt (by norm_num), Real.sq_sqrt hX.le]
      ring
    have hcoeff_nn : 0 ≤ 6 * L ^ 2 * G ^ 2 * X / ((n : ℝ) * Hbar) := by positivity
    calc
      6 * L ^ 2 * (repairedStepsize n L σ G X Hbar Hmax ε) ^ 2 * G ^ 2 * X / ((n : ℝ) * Hbar) =
          (repairedStepsize n L σ G X Hbar Hmax ε) ^ 2 *
            (6 * L ^ 2 * G ^ 2 * X / ((n : ℝ) * Hbar)) := by ring
      _ ≤ (ε * (n : ℝ) * Hbar / (24 * L ^ 2 * G ^ 2 * X)) *
            (6 * L ^ 2 * G ^ 2 * X / ((n : ℝ) * Hbar)) :=
        mul_le_mul_of_nonneg_right
          ((pow_le_pow_left₀ hη_pos.le hη_le 2).trans_eq hsq_eq) hcoeff_nn
      _ = ε / 4 := by field_simp [hL.ne', hG.ne', hX.ne', hn_pos.ne', hHbar.ne']; ring

/-- Reciprocal upper bound on `repairedStepsize` as the sum of its three branch reciprocals. -/
theorem inv_repairedStepsize_le (n : ℕ) (L σ G X Hbar Hmax ε : ℝ)
    (hn : 1 ≤ n) (hL : 0 < L) (hG : 0 < G) (hHbar : 0 < Hbar) (hHmax : 0 < Hmax) (hε : 0 < ε) :
    (repairedStepsize n L σ G X Hbar Hmax ε)⁻¹ ≤
      8 * L * Hmax + 16 * L * σ ^ 2 / (ε * (n : ℝ)) +
        2 * Real.sqrt 6 * L * G * Real.sqrt X / Real.sqrt (ε * (n : ℝ) * Hbar) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [repairedStepsize_def]
  dsimp only
  have hbase_pos : 0 < 1 / (8 * L * Hmax) := by positivity
  have hbase_inv : (1 / (8 * L * Hmax))⁻¹ = 8 * L * Hmax := by rw [one_div, inv_inv]
  by_cases hX : X ≤ 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hX h, Real.sqrt_eq_zero'.mpr hX, mul_zero, zero_div,
      add_zero]
    by_cases hσ : σ = 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hσ h, hbase_inv, hσ]; norm_num
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hσ]
      have hs_pos : 0 < ε * (n : ℝ) / (16 * L * σ ^ 2) :=
        div_pos (mul_pos hε hn_pos) (by positivity)
      simpa only [hbase_inv, inv_div] using inv_min_le_add hbase_pos hs_pos
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hX]
    rw [not_le] at hX
    set termX := Real.sqrt (ε * (n : ℝ) * Hbar) / (2 * Real.sqrt 6 * L * G * Real.sqrt X)
    have htermX_pos : 0 < termX := by positivity
    have htermX_inv :
        termX⁻¹ = 2 * Real.sqrt 6 * L * G * Real.sqrt X / Real.sqrt (ε * (n : ℝ) * Hbar) := by
      dsimp [termX]; rw [inv_div]
    by_cases hσ : σ = 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hσ h, hσ]
      have hle := inv_min_le_add hbase_pos htermX_pos
      rw [hbase_inv, htermX_inv] at hle
      simpa using hle
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hσ]
      have hs_pos : 0 < ε * (n : ℝ) / (16 * L * σ ^ 2) :=
        div_pos (mul_pos hε hn_pos) (by positivity)
      have h1 := inv_min_le_add (lt_min hbase_pos hs_pos) htermX_pos
      have h2 := inv_min_le_add hbase_pos hs_pos
      rw [hbase_inv, inv_div] at h2
      linarith

/-! ### Uniform random round index `randomRoundMeasure` -/

/-- Joint probability space `P × Uniform(Fin R)` modeling the algorithmic randomness together
with an independent uniformly sampled output round index $\hat r \in \{0, \dots, R - 1\}$. -/
def randomRoundMeasure {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (R : ℕ) (hR : 1 ≤ R) :
    Measure (Ω × Fin R) :=
  P.prod
    (PMF.ofFintype (fun _ : Fin R ↦ ((R : ENNReal))⁻¹) (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (by omega))
        (ENNReal.natCast_ne_top R))).toMeasure

theorem randomRoundMeasure_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (R : ℕ)
    (hR : 1 ≤ R) :
    randomRoundMeasure P R hR =
      P.prod
        (PMF.ofFintype (fun _ : Fin R ↦ ((R : ENNReal))⁻¹) (by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (by omega))
            (ENNReal.natCast_ne_top R))).toMeasure := by
  rw [randomRoundMeasure]

/-- Probability-measure instance for `randomRoundMeasure P R hR` when `P` is a probability
measure. -/
instance instIsProbabilityMeasureRandomRoundMeasure {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (R : ℕ) (hR : 1 ≤ R) :
    IsProbabilityMeasure (randomRoundMeasure P R hR) := by
  rw [randomRoundMeasure_def]; infer_instance

/-- Explicit theorem witnessing that `randomRoundMeasure P R hR` is a probability measure. -/
theorem isProbabilityMeasure_randomRoundMeasure {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (R : ℕ) (hR : 1 ≤ R) :
    IsProbabilityMeasure (randomRoundMeasure P R hR) :=
  inferInstance

/-- Expectation under `randomRoundMeasure P R hR` equals the uniform average over `Fin R` of
the `P`-expectations. -/
theorem integral_randomRoundMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {R : ℕ} (hR : 1 ≤ R)
    {F : Ω → Fin R → ℝ} (hF : ∀ r, Integrable (fun ω ↦ F ω r) P) :
    ∫ p : Ω × Fin R, F p.1 p.2 ∂(randomRoundMeasure P R hR) =
      (1 / (R : ℝ)) * ∑ r : Fin R, ∫ ω, F ω r ∂P := by
  let pR : PMF (Fin R) := PMF.ofFintype (fun _ : Fin R ↦ ((R : ENNReal))⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top R))
  let ν : Measure (Fin R) := pR.toMeasure
  have hsm_all : ∀ r : Fin R, ∃ g : Ω → ℝ, StronglyMeasurable g ∧ (fun ω ↦ F ω r) =ᵐ[P] g :=
    fun r ↦ ⟨(hF r).aestronglyMeasurable.mk _,
      (hF r).aestronglyMeasurable.stronglyMeasurable_mk, (hF r).aestronglyMeasurable.ae_eq_mk⟩
  choose g hg_sm hg_ae using hsm_all
  let G : Ω × Fin R → ℝ := fun p ↦ ∑ r : Fin R, if p.2 = r then g r p.1 else 0
  have hG_sm : StronglyMeasurable G := by
    have hsum : G = ∑ r ∈ (Finset.univ : Finset (Fin R)),
        fun p : Ω × Fin R ↦ if p.2 = r then g r p.1 else 0 := by
      ext p; simp only [G, Finset.sum_apply]
    rw [hsum]
    exact Finset.stronglyMeasurable_sum (Finset.univ : Finset (Fin R)) fun r _ ↦
      StronglyMeasurable.ite ((measurableSet_singleton r).preimage measurable_snd)
        ((hg_sm r).comp_measurable measurable_fst) stronglyMeasurable_const
  have hG_eq : ∀ p : Ω × Fin R, G p = g p.2 p.1 := fun p ↦ by
    dsimp [G]
    rw [Finset.sum_eq_single p.2]
    · simp
    · intro r _ hr; rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hr]
    · exact fun hm ↦ absurd (Finset.mem_univ p.2) hm
  have h_ae_prod : (fun p : Ω × Fin R ↦ F p.1 p.2) =ᵐ[P.prod ν] G := by
    rw [Filter.EventuallyEq, ae_iff]
    let N : Set Ω := {ω : Ω | ¬ ∀ r : Fin R, F ω r = g r ω}
    have hN : P N = 0 := ae_iff.mp (ae_all_iff.mpr hg_ae)
    have hsub : {p : Ω × Fin R | ¬ F p.1 p.2 = G p} ⊆ N ×ˢ Set.univ := fun p hp ↦
      ⟨fun hall ↦ hp (by rw [hG_eq p]; exact hall p.2), Set.mem_univ _⟩
    exact measure_mono_null hsub (by rw [Measure.prod_prod, hN, zero_mul])
  have hν_real : ∀ r : Fin R, ν.real {r} = (R : ℝ)⁻¹ := fun r ↦ by
    rw [measureReal_def, PMF.toMeasure_apply_singleton pR r (MeasurableSet.singleton r)]
    simp [pR]
  have hint_prod : Integrable (fun p : Ω × Fin R ↦ F p.1 p.2) (P.prod ν) := by
    rw [integrable_prod_iff (hG_sm.aestronglyMeasurable.congr h_ae_prod.symm)]
    refine ⟨Filter.Eventually.of_forall fun _ ↦ Integrable.of_finite, ?_⟩
    have heq_norm : (fun ω ↦ ∫ r : Fin R, ‖F ω r‖ ∂ν) =
        fun ω ↦ (R : ℝ)⁻¹ * ∑ r : Fin R, ‖F ω r‖ := by
      ext ω
      rw [integral_fintype Integrable.of_finite,
        Finset.sum_congr rfl fun r _ ↦ by rw [hν_real r, smul_eq_mul], ← Finset.mul_sum]
    rw [heq_norm]
    exact (integrable_finsetSum Finset.univ fun r _ ↦ (hF r).norm).const_mul _
  rw [randomRoundMeasure_def P R hR, integral_prod_symm _ hint_prod,
    integral_fintype Integrable.of_finite, one_div,
    Finset.sum_congr rfl fun r _ ↦ by rw [hν_real r, smul_eq_mul], ← Finset.mul_sum]

/-- Range-indexed form of `integral_randomRoundMeasure` over `Finset.range R`. -/
theorem integral_randomRoundMeasure_eq_range {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {R : ℕ} (hR : 1 ≤ R)
    {F : Ω → ℕ → ℝ} (hF : ∀ r, Integrable (fun ω ↦ F ω r) P) :
    ∫ p : Ω × Fin R, F p.1 p.2.1 ∂(randomRoundMeasure P R hR) =
      (1 / (R : ℝ)) * ∑ r ∈ Finset.range R, ∫ ω, F ω r ∂P := by
  rw [integral_randomRoundMeasure hR (fun r ↦ hF r.1),
    Fin.sum_univ_eq_sum_range (fun r ↦ ∫ ω, F ω r ∂P) R]

/-! ### Repaired Corollary 4.2: round and wall-clock time complexity -/

private lemma sixteen_mul_sqrt_six_le : 16 * Real.sqrt 6 ≤ (128 : ℝ) := by
  have hsqrt : Real.sqrt 6 ≤ 8 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
  linarith

private lemma mul_sqrt_mul_eq_rpow_three_halves {ε a : ℝ} (hε : 0 ≤ ε) :
    ε * Real.sqrt (ε * a) = ε ^ (3 / 2 : ℝ) * Real.sqrt a := by
  rcases eq_or_lt_of_le hε with rfl | hε_pos
  · simp [Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
  · rw [Real.sqrt_mul hε, Real.sqrt_eq_rpow]
    have hpow : ε * ε ^ (1 / 2 : ℝ) = ε ^ (3 / 2 : ℝ) := by
      conv_lhs => lhs; rw [← Real.rpow_one ε]
      rw [← Real.rpow_add hε_pos]; norm_num
    calc
      ε * (ε ^ (1 / 2 : ℝ) * Real.sqrt a) = (ε * ε ^ (1 / 2 : ℝ)) * Real.sqrt a := by ring
      _ = ε ^ (3 / 2 : ℝ) * Real.sqrt a := by rw [hpow]

/-- Repaired round-complexity bound: under all assumptions of `main_convergence_rate` and the
corrected $1/\varepsilon^2$ variance-term round threshold, the balanced stepsize
`repairedStepsize` achieves both
$\frac{1}{R}\sum_{r=0}^{R-1} \mathbb{E}[\|\nabla f(\bar x^r)\|^2] \le \varepsilon$ and
$\mathbb{E}[\|\nabla f(\bar x^{\hat r})\|^2] \le \varepsilon$ for
$\hat r \sim \mathrm{Unif}(\{0,\dots,R-1\})$. -/
theorem repaired_round_complexity_rate {Ω Ξ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] {n d K : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Fin n → ℕ → Ω → Ξ} {S : ℕ → Ω → Finset (Fin d)}
    {fStar L σ G : ℝ} {τWorker : Fin n → ℕ} {M ζ : ℕ}
    (ht : IsWorkerTiming τWorker M ζ) (hK_pos : 1 ≤ K) (hKd : K ≤ d)
    (hf_lb : IsLowerBoundedBy f fStar) (hL : IsLSmooth f L)
    (hindep : AreSamplesAndMasksIndep P ξ S) (hmask : IsRandKMaskSeq P hKd S)
    (hunb : IsUnbiasedGrad P f g ξ) (hvar : HasBoundedVariance P f g ξ σ)
    (hmom : HasBoundedSecondMoment P g ξ G)
    (x0 : EuclideanSpace ℝ (Fin d)) (α β : ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hc : disagreementDecay d K α β < 1)
    (ε : ℝ) (hε : 0 < ε) (R : ℕ) (hR : 1 ≤ R)
    (hR_bound :
      let H := totalLocalSteps τWorker M ζ
      let X := effectiveDriftX n d K τWorker M ζ α β
      let Δ := f x0 - fStar
      128 * (Δ * L * σ ^ 2 / ((n : ℝ) * ε ^ 2 * avgSteps H) +
        Δ * L * G * Real.sqrt X /
          (ε ^ (3 / 2 : ℝ) * avgSteps H * Real.sqrt ((n : ℝ) * avgSteps H)) +
        Δ * L * (maxSteps H : ℝ) / (ε * avgSteps H)) ≤ (R : ℝ)) :
    let H := totalLocalSteps τWorker M ζ
    let X := effectiveDriftX n d K τWorker M ζ α β
    let ηConst := repairedStepsize n L σ G X (avgSteps H) (maxSteps H : ℝ) ε
    (0 < ηConst ∧ ηConst ≤ 1 / (8 * L * (maxSteps H : ℝ))) ∧
      ((1 / (R : ℝ)) * ∑ r ∈ Finset.range R,
          ∫ ω, ‖gradient f (xAvg τWorker M ζ g ξ S (fun _ ↦ ηConst) (fun _ ↦ x0) r ω)‖ ^ 2 ∂P ≤
        ε) ∧
      (∫ p : Ω × Fin R,
          ‖gradient f (xAvg τWorker M ζ g ξ S (fun _ ↦ ηConst) (fun _ ↦ x0) p.2.1 p.1)‖ ^ 2
          ∂(randomRoundMeasure P R hR) ≤
        ε) := by
  intro H X ηConst
  have hn : 1 ≤ n := (isWorkerTiming_iff.mp ht).1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hHbar_pos : 0 < avgSteps H := ht.avgSteps_pos
  have hHmax_pos : (0 : ℝ) < (maxSteps H : ℝ) := Nat.cast_pos.mpr ht.one_le_maxSteps
  have hL_pos : 0 < L := (isLSmooth_iff.mp hL).1
  have hG_pos : 0 < G := (hasBoundedSecondMoment_iff.mp hmom).1
  have hR_pos : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  have hX_nn : 0 ≤ X := effectiveDriftX_nonneg τWorker M ζ hK_pos hKd hα hβ hc
  have hΔ_nn : 0 ≤ f x0 - fStar := sub_nonneg.mpr (isLowerBoundedBy_iff.mp hf_lb x0)
  have hη_pos : 0 < ηConst :=
    repairedStepsize_pos n L σ G X (avgSteps H) (maxSteps H : ℝ) ε hn hL_pos hG_pos hHbar_pos
      hHmax_pos hε
  have hη_le : ηConst ≤ 1 / (8 * L * (maxSteps H : ℝ)) :=
    repairedStepsize_le_base n L σ G X (avgSteps H) (maxSteps H : ℝ) ε
  have hmain := main_convergence_rate ht hK_pos hKd hf_lb hL hindep hmask hunb hvar hmom x0
    ηConst α β hη_pos hη_le hα hβ hc R hR
  have hvar_le :=
    repairedStepsize_variance_term_le n L σ G X (avgSteps H) (maxSteps H : ℝ) ε hn hL_pos hε
  have hdrift_eq :
      6 * L ^ 2 * ηConst ^ 2 * G ^ 2 * psiDrift H / ((n : ℝ) * avgSteps H) +
          6 * L ^ 2 * ηConst ^ 2 * G ^ 2 * (maxSteps H : ℝ) / ((n : ℝ) * avgSteps H) *
            ((preCommCoeff d K α β * sumSqSteps (preCommSteps τWorker M) +
              overlapCoeff d K β * sumSqSteps (overlapSteps τWorker ζ)) /
             (1 - disagreementDecay d K α β)) =
        6 * L ^ 2 * ηConst ^ 2 * G ^ 2 * X / ((n : ℝ) * avgSteps H) := by
    dsimp [X]; rw [effectiveDriftX_def]; ring
  have hdrift_le :=
    repairedStepsize_drift_term_le n L σ G X (avgSteps H) (maxSteps H : ℝ) ε hn hL_pos hG_pos
      hHbar_pos hHmax_pos hε
  have hinv_le :=
    inv_repairedStepsize_le n L σ G X (avgSteps H) (maxSteps H : ℝ) ε hn hL_pos hG_pos hHbar_pos
      hHmax_pos hε
  have hR_inv_le : 8 * (f x0 - fStar) / (ε * avgSteps H * ηConst) ≤ (R : ℝ) := by
    have hcoeff_nn : 0 ≤ 8 * (f x0 - fStar) / (ε * avgSteps H) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hinv_le hcoeff_nn
    have h1 : 8 * (f x0 - fStar) / (ε * avgSteps H) * (8 * L * (maxSteps H : ℝ)) ≤
        128 * ((f x0 - fStar) * L * (maxSteps H : ℝ) / (ε * avgSteps H)) := by
      have hnn : 0 ≤ (f x0 - fStar) * L * (maxSteps H : ℝ) / (ε * avgSteps H) := by positivity
      linarith [show 8 * (f x0 - fStar) / (ε * avgSteps H) * (8 * L * (maxSteps H : ℝ)) =
        64 * ((f x0 - fStar) * L * (maxSteps H : ℝ) / (ε * avgSteps H)) by ring]
    have h2 : 8 * (f x0 - fStar) / (ε * avgSteps H) * (16 * L * σ ^ 2 / (ε * (n : ℝ))) =
        128 * ((f x0 - fStar) * L * σ ^ 2 / ((n : ℝ) * ε ^ 2 * avgSteps H)) := by
      field_simp [hε.ne', hHbar_pos.ne', hn_pos.ne']; ring
    have h3 :
        8 * (f x0 - fStar) / (ε * avgSteps H) *
            (2 * Real.sqrt 6 * L * G * Real.sqrt X / Real.sqrt (ε * (n : ℝ) * avgSteps H)) ≤
          128 * ((f x0 - fStar) * L * G * Real.sqrt X /
            (ε ^ (3 / 2 : ℝ) * avgSteps H * Real.sqrt ((n : ℝ) * avgSteps H))) := by
      have hsq_mul := mul_sqrt_mul_eq_rpow_three_halves (a := (n : ℝ) * avgSteps H) hε.le
      have hsqrt_eps_pos : 0 < Real.sqrt (ε * ((n : ℝ) * avgSteps H)) :=
        Real.sqrt_pos.mpr (by positivity)
      have hfrac :
          8 * (f x0 - fStar) / (ε * avgSteps H) *
              (2 * Real.sqrt 6 * L * G * Real.sqrt X / Real.sqrt (ε * (n : ℝ) * avgSteps H)) =
            (16 * Real.sqrt 6) *
              ((f x0 - fStar) * L * G * Real.sqrt X /
                (ε ^ (3 / 2 : ℝ) * avgSteps H * Real.sqrt ((n : ℝ) * avgSteps H))) := by
        rw [show ε * (n : ℝ) * avgSteps H = ε * ((n : ℝ) * avgSteps H) by ring]
        calc
          8 * (f x0 - fStar) / (ε * avgSteps H) *
              (2 * Real.sqrt 6 * L * G * Real.sqrt X / Real.sqrt (ε * ((n : ℝ) * avgSteps H))) =
              (16 * Real.sqrt 6) * ((f x0 - fStar) * L * G * Real.sqrt X /
                ((ε * Real.sqrt (ε * ((n : ℝ) * avgSteps H))) * avgSteps H)) := by
            field_simp [hε.ne', hHbar_pos.ne', hsqrt_eps_pos.ne']; ring
          _ = _ := by rw [hsq_mul]; ring
      rw [hfrac]
      exact mul_le_mul_of_nonneg_right sixteen_mul_sqrt_six_le (by positivity)
    have hleft_eq :
        8 * (f x0 - fStar) / (ε * avgSteps H * ηConst) =
          8 * (f x0 - fStar) / (ε * avgSteps H) * ηConst⁻¹ := by
      field_simp [hε.ne', hHbar_pos.ne', hη_pos.ne']
    rw [hleft_eq]
    calc
      8 * (f x0 - fStar) / (ε * avgSteps H) * ηConst⁻¹ ≤
          8 * (f x0 - fStar) / (ε * avgSteps H) * (8 * L * (maxSteps H : ℝ)) +
            8 * (f x0 - fStar) / (ε * avgSteps H) * (16 * L * σ ^ 2 / (ε * (n : ℝ))) +
            8 * (f x0 - fStar) / (ε * avgSteps H) *
              (2 * Real.sqrt 6 * L * G * Real.sqrt X /
                Real.sqrt (ε * (n : ℝ) * avgSteps H)) := by
        linarith
      _ ≤ (R : ℝ) := by dsimp only at hR_bound; linarith
  have hopt_le : 4 * (f x0 - fStar) / (ηConst * avgSteps H * (R : ℝ)) ≤ ε / 2 := by
    have hmul_R := (div_le_iff₀ (by positivity : 0 < ε * avgSteps H * ηConst)).mp hR_inv_le
    rw [div_le_iff₀ (by positivity : 0 < ηConst * avgSteps H * (R : ℝ))]
    linarith
  have hsum_le :
      (1 / (R : ℝ)) * ∑ r ∈ Finset.range R,
          ∫ ω, ‖gradient f (xAvg τWorker M ζ g ξ S (fun _ ↦ ηConst) (fun _ ↦ x0) r ω)‖ ^ 2 ∂P ≤
        ε := by
    dsimp only [H] at hmain; linarith
  have hint_grad : ∀ r : ℕ,
      Integrable (fun ω ↦
        ‖gradient f (xAvg τWorker M ζ g ξ S (fun _ ↦ ηConst) (fun _ ↦ x0) r ω)‖ ^ 2) P :=
    fun r ↦ (memLp_two_iff_integrable_sq_norm
      (memLp_gradient_xAvg hindep hmom τWorker M ζ (fun _ ↦ ηConst) (fun _ ↦ x0) hL
        r).aestronglyMeasurable).mp
      (memLp_gradient_xAvg hindep hmom τWorker M ζ (fun _ ↦ ηConst) (fun _ ↦ x0) hL r)
  have hrand_le :
      ∫ p : Ω × Fin R,
          ‖gradient f (xAvg τWorker M ζ g ξ S (fun _ ↦ ηConst) (fun _ ↦ x0) p.2.1 p.1)‖ ^ 2
          ∂(randomRoundMeasure P R hR) ≤
        ε := by
    rw [integral_randomRoundMeasure_eq_range hR hint_grad]
    exact hsum_le
  exact ⟨⟨hη_pos, hη_le⟩, hsum_le, hrand_le⟩

/-- Repaired wall-clock time-complexity bound: choosing $R = \max(1, \lceil B \rceil)$ rounds
yields both the averaged and uniform-random-round $\varepsilon$-stationarity guarantee in total
wall-clock time at most
$128 \tau_H (\frac{\Delta L \sigma^2}{n \varepsilon^2} +
\frac{\Delta L G \sqrt{X}}{\varepsilon^{3/2} \sqrt{n \bar H}} +
\frac{\Delta L H_{\max}}{\varepsilon}) + T$. -/
theorem repaired_wall_clock_time_complexity {Ω Ξ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] {n d K : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Fin n → ℕ → Ω → Ξ} {S : ℕ → Ω → Finset (Fin d)}
    {fStar L σ G : ℝ} {τWorker : Fin n → ℕ} {M ζ : ℕ}
    (ht : IsWorkerTiming τWorker M ζ) (hK_pos : 1 ≤ K) (hKd : K ≤ d)
    (hf_lb : IsLowerBoundedBy f fStar) (hL : IsLSmooth f L)
    (hindep : AreSamplesAndMasksIndep P ξ S) (hmask : IsRandKMaskSeq P hKd S)
    (hunb : IsUnbiasedGrad P f g ξ) (hvar : HasBoundedVariance P f g ξ σ)
    (hmom : HasBoundedSecondMoment P g ξ G)
    (x0 : EuclideanSpace ℝ (Fin d)) (α β : ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hc : disagreementDecay d K α β < 1)
    (ε : ℝ) (hε : 0 < ε) :
    let H := totalLocalSteps τWorker M ζ
    let X := effectiveDriftX n d K τWorker M ζ α β
    let Δ := f x0 - fStar
    ∃ (R : ℕ) (hR : 1 ≤ R) (ηConst : ℝ),
      0 < ηConst ∧ ηConst ≤ 1 / (8 * L * (maxSteps H : ℝ)) ∧
      (1 / (R : ℝ)) * ∑ r ∈ Finset.range R,
          ∫ ω, ‖gradient f (xAvg τWorker M ζ g ξ S (fun _ ↦ ηConst) (fun _ ↦ x0) r ω)‖ ^ 2 ∂P ≤
        ε ∧
      ∫ p : Ω × Fin R,
          ‖gradient f (xAvg τWorker M ζ g ξ S (fun _ ↦ ηConst) (fun _ ↦ x0) p.2.1 p.1)‖ ^ 2
          ∂(randomRoundMeasure P R hR) ≤
        ε ∧
      roundDuration τWorker M ζ * (R : ℝ) ≤
        128 * (Δ * L * σ ^ 2 / ((n : ℝ) * ε ^ 2) * harmonicMeanTime τWorker +
          Δ * L * G * Real.sqrt X / (ε ^ (3 / 2 : ℝ) * Real.sqrt ((n : ℝ) * avgSteps H)) *
            harmonicMeanTime τWorker +
          Δ * L * (maxSteps H : ℝ) / ε * harmonicMeanTime τWorker) +
        roundDuration τWorker M ζ := by
  intro H X Δ
  let B : ℝ := 128 * (Δ * L * σ ^ 2 / ((n : ℝ) * ε ^ 2 * avgSteps H) +
    Δ * L * G * Real.sqrt X /
      (ε ^ (3 / 2 : ℝ) * avgSteps H * Real.sqrt ((n : ℝ) * avgSteps H)) +
    Δ * L * (maxSteps H : ℝ) / (ε * avgSteps H))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (isWorkerTiming_iff.mp ht).1
  have hHbar_pos : 0 < avgSteps H := ht.avgSteps_pos
  have hL_pos : 0 < L := (isLSmooth_iff.mp hL).1
  have hG_pos : 0 < G := (hasBoundedSecondMoment_iff.mp hmom).1
  have hΔ_nn : 0 ≤ Δ := sub_nonneg.mpr (isLowerBoundedBy_iff.mp hf_lb x0)
  have hB_nn : 0 ≤ B := by positivity
  let R : ℕ := max 1 (Nat.ceil B)
  have hR : 1 ≤ R := le_max_left _ _
  have hR_ge_B : B ≤ (R : ℝ) := (Nat.le_ceil B).trans (Nat.cast_le.mpr (le_max_right _ _))
  have hR_le_B1 : (R : ℝ) ≤ B + 1 := by
    by_cases hceil : Nat.ceil B = 0
    · simp only [R, hceil, Nat.zero_le, sup_of_le_left, Nat.cast_one]; linarith
    · rw [show R = Nat.ceil B from max_eq_right (Nat.one_le_iff_ne_zero.mpr hceil)]
      exact (Nat.ceil_lt_add_one hB_nn).le
  have hrate := repaired_round_complexity_rate ht hK_pos hKd hf_lb hL hindep hmask hunb hvar
    hmom x0 α β hα hβ hc ε hε R hR hR_ge_B
  have hT_nn : 0 ≤ roundDuration τWorker M ζ := by
    rw [roundDuration_def]; exact Nat.cast_nonneg _
  have htime_eq :
      roundDuration τWorker M ζ * B =
        128 * (Δ * L * σ ^ 2 / ((n : ℝ) * ε ^ 2) * harmonicMeanTime τWorker +
          Δ * L * G * Real.sqrt X / (ε ^ (3 / 2 : ℝ) * Real.sqrt ((n : ℝ) * avgSteps H)) *
            harmonicMeanTime τWorker +
          Δ * L * (maxSteps H : ℝ) / ε * harmonicMeanTime τWorker) := by
    have hτH : roundDuration τWorker M ζ / avgSteps H = harmonicMeanTime τWorker :=
      ht.roundDuration_div_avgSteps_eq_harmonicMeanTime
    rw [← hτH]; dsimp [B]; field_simp [hHbar_pos.ne']
  have htime_le :
      roundDuration τWorker M ζ * (R : ℝ) ≤
        128 * (Δ * L * σ ^ 2 / ((n : ℝ) * ε ^ 2) * harmonicMeanTime τWorker +
          Δ * L * G * Real.sqrt X / (ε ^ (3 / 2 : ℝ) * Real.sqrt ((n : ℝ) * avgSteps H)) *
            harmonicMeanTime τWorker +
          Δ * L * (maxSteps H : ℝ) / ε * harmonicMeanTime τWorker) +
        roundDuration τWorker M ζ := by
    calc
      roundDuration τWorker M ζ * (R : ℝ) ≤ roundDuration τWorker M ζ * (B + 1) :=
        mul_le_mul_of_nonneg_left hR_le_B1 hT_nn
      _ = roundDuration τWorker M ζ * B + roundDuration τWorker M ζ := by ring
      _ = _ := by rw [htime_eq]
  exact ⟨R, hR, repairedStepsize n L σ G X (avgSteps H) (maxSteps H : ℝ) ε,
    hrate.1.1, hrate.1.2, hrate.2.1, hrate.2.2, htime_le⟩

/-! ### Uniform-random-round corollary of the literal `ε`-denominator counterexample -/

/-- Uniform-random-round formulation of `not_literal_corollary_time_complexity`: no constant
$c_R > 0$ makes the literal `ε`-denominator round-complexity bound hold with
$\mathbb{E}[\|\nabla f(\bar x^{\hat r})\|^2] \le \varepsilon$ under `randomRoundMeasure`. -/
theorem not_literal_corollary_time_complexity_randomRound :
    ¬ ∃ cR : ℝ, 0 < cR ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (Ξ : Type) [MeasurableSpace Ξ]
        (n d K M ζ : ℕ) (τWorker : Fin n → ℕ)
        (f : EuclideanSpace ℝ (Fin d) → ℝ) (fStar L : ℝ)
        (g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
        (σ G : ℝ) (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (S : ℕ → Ω → Finset (Fin d))
        (x0 : EuclideanSpace ℝ (Fin d)) (α β ε : ℝ) (R : ℕ) (hKd : K ≤ d),
        IsWorkerTiming τWorker M ζ →
        1 ≤ K →
        0 < α → 0 < β →
        complementFraction d K * (1 + α) * (1 + β) < 1 →
        IsLowerBoundedBy f fStar →
        IsLSmooth f L →
        AreSamplesAndMasksIndep P ξ S →
        IsRandKMaskSeq P hKd S →
        IsUnbiasedGrad P f g ξ →
        0 ≤ σ → HasBoundedVariance P f g ξ σ →
        HasBoundedSecondMoment P g ξ G →
        0 < ε → (hR : 1 ≤ R) →
        let H := totalLocalSteps τWorker M ζ
        let N := preCommSteps τWorker M
        let Q := overlapSteps τWorker ζ
        let q := complementFraction d K
        let c := q * (1 + α) * (1 + β)
        let B := q * (1 + β) * (1 + α⁻¹)
        let D := 1 + q / β
        let X := psiDrift H +
          (maxSteps H : ℝ) * ((B * sumSqSteps N + D * sumSqSteps Q) / (1 - c))
        let Δ := f x0 - fStar
        cR * (Δ * L * σ ^ 2 / ((n : ℝ) * ε * avgSteps H) +
          Δ * L * G * Real.sqrt X /
            (ε ^ (3 / 2 : ℝ) * avgSteps H * Real.sqrt ((n : ℝ) * avgSteps H)) +
          Δ * L * (maxSteps H : ℝ) / (ε * avgSteps H)) ≤ (R : ℝ) →
        ∃ η : ℝ, 0 < η ∧ η ≤ 1 / (8 * L * (maxSteps H : ℝ)) ∧
          ∫ p : Ω × Fin R,
              ‖gradient f (xAvg τWorker M ζ g ξ S (fun _ ↦ η) (fun _ ↦ x0) p.2.1 p.1)‖ ^ 2
              ∂(randomRoundMeasure P R hR) ≤
            ε := by
  rintro ⟨cR, hcR, hcor⟩
  refine not_literal_corollary_time_complexity ⟨cR, hcR, ?_⟩
  intro Ω mΩ P hP Ξ mΞ n d K M ζ τWorker f fStar L g σ G ξ S x0 α β ε R hKd
    ht hK hα hβ hc hlb hsm hind hrk hunb hσ hvar hmom hε hR
  dsimp only
  intro hbd
  obtain ⟨η, hη0, hη_le, hle⟩ :=
    hcor Ω P Ξ n d K M ζ τWorker f fStar L g σ G ξ S x0 α β ε R hKd ht hK hα hβ hc hlb hsm
      hind hrk hunb hσ hvar hmom hε hR hbd
  have hint_grad : ∀ r : ℕ,
      Integrable (fun ω ↦
        ‖gradient f (xAvg τWorker M ζ g ξ S (fun _ ↦ η) (fun _ ↦ x0) r ω)‖ ^ 2) P :=
    fun r ↦ (memLp_two_iff_integrable_sq_norm
      (memLp_gradient_xAvg hind hmom τWorker M ζ (fun _ ↦ η) (fun _ ↦ x0) hsm
        r).aestronglyMeasurable).mp
      (memLp_gradient_xAvg hind hmom τWorker M ζ (fun _ ↦ η) (fun _ ↦ x0) hsm r)
  rw [integral_randomRoundMeasure_eq_range hR hint_grad, one_div] at hle
  exact ⟨η, hη0, hη_le, hle⟩

end Papers.arxiv_2605_20866
