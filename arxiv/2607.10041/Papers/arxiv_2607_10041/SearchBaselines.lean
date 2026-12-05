module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Kramer, "Adaptive Search in Collatz
   Exponent-Code Space via 2-adic and 3-adic Constraints", arXiv:2607.10041 (v1),
   https://arxiv.org/abs/2607.10041v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_10041.Diagnostics
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Bernoulli

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Random and Mechanical Critical Exponent-Code Baselines

This module formalizes the two critical baseline families used to probe Collatz exponent-code
space in `paper.tex`, Section 4:

1. **Critical Bernoulli parameter**: `betaCritical` ($\beta = \log_2 3 - 1 \in (0, 1)$) and its
   unit-interval subtype `betaCriticalUnit`.
2. **Random critical binary codes (Baseline 1)**: the single-step Bernoulli law
   `randomCriticalStepMeasure` supported on $\{1, 2\}$ with $\Pr(a_i = 2) = \beta$ and
   $\mathbb{E}[a_i] = \log_2 3$, together with the i.i.d. product probability measure
   `randomCriticalCodeMeasure` on `Fin k → ℕ`, whose expected average exponent equals $\log_2 3$.
3. **Mechanical critical codes (Baseline 2)**: the Sturmian/mechanical sequence
   `mechanicalCode θ i` ($a_{i+1} = 1 + \lfloor (i+1)\beta + \theta \rfloor - \lfloor i\beta +
   \theta \rfloor$) taking values in $\{1, 2\}$, the exact telescoping formula for
   `Nat.collatzExponentSum (mechanicalCode θ) k`, the uniform drift bound $d_k < 1/k$ and
   vanishing drift $d_k \to 0$ for $\theta \in [0, 1)$, and the Lebesgue phase measure
   $\mathrm{vol}\{\theta \in [0, 1) \mid a_{i+1}(\theta) = 2\} = \beta$.

Every declaration in this module is proved under standard Lean axioms.

## Main declarations

- `betaCritical`, `betaCritical_def`, `zero_lt_betaCritical`, `betaCritical_lt_one`,
  `betaCriticalUnit`, `betaCriticalUnit_coe`.
- `randomCriticalStepMeasure`, `randomCriticalStepMeasure_def`,
  `instIsProbabilityMeasureRandomCriticalStepMeasure`, `randomCriticalCodeMeasure`,
  `randomCriticalCodeMeasure_def`, `instIsProbabilityMeasureRandomCriticalCodeMeasure`,
  `randomCriticalStepMeasure_singleton_two`, `randomCriticalStepMeasure_singleton_one`,
  `randomCriticalStepMeasure_pair`, `integral_randomCriticalStepMeasure`,
  `integral_randomCriticalCodeMeasure_avg`.
- `mechanicalCode`, `mechanicalCode_def`, `mechanicalCode_cast_int`,
  `mechanicalCode_eq_one_or_two`, `collatzExponentSum_mechanicalCode_cast_int`,
  `collatzExponentSum_mechanicalCode_cast_real`, `realDrift_mechanicalCode_lt_inv`,
  `tendsto_realDrift_mechanicalCode`, `volume_mechanicalCode_eq_two`.

## Source correspondence

- `paper.tex`, Section 4:
  - Baseline 1 (random critical binary codes): `betaCritical`, `betaCriticalUnit`,
    `randomCriticalStepMeasure`, `randomCriticalCodeMeasure`, `integral_randomCriticalStepMeasure`,
    and `integral_randomCriticalCodeMeasure_avg`.
  - Baseline 2 (mechanical critical codes): `mechanicalCode`,
    `collatzExponentSum_mechanicalCode_cast_int`, `realDrift_mechanicalCode_lt_inv`,
    `tendsto_realDrift_mechanicalCode`, and `volume_mechanicalCode_eq_two`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_10041

/-! ### 1. Critical Bernoulli Parameter -/

/-- The critical Bernoulli parameter $\beta := \log_2 3 - 1 \in (0, 1)$. -/
noncomputable def betaCritical : ℝ :=
  criticalExponent - 1

/-- Definitional unfolding of `betaCritical`. -/
lemma betaCritical_def : betaCritical = criticalExponent - 1 :=
  rfl

/-- Strict positivity of `betaCritical`: $0 < \log_2 3 - 1$. -/
theorem zero_lt_betaCritical : 0 < betaCritical := by
  rw [betaCritical_def]
  linarith [one_lt_criticalExponent]

/-- Strict upper bound on `betaCritical`: $\log_2 3 - 1 < 1$. -/
theorem betaCritical_lt_one : betaCritical < 1 := by
  rw [betaCritical_def]
  linarith [criticalExponent_lt_two]

/-- The critical Bernoulli parameter packaged in `unitInterval`. -/
noncomputable def betaCriticalUnit : unitInterval :=
  ⟨betaCritical, zero_lt_betaCritical.le, betaCritical_lt_one.le⟩

/-- Real coercion of `betaCriticalUnit`. -/
lemma betaCriticalUnit_coe : (betaCriticalUnit : ℝ) = betaCritical :=
  rfl

/-! ### 2. Random Critical Binary Codes -/

/-- Single-step critical Bernoulli measure on $\mathbb{N}$ assigning mass $\beta = \log_2 3 - 1$
to $2$ and $1 - \beta$ to $1$. -/
noncomputable def randomCriticalStepMeasure : MeasureTheory.Measure ℕ :=
  ProbabilityTheory.bernoulliMeasure (2 : ℕ) (1 : ℕ) betaCriticalUnit

/-- Definitional unfolding of `randomCriticalStepMeasure`. -/
lemma randomCriticalStepMeasure_def :
    randomCriticalStepMeasure =
      ProbabilityTheory.bernoulliMeasure (2 : ℕ) (1 : ℕ) betaCriticalUnit :=
  rfl

/-- Product probability measure on finite exponent codes `Fin k → ℕ` with independent
`randomCriticalStepMeasure` coordinates. -/
noncomputable def randomCriticalCodeMeasure (k : ℕ) : MeasureTheory.Measure (Fin k → ℕ) :=
  MeasureTheory.Measure.pi fun _ ↦ randomCriticalStepMeasure

/-- Definitional unfolding of `randomCriticalCodeMeasure`. -/
lemma randomCriticalCodeMeasure_def (k : ℕ) :
    randomCriticalCodeMeasure k =
      MeasureTheory.Measure.pi fun _ ↦ randomCriticalStepMeasure :=
  rfl

/-- `randomCriticalStepMeasure` is a probability measure. -/
instance instIsProbabilityMeasureRandomCriticalStepMeasure :
    MeasureTheory.IsProbabilityMeasure randomCriticalStepMeasure := by
  rw [randomCriticalStepMeasure_def]
  infer_instance

/-- `randomCriticalCodeMeasure k` is a probability measure for every code length $k$. -/
instance instIsProbabilityMeasureRandomCriticalCodeMeasure (k : ℕ) :
    MeasureTheory.IsProbabilityMeasure (randomCriticalCodeMeasure k) := by
  rw [randomCriticalCodeMeasure_def]
  infer_instance

/-- Probability mass of $\{2\}$ under `randomCriticalStepMeasure`: $\Pr(a_i = 2) = \beta$. -/
theorem randomCriticalStepMeasure_singleton_two :
    randomCriticalStepMeasure {2} = ENNReal.ofReal betaCritical := by
  rw [randomCriticalStepMeasure_def,
    ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem betaCriticalUnit
      (measurableSet_singleton 2) (Set.mem_singleton 2) (by simp),
    ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal, betaCriticalUnit_coe]

/-- Probability mass of $\{1\}$ under `randomCriticalStepMeasure`: $\Pr(a_i = 1) = 1 - \beta$. -/
theorem randomCriticalStepMeasure_singleton_one :
    randomCriticalStepMeasure {1} = ENNReal.ofReal (1 - betaCritical) := by
  rw [randomCriticalStepMeasure_def,
    ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_mem betaCriticalUnit
      (measurableSet_singleton 1) (by simp) (Set.mem_singleton 1),
    ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq,
    betaCriticalUnit_coe]

/-- Support of `randomCriticalStepMeasure`: $\Pr(a_i \in \{1, 2\}) = 1$. -/
theorem randomCriticalStepMeasure_pair :
    randomCriticalStepMeasure ({1, 2} : Set ℕ) = 1 := by
  rw [randomCriticalStepMeasure_def]
  exact ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_mem betaCriticalUnit
    ((measurableSet_singleton (2 : ℕ)).insert 1) (by simp) (by simp)

/-- Expected step exponent under `randomCriticalStepMeasure`: $\mathbb{E}[a_i] = \log_2 3$. -/
theorem integral_randomCriticalStepMeasure :
    ∫ x : ℕ, (x : ℝ) ∂randomCriticalStepMeasure = criticalExponent := by
  rw [randomCriticalStepMeasure_def,
    ProbabilityTheory.integral_bernoulliMeasure (2 : ℕ) (1 : ℕ) betaCriticalUnit
      (fun x : ℕ ↦ (x : ℝ)),
    smul_eq_mul, smul_eq_mul, betaCriticalUnit_coe, betaCritical_def]
  norm_num
  ring

/-- Expected average exponent of a random critical binary code of length $k \ge 1$:
$\mathbb{E}[S_k(c) / k] = \log_2 3$. -/
theorem integral_randomCriticalCodeMeasure_avg {k : ℕ} (hk : 1 ≤ k) :
    ∫ c : Fin k → ℕ,
      (Nat.collatzExponentSum (extendFinCode c) k : ℝ) / (k : ℝ) ∂randomCriticalCodeMeasure k =
      criticalExponent := by
  have hfun :
      (fun c : Fin k → ℕ ↦
        (Nat.collatzExponentSum (extendFinCode c) k : ℝ) / (k : ℝ)) =
      fun c : Fin k → ℕ ↦ (∑ i : Fin k, (c i : ℝ)) / (k : ℝ) := by
    ext c
    rw [collatzExponentSum_extendFinCode, Nat.cast_sum]
  rw [hfun, MeasureTheory.integral_div, randomCriticalCodeMeasure_def]
  have hint_step :
      MeasureTheory.Integrable (fun x : ℕ ↦ (x : ℝ)) randomCriticalStepMeasure := by
    rw [randomCriticalStepMeasure_def]
    exact ProbabilityTheory.integrable_bernoulliMeasure (2 : ℕ) (1 : ℕ) betaCriticalUnit _
  have hint_coord : ∀ i : Fin k,
      MeasureTheory.Integrable (fun c : Fin k → ℕ ↦ (c i : ℝ))
        (MeasureTheory.Measure.pi fun _ : Fin k ↦ randomCriticalStepMeasure) := by
    intro i
    have hmp := MeasureTheory.measurePreserving_eval
      (fun _ : Fin k ↦ randomCriticalStepMeasure) i
    exact hmp.integrable_comp_of_integrable hint_step
  rw [MeasureTheory.integral_finsetSum Finset.univ (fun i _ ↦ hint_coord i)]
  have hcoord : ∀ i : Fin k,
      ∫ c : Fin k → ℕ, (c i : ℝ)
        ∂MeasureTheory.Measure.pi (fun _ : Fin k ↦ randomCriticalStepMeasure) =
        criticalExponent := by
    intro i
    have hmp := MeasureTheory.measurePreserving_eval
      (fun _ : Fin k ↦ randomCriticalStepMeasure) i
    have hm : MeasureTheory.AEStronglyMeasurable (fun x : ℕ ↦ (x : ℝ))
        (MeasureTheory.Measure.map (Function.eval i)
          (MeasureTheory.Measure.pi fun _ : Fin k ↦ randomCriticalStepMeasure)) := by
      rw [hmp.map_eq]
      exact hint_step.aestronglyMeasurable
    calc
      ∫ c : Fin k → ℕ, (c i : ℝ)
          ∂MeasureTheory.Measure.pi (fun _ : Fin k ↦ randomCriticalStepMeasure)
          = ∫ x : ℕ, (x : ℝ) ∂MeasureTheory.Measure.map (Function.eval i)
              (MeasureTheory.Measure.pi fun _ : Fin k ↦ randomCriticalStepMeasure) :=
            (MeasureTheory.integral_map hmp.measurable.aemeasurable hm).symm
      _ = ∫ x : ℕ, (x : ℝ) ∂randomCriticalStepMeasure := by rw [hmp.map_eq]
      _ = criticalExponent := integral_randomCriticalStepMeasure
  simp_rw [hcoord, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega : 0 < k)).ne'
  exact mul_div_cancel_left₀ criticalExponent hk_ne

/-! ### 3. Mechanical Critical Codes -/

/-- Mechanical critical exponent code at phase $\theta \in \mathbb{R}$, given in $0$-based
indexing by $a_{i+1}(\theta) = 1 + \lfloor (i + 1)\beta + \theta \rfloor -
\lfloor i\beta + \theta \rfloor$. -/
noncomputable def mechanicalCode (θ : ℝ) (i : ℕ) : ℕ :=
  (1 + ⌊((i + 1 : ℕ) : ℝ) * betaCritical + θ⌋ - ⌊(i : ℝ) * betaCritical + θ⌋).toNat

/-- Definitional unfolding of `mechanicalCode`. -/
lemma mechanicalCode_def (θ : ℝ) (i : ℕ) :
    mechanicalCode θ i =
      (1 + ⌊((i + 1 : ℕ) : ℝ) * betaCritical + θ⌋ - ⌊(i : ℝ) * betaCritical + θ⌋).toNat :=
  rfl

private lemma floor_succ_mul_beta_sub_floor_ge_zero (θ : ℝ) (i : ℕ) :
    0 ≤ ⌊((i + 1 : ℕ) : ℝ) * betaCritical + θ⌋ - ⌊(i : ℝ) * betaCritical + θ⌋ := by
  have hle : (i : ℝ) * betaCritical + θ ≤ ((i + 1 : ℕ) : ℝ) * betaCritical + θ := by
    push_cast
    linarith [zero_lt_betaCritical]
  exact sub_nonneg.mpr (Int.floor_mono hle)

private lemma floor_succ_mul_beta_sub_floor_le_one (θ : ℝ) (i : ℕ) :
    ⌊((i + 1 : ℕ) : ℝ) * betaCritical + θ⌋ - ⌊(i : ℝ) * betaCritical + θ⌋ ≤ 1 := by
  have hle : ((i + 1 : ℕ) : ℝ) * betaCritical + θ ≤ (i : ℝ) * betaCritical + θ + 1 := by
    push_cast
    linarith [betaCritical_lt_one]
  have hf : ⌊((i + 1 : ℕ) : ℝ) * betaCritical + θ⌋ ≤ ⌊(i : ℝ) * betaCritical + θ⌋ + 1 := by
    simpa [Int.floor_add_one] using Int.floor_mono hle
  omega

/-- Exact integer identity for `mechanicalCode`:
$(a_{i+1}(\theta) : \mathbb{Z}) = 1 + \lfloor (i + 1)\beta + \theta \rfloor -
\lfloor i\beta + \theta \rfloor$. -/
theorem mechanicalCode_cast_int (θ : ℝ) (i : ℕ) :
    (mechanicalCode θ i : ℤ) =
      1 + ⌊((i + 1 : ℕ) : ℝ) * betaCritical + θ⌋ - ⌊(i : ℝ) * betaCritical + θ⌋ := by
  rw [mechanicalCode_def]
  have h0 := floor_succ_mul_beta_sub_floor_ge_zero θ i
  exact Int.toNat_of_nonneg (by omega)

/-- Every entry of a mechanical critical code is either $1$ or $2$. -/
theorem mechanicalCode_eq_one_or_two (θ : ℝ) (i : ℕ) :
    mechanicalCode θ i = 1 ∨ mechanicalCode θ i = 2 := by
  have hcast := mechanicalCode_cast_int θ i
  have h0 := floor_succ_mul_beta_sub_floor_ge_zero θ i
  have h1 := floor_succ_mul_beta_sub_floor_le_one θ i
  omega

/-- Exact telescoping cumulative sum of a mechanical critical code in $\mathbb{Z}$ for
$\theta \in [0, 1)$: $S_k(a(\theta)) = k + \lfloor k\beta + \theta \rfloor$. -/
theorem collatzExponentSum_mechanicalCode_cast_int {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (k : ℕ) :
    (Nat.collatzExponentSum (mechanicalCode θ) k : ℤ) =
      (k : ℤ) + ⌊(k : ℝ) * betaCritical + θ⌋ := by
  induction k with
  | zero =>
    have hfl : ⌊θ⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hθ0, hθ1⟩
    simp [Nat.collatzExponentSum_zero, hfl]
  | succ k ih =>
    rw [Nat.collatzExponentSum_succ, Nat.cast_add, ih, mechanicalCode_cast_int]
    push_cast
    ring

/-- Real-cast telescoping cumulative sum of a mechanical critical code for $\theta \in [0, 1)$:
$S_k(a(\theta)) = k + \lfloor k\beta + \theta \rfloor$. -/
theorem collatzExponentSum_mechanicalCode_cast_real {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (k : ℕ) :
    (Nat.collatzExponentSum (mechanicalCode θ) k : ℝ) =
      (k : ℝ) + (⌊(k : ℝ) * betaCritical + θ⌋ : ℝ) := by
  have h := congrArg (Int.cast : ℤ → ℝ) (collatzExponentSum_mechanicalCode_cast_int hθ0 hθ1 k)
  push_cast at h
  exact h

/-- For every $\theta \in [0, 1)$ and $k \ge 1$, the real drift of a mechanical critical code
satisfies $d_k(a(\theta)) < 1 / k$. -/
theorem realDrift_mechanicalCode_lt_inv {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {k : ℕ}
    (hk : 1 ≤ k) :
    realDrift (mechanicalCode θ) k < 1 / (k : ℝ) := by
  rw [realDrift_def, collatzExponentSum_mechanicalCode_cast_real hθ0 hθ1 k, betaCritical_def]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hrew :
      ((k : ℝ) + (⌊(k : ℝ) * (criticalExponent - 1) + θ⌋ : ℝ)) / (k : ℝ) - criticalExponent =
        ((⌊(k : ℝ) * (criticalExponent - 1) + θ⌋ : ℝ) -
          (k : ℝ) * (criticalExponent - 1)) / (k : ℝ) := by
    field_simp
    ring
  rw [hrew, abs_div, abs_of_pos hk_pos]
  have hlow : -1 < (⌊(k : ℝ) * (criticalExponent - 1) + θ⌋ : ℝ) -
      (k : ℝ) * (criticalExponent - 1) := by
    linarith [Int.sub_one_lt_floor ((k : ℝ) * (criticalExponent - 1) + θ)]
  have hhigh : (⌊(k : ℝ) * (criticalExponent - 1) + θ⌋ : ℝ) -
      (k : ℝ) * (criticalExponent - 1) < 1 := by
    linarith [Int.floor_le ((k : ℝ) * (criticalExponent - 1) + θ)]
  exact div_lt_div_of_pos_right (abs_lt.mpr ⟨hlow, hhigh⟩) hk_pos

/-- For every $\theta \in [0, 1)$, the real drift of the mechanical critical code vanishes as
$k \to \infty$. -/
theorem tendsto_realDrift_mechanicalCode {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    Filter.Tendsto (fun k ↦ realDrift (mechanicalCode θ) k) Filter.atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    tendsto_one_div_atTop_nhds_zero_nat ?_ ?_
  · exact Filter.Eventually.of_forall fun k ↦ realDrift_nonneg (mechanicalCode θ) k
  · refine Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩
    exact (realDrift_mechanicalCode_lt_inv hθ0 hθ1 hk).le

private lemma mechanicalCode_eq_two_iff (θ : ℝ) (i : ℕ) :
    mechanicalCode θ i = 2 ↔
      ⌊Int.fract ((i : ℝ) * betaCritical) + betaCritical + θ⌋ -
        ⌊Int.fract ((i : ℝ) * betaCritical) + θ⌋ = 1 := by
  have hcast := mechanicalCode_cast_int θ i
  set x : ℝ := (i : ℝ) * betaCritical
  set m : ℤ := ⌊x⌋
  set f : ℝ := Int.fract x
  have hxf : x = (m : ℝ) + f := (Int.floor_add_fract x).symm
  have h1 : ((i + 1 : ℕ) : ℝ) * betaCritical + θ = (m : ℝ) + (f + betaCritical + θ) := by
    push_cast
    linarith [hxf]
  have h2 : (i : ℝ) * betaCritical + θ = (m : ℝ) + (f + θ) := by
    linarith [hxf]
  rw [h1, h2, Int.floor_intCast_add, Int.floor_intCast_add] at hcast
  constructor
  · intro h
    have hz : (mechanicalCode θ i : ℤ) = 2 := by exact_mod_cast h
    omega
  · intro h
    have hz : (mechanicalCode θ i : ℤ) = 2 := by omega
    exact_mod_cast hz

private lemma floor_eq_one_of_bounds {x : ℝ} (h1 : 1 ≤ x) (h2 : x < 2) : ⌊x⌋ = 1 :=
  Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩

private lemma floor_eq_two_of_bounds {x : ℝ} (h1 : 2 ≤ x) (h2 : x < 3) : ⌊x⌋ = 2 :=
  Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩

/-- Lebesgue measure of the phases $\theta \in [0, 1)$ producing exponent $2$ at step $i$:
$\mathrm{vol}\{\theta \in [0, 1) \mid a_{i+1}(\theta) = 2\} = \beta = \log_2 3 - 1$. -/
theorem volume_mechanicalCode_eq_two (i : ℕ) :
    MeasureTheory.volume {θ ∈ Set.Ico (0 : ℝ) 1 | mechanicalCode θ i = 2} =
      ENNReal.ofReal betaCritical := by
  set f : ℝ := Int.fract ((i : ℝ) * betaCritical) with hf_def
  have hf0 : 0 ≤ f := Int.fract_nonneg _
  have hf1 : f < 1 := Int.fract_lt_one _
  have hb0 : 0 < betaCritical := zero_lt_betaCritical
  have hb1 : betaCritical < 1 := betaCritical_lt_one
  by_cases hfb : f + betaCritical < 1
  · have hset :
        {θ ∈ Set.Ico (0 : ℝ) 1 | mechanicalCode θ i = 2} =
          Set.Ico (1 - f - betaCritical) (1 - f) := by
      ext θ
      simp only [Set.mem_ofPred_eq, Set.mem_Ico, mechanicalCode_eq_two_iff, ← hf_def]
      constructor
      · rintro ⟨⟨hθ0, hθ1⟩, hdiff⟩
        refine ⟨?_, ?_⟩
        · by_contra hlt
          push Not at hlt
          have hfl1 : ⌊f + betaCritical + θ⌋ = 0 :=
            Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
          have hfl0 : ⌊f + θ⌋ = 0 :=
            Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
          omega
        · by_contra hle
          push Not at hle
          have hfl1 : ⌊f + betaCritical + θ⌋ = 1 :=
            floor_eq_one_of_bounds (by linarith) (by linarith)
          have hfl0 : ⌊f + θ⌋ = 1 :=
            floor_eq_one_of_bounds (by linarith) (by linarith)
          omega
      · rintro ⟨hle, hlt⟩
        refine ⟨⟨by linarith, by linarith⟩, ?_⟩
        have hfl1 : ⌊f + betaCritical + θ⌋ = 1 :=
          floor_eq_one_of_bounds (by linarith) (by linarith)
        have hfl0 : ⌊f + θ⌋ = 0 :=
          Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
        omega
    rw [hset, Real.volume_Ico]
    congr 1
    ring
  · have hset :
        {θ ∈ Set.Ico (0 : ℝ) 1 | mechanicalCode θ i = 2} =
          Set.Ico 0 (1 - f) ∪ Set.Ico (2 - f - betaCritical) 1 := by
      ext θ
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ico, mechanicalCode_eq_two_iff,
        ← hf_def]
      constructor
      · rintro ⟨⟨hθ0, hθ1⟩, hdiff⟩
        by_cases hlt : θ < 1 - f
        · exact Or.inl ⟨hθ0, hlt⟩
        · refine Or.inr ⟨?_, hθ1⟩
          have hfl0 : ⌊f + θ⌋ = 1 :=
            floor_eq_one_of_bounds (by linarith) (by linarith)
          have hfl1 : ⌊f + betaCritical + θ⌋ = 2 := by omega
          have h2le : ((2 : ℤ) : ℝ) ≤ f + betaCritical + θ := (Int.floor_eq_iff.mp hfl1).1
          norm_num at h2le
          linarith
      · rintro (⟨hθ0, hlt⟩ | ⟨hle, hθ1⟩)
        · refine ⟨⟨hθ0, by linarith⟩, ?_⟩
          have hfl0 : ⌊f + θ⌋ = 0 :=
            Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
          have hfl1 : ⌊f + betaCritical + θ⌋ = 1 :=
            floor_eq_one_of_bounds (by linarith) (by linarith)
          omega
        · refine ⟨⟨by linarith, hθ1⟩, ?_⟩
          have hfl0 : ⌊f + θ⌋ = 1 :=
            floor_eq_one_of_bounds (by linarith) (by linarith)
          have hfl1 : ⌊f + betaCritical + θ⌋ = 2 :=
            floor_eq_two_of_bounds (by linarith) (by linarith)
          omega
    have hdisj : Disjoint (Set.Ico (0 : ℝ) (1 - f)) (Set.Ico (2 - f - betaCritical) 1) :=
      Set.disjoint_left.mpr fun _ hx1 hx2 ↦ by linarith [hx1.2, hx2.1]
    rw [hset, MeasureTheory.measure_union hdisj measurableSet_Ico, Real.volume_Ico,
      Real.volume_Ico, ← ENNReal.ofReal_add (by linarith) (by linarith)]
    congr 1
    ring

end Papers.arxiv_2607_10041
