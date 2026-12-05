module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Sun Mao, Lei Liu, Kun Yang, F. Richard Yu, Duist Niyato, and Chau Yuen,
   "Resource Allocation for STAR-RIS-enhanced Metaverse Systems with Augmented Reality",
   arXiv:2602.17123 (v1), https://arxiv.org/abs/2602.17123v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2602_17123.Defs

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# SDMA Transmit Power Control and Fenchel Conjugate Duality

Fenchel conjugate logarithmic duality (Lemma 1), surrogate uplink transmission rate bounds
(eqs. (8) and (10)), equivalence of the fractional and epigraph-transformed power control
subproblems (9) and (11), and convexity of the SDMA transmit power control subproblem (Theorem 1)
for STAR-RIS-enhanced Metaverse AR systems (`arXiv:2602.17123v1`).

## Main declarations

- **Fenchel conjugate duality**: `fenchelLogBound`, `fenchelLogEq_iff`, `fenchelLogSup`.
- **Surrogate rate lower bound**: `sdmaRateSurrogate_le_sdmaRate`,
  `sdmaRateSurrogate_eq_sdmaRate_of_auxUpdate`, `sdmaRateSurrogate_eq_iff`.
- **Subproblem equivalence & convexity**: `powerSubproblem_equiv`,
  `concaveOn_sdmaRateSurrogate`, `convexOn_inv_sub`, `convex_powerSubproblemFeasible`,
  `convexOn_powerSubproblemObj`.

## Source correspondence

Corresponds to Section III and Section III-A of Sun Mao et al.,
*Resource Allocation for STAR-RIS-enhanced Metaverse Systems with Augmented Reality*,
`arXiv:2602.17123v1`:
- Lemma 1 (eq. (7)), surrogate rate transformation (eq. (8)), and auxiliary update (eq. (30)).
- Subproblems (9) and (11) and Theorem 1 (convexity of problem (11)).

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2602_17123

/-! ### 1. Fenchel Conjugate Logarithmic Duality (Lemma 1, Eq. (7)) -/

/-- Fenchel conjugate logarithmic upper bound: for any `a > 0` and `b > 0`,
`-b * a + ln b + 1 ≤ -ln a`. -/
theorem fenchelLogBound {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    -b * a + Real.log b + 1 ≤ -Real.log a := by
  have hab : 0 < a * b := mul_pos ha hb
  have hlog : Real.log (a * b) ≤ a * b - 1 := Real.log_le_sub_one_of_pos hab
  rw [Real.log_mul ha.ne' hb.ne'] at hlog
  linarith

/-- Equality in the Fenchel logarithmic bound holds for `a > 0` and `b > 0` if and only if
`b = a⁻¹`. -/
theorem fenchelLogEq_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    -b * a + Real.log b + 1 = -Real.log a ↔ b = a⁻¹ := by
  have hab : 0 < a * b := mul_pos ha hb
  constructor
  · intro h
    have hlog : Real.log (a * b) = a * b - 1 := by
      rw [Real.log_mul ha.ne' hb.ne']
      linarith
    have hab1 : a * b = 1 := by
      by_contra hne
      exact (Real.log_lt_sub_one_of_pos hab hne).ne hlog
    exact eq_inv_of_mul_eq_one_right hab1
  · rintro rfl
    have hinv : a⁻¹ * a = 1 := inv_mul_cancel₀ ha.ne'
    rw [Real.log_inv]
    linarith

/-- Variational supremum form of Fenchel logarithmic duality: for `a > 0`,
`sSup {v | ∃ b > 0, v = -b * a + ln b + 1} = -ln a`. -/
theorem fenchelLogSup {a : ℝ} (ha : 0 < a) :
    sSup {v : ℝ | ∃ b : ℝ, 0 < b ∧ v = -b * a + Real.log b + 1} = -Real.log a := by
  refine IsGreatest.csSup_eq ⟨⟨a⁻¹, inv_pos.mpr ha, ?_⟩, ?_⟩
  · exact ((fenchelLogEq_iff ha (inv_pos.mpr ha)).mpr rfl).symm
  · rintro v ⟨b, hb, rfl⟩
    exact fenchelLogBound ha hb

/-! ### 2. Surrogate Uplink Transmission Rate Lower Bound (Eqs. (8), (10), and (30)) -/

section SurrogateRate

variable {K N : ℕ} (net : StarRisNetwork K N)

private lemma bandwidth_div_log_two_pos : 0 < net.bandwidth / Real.log 2 :=
  div_pos net.bandwidth_pos (Real.log_pos one_lt_two)

/-- Surrogate uplink rate lower bound: for any nonnegative transmit power vector `p` and positive
auxiliary parameter `y_k > 0`, `sdmaRateSurrogate net p cfg y k ≤ sdmaRate net p cfg k`. -/
theorem sdmaRateSurrogate_le_sdmaRate {p : Fin K → ℝ} (hp : ∀ j, 0 ≤ p j)
    (cfg : StarRisConfig N) {y : Fin K → ℝ} (k : Fin K) (hy : 0 < y k) :
    sdmaRateSurrogate net p cfg y k ≤ sdmaRate net p cfg k := by
  rw [sdmaRateSurrogate_def, sdmaRate_eq_log_ratio net hp cfg k]
  have hint : 0 < sdmaInterference net p cfg k := sdmaInterference_pos net hp cfg k
  have hfenchel := fenchelLogBound hint hy
  have hcore :
      Real.log (sdmaSignalPlusInterference net p cfg) -
        y k * sdmaInterference net p cfg k + Real.log (y k) + 1 ≤
      Real.log (sdmaSignalPlusInterference net p cfg) -
        Real.log (sdmaInterference net p cfg k) := by
    linarith
  exact mul_le_mul_of_nonneg_left hcore (bandwidth_div_log_two_pos net).le

/-- Exact attainment of the true uplink rate `sdmaRate` at the Fenchel conjugate auxiliary
variable `auxUpdate net p cfg`. -/
theorem sdmaRateSurrogate_eq_sdmaRate_of_auxUpdate {p : Fin K → ℝ} (hp : ∀ j, 0 ≤ p j)
    (cfg : StarRisConfig N) (k : Fin K) :
    sdmaRateSurrogate net p cfg (auxUpdate net p cfg) k = sdmaRate net p cfg k := by
  rw [sdmaRateSurrogate_def, sdmaRate_eq_log_ratio net hp cfg k, auxUpdate_def]
  have hint : 0 < sdmaInterference net p cfg k := sdmaInterference_pos net hp cfg k
  have heq := (fenchelLogEq_iff hint (inv_pos.mpr hint)).mpr rfl
  have hcore :
      Real.log (sdmaSignalPlusInterference net p cfg) -
        (sdmaInterference net p cfg k)⁻¹ * sdmaInterference net p cfg k +
        Real.log (sdmaInterference net p cfg k)⁻¹ + 1 =
      Real.log (sdmaSignalPlusInterference net p cfg) -
        Real.log (sdmaInterference net p cfg k) := by
    linarith
  rw [hcore]

/-- Characterization of equality `sdmaRateSurrogate net p cfg y k = sdmaRate net p cfg k` for
`y_k > 0`: equality holds if and only if `y k = auxUpdate net p cfg k`. -/
theorem sdmaRateSurrogate_eq_iff {p : Fin K → ℝ} (hp : ∀ j, 0 ≤ p j)
    (cfg : StarRisConfig N) {y : Fin K → ℝ} (k : Fin K) (hy : 0 < y k) :
    sdmaRateSurrogate net p cfg y k = sdmaRate net p cfg k ↔
      y k = auxUpdate net p cfg k := by
  rw [sdmaRateSurrogate_def, sdmaRate_eq_log_ratio net hp cfg k, auxUpdate_def]
  have hint : 0 < sdmaInterference net p cfg k := sdmaInterference_pos net hp cfg k
  have hpos : net.bandwidth / Real.log 2 ≠ 0 := (bandwidth_div_log_two_pos net).ne'
  constructor
  · intro h
    have hmul := mul_left_cancel₀ hpos h
    exact (fenchelLogEq_iff hint hy).mp (by linarith)
  · intro h
    have heq := (fenchelLogEq_iff hint hy).mpr h
    congr 1
    linarith

/-- Strict positivity of `sdmaRate net p cfg k` implies strict positivity of `p k` and
`effectiveGain net cfg k`. -/
lemma pos_power_and_gain_of_sdmaRate_pos {p : Fin K → ℝ} (hp : ∀ j, 0 ≤ p j)
    {cfg : StarRisConfig N} {k : Fin K} (hR : 0 < sdmaRate net p cfg k) :
    0 < p k ∧ 0 < effectiveGain net cfg k := by
  rw [sdmaRate_def] at hR
  have hlog : 0 < Real.logb 2
      (1 + p k * effectiveGain net cfg k / sdmaInterference net p cfg k) :=
    pos_of_mul_pos_right hR net.bandwidth_pos.le
  rw [Real.logb, div_pos_iff] at hlog
  have hnum : 0 < Real.log
      (1 + p k * effectiveGain net cfg k / sdmaInterference net p cfg k) := by
    rcases hlog with ⟨hnum, _⟩ | ⟨_, hden⟩
    · exact hnum
    · exfalso
      linarith [Real.log_pos one_lt_two]
  have hpos_arg : 0 < 1 + p k * effectiveGain net cfg k / sdmaInterference net p cfg k := by
    have hnn1 : 0 ≤ p k := hp k
    have hnn2 : 0 ≤ effectiveGain net cfg k := effectiveGain_nonneg net cfg k
    have hpos3 : 0 < sdmaInterference net p cfg k := sdmaInterference_pos net hp cfg k
    positivity
  have hlt1 : 1 < 1 + p k * effectiveGain net cfg k / sdmaInterference net p cfg k :=
    (Real.log_pos_iff hpos_arg.le).mp hnum
  have hfrac : 0 < p k * effectiveGain net cfg k / sdmaInterference net p cfg k := by linarith
  by_contra hnot
  push Not at hnot
  have hp0 : p k = 0 := le_antisymm (by
    by_cases hp_pos : 0 < p k
    · exfalso
      have hg0 : effectiveGain net cfg k = 0 :=
        le_antisymm (hnot hp_pos) (effectiveGain_nonneg net cfg k)
      rw [hg0, mul_zero, zero_div] at hfrac
      exact lt_irrefl 0 hfrac
    · exact not_lt.mp hp_pos) (hp k)
  rw [hp0, zero_mul, zero_div] at hfrac
  exact lt_irrefl 0 hfrac

end SurrogateRate

/-! ### 3. Power Control Subproblem Equivalence (Eqs. (9) ↔ (11)) -/

section PowerSubproblemEquiv

variable {K N : ℕ} (net : StarRisNetwork K N)

/-- Equivalence between the fractional power control subproblem and the epigraph-transformed
subproblem `IsPowerSubproblemFeasible` when `E_{l,k} < E_{k,max}`. -/
theorem powerSubproblem_equiv (fL fS : Fin K → ℝ) (cfg : StarRisConfig N)
    (y p : Fin K → ℝ) (t : ℝ)
    (hEl : ∀ k, localEnergy net fL k < net.userMaxEnergy k) :
    ((∀ k, 0 ≤ p k ∧ p k ≤ net.userMaxPower k) ∧
     (∀ k, 0 < sdmaRateSurrogate net p cfg y k) ∧
     (∀ k, localLatency net fL k +
       net.pixelBits * net.modelSize k ^ 2 / sdmaRateSurrogate net p cfg y k +
       edgeLatency net fS k ≤ t) ∧
     (∀ k, localEnergy net fL k +
       net.pixelBits * p k * net.modelSize k ^ 2 / sdmaRateSurrogate net p cfg y k ≤
       net.userMaxEnergy k)) ↔
    IsPowerSubproblemFeasible net fL fS cfg y p t := by
  rw [isPowerSubproblemFeasible_def]
  constructor
  · rintro ⟨hp, hR, hT, hE⟩
    refine ⟨hp, hR, fun k ↦ ?_, fun k ↦ ?_, hEl, fun k ↦ ?_⟩
    · have hcomm : 0 < net.pixelBits * net.modelSize k ^ 2 / sdmaRateSurrogate net p cfg y k :=
        div_pos (mul_pos net.pixelBits_pos (sq_pos_of_pos (net.modelSize_pos k))) (hR k)
      linarith [hT k]
    · have hdt : 0 < t - localLatency net fL k - edgeLatency net fS k := by
        have hcomm : 0 < net.pixelBits * net.modelSize k ^ 2 / sdmaRateSurrogate net p cfg y k :=
          div_pos (mul_pos net.pixelBits_pos (sq_pos_of_pos (net.modelSize_pos k))) (hR k)
        linarith [hT k]
      rw [div_le_iff₀ hdt]
      have hT' : net.pixelBits * net.modelSize k ^ 2 / sdmaRateSurrogate net p cfg y k ≤
          t - localLatency net fL k - edgeLatency net fS k := by linarith [hT k]
      rw [div_le_iff₀ (hR k)] at hT'
      linarith
    · have hdE : 0 < net.userMaxEnergy k - localEnergy net fL k := sub_pos.mpr (hEl k)
      rw [div_le_iff₀ hdE]
      have hE' : net.pixelBits * p k * net.modelSize k ^ 2 / sdmaRateSurrogate net p cfg y k ≤
          net.userMaxEnergy k - localEnergy net fL k := by linarith [hE k]
      rw [div_le_iff₀ (hR k)] at hE'
      linarith
  · rintro ⟨hp, hR, hdt, hT, hEl', hE⟩
    refine ⟨hp, hR, fun k ↦ ?_, fun k ↦ ?_⟩
    · have hdt' : 0 < t - localLatency net fL k - edgeLatency net fS k := by linarith [hdt k]
      have hTk := (div_le_iff₀ hdt').mp (hT k)
      have hdiv : net.pixelBits * net.modelSize k ^ 2 / sdmaRateSurrogate net p cfg y k ≤
          t - localLatency net fL k - edgeLatency net fS k :=
        (div_le_iff₀ (hR k)).mpr (by linarith)
      linarith
    · have hdE : 0 < net.userMaxEnergy k - localEnergy net fL k := sub_pos.mpr (hEl' k)
      have hEk := (div_le_iff₀ hdE).mp (hE k)
      have hdiv : net.pixelBits * p k * net.modelSize k ^ 2 / sdmaRateSurrogate net p cfg y k ≤
          net.userMaxEnergy k - localEnergy net fL k :=
        (div_le_iff₀ (hR k)).mpr (by linarith)
      linarith

end PowerSubproblemEquiv

/-! ### 4. Convexity of the Power Control Subproblem (Theorem 1) -/

section Convexity

variable {K N : ℕ} (net : StarRisNetwork K N)

private lemma sdmaSignalPlusInterference_comb {p₁ p₂ : Fin K → ℝ} {cfg : StarRisConfig N}
    {a b : ℝ} (hab : a + b = 1) :
    sdmaSignalPlusInterference net (a • p₁ + b • p₂) cfg =
      a * sdmaSignalPlusInterference net p₁ cfg + b * sdmaSignalPlusInterference net p₂ cfg := by
  rw [sdmaSignalPlusInterference_def, sdmaSignalPlusInterference_def,
    sdmaSignalPlusInterference_def]
  have hsum :
      ∑ j : Fin K, (a • p₁ + b • p₂) j * effectiveGain net cfg j =
        a * (∑ j : Fin K, p₁ j * effectiveGain net cfg j) +
        b * (∑ j : Fin K, p₂ j * effectiveGain net cfg j) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
      Finset.mul_sum]
    refine congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun j _ ↦ by ring)
      (Finset.sum_congr rfl fun j _ ↦ by ring)
  rw [hsum]
  calc
    a * (∑ j : Fin K, p₁ j * effectiveGain net cfg j) +
        b * (∑ j : Fin K, p₂ j * effectiveGain net cfg j) +
        net.bandwidth * net.noisePsd
      = a * (∑ j : Fin K, p₁ j * effectiveGain net cfg j) +
          b * (∑ j : Fin K, p₂ j * effectiveGain net cfg j) +
          (a + b) * (net.bandwidth * net.noisePsd) := by rw [hab, one_mul]
    _ = a * ((∑ j : Fin K, p₁ j * effectiveGain net cfg j) + net.bandwidth * net.noisePsd) +
          b * ((∑ j : Fin K, p₂ j * effectiveGain net cfg j) + net.bandwidth * net.noisePsd) := by
        ring

private lemma sdmaInterference_comb {p₁ p₂ : Fin K → ℝ} {cfg : StarRisConfig N} (k : Fin K)
    {a b : ℝ} (hab : a + b = 1) :
    sdmaInterference net (a • p₁ + b • p₂) cfg k =
      a * sdmaInterference net p₁ cfg k + b * sdmaInterference net p₂ cfg k := by
  rw [sdmaInterference_def, sdmaInterference_def, sdmaInterference_def]
  have hsum :
      ∑ j ∈ Finset.univ.erase k, (a • p₁ + b • p₂) j * effectiveGain net cfg j =
        a * (∑ j ∈ Finset.univ.erase k, p₁ j * effectiveGain net cfg j) +
        b * (∑ j ∈ Finset.univ.erase k, p₂ j * effectiveGain net cfg j) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
      Finset.mul_sum]
    refine congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun j _ ↦ by ring)
      (Finset.sum_congr rfl fun j _ ↦ by ring)
  rw [hsum]
  calc
    a * (∑ j ∈ Finset.univ.erase k, p₁ j * effectiveGain net cfg j) +
        b * (∑ j ∈ Finset.univ.erase k, p₂ j * effectiveGain net cfg j) +
        net.bandwidth * net.noisePsd
      = a * (∑ j ∈ Finset.univ.erase k, p₁ j * effectiveGain net cfg j) +
          b * (∑ j ∈ Finset.univ.erase k, p₂ j * effectiveGain net cfg j) +
          (a + b) * (net.bandwidth * net.noisePsd) := by rw [hab, one_mul]
    _ = a * ((∑ j ∈ Finset.univ.erase k, p₁ j * effectiveGain net cfg j) +
            net.bandwidth * net.noisePsd) +
          b * ((∑ j ∈ Finset.univ.erase k, p₂ j * effectiveGain net cfg j) +
            net.bandwidth * net.noisePsd) := by
        ring

/-- Concavity of the surrogate uplink rate `sdmaRateSurrogate net · cfg y k` on the nonnegative
orthant `{p : Fin K → ℝ | ∀ j, 0 ≤ p j}`. -/
theorem concaveOn_sdmaRateSurrogate (cfg : StarRisConfig N) (y : Fin K → ℝ) (k : Fin K) :
    ConcaveOn ℝ {p : Fin K → ℝ | ∀ j, 0 ≤ p j} (fun p ↦ sdmaRateSurrogate net p cfg y k) := by
  refine ⟨fun p₁ hp₁ p₂ hp₂ a b ha hb _ j ↦
      add_nonneg (mul_nonneg ha (hp₁ j)) (mul_nonneg hb (hp₂ j)),
    fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ ?_⟩
  dsimp only
  rw [sdmaRateSurrogate_def, sdmaRateSurrogate_def, sdmaRateSurrogate_def]
  have hs₁ : sdmaSignalPlusInterference net p₁ cfg ∈ Set.Ioi (0 : ℝ) :=
    sdmaSignalPlusInterference_pos net hp₁ cfg
  have hs₂ : sdmaSignalPlusInterference net p₂ cfg ∈ Set.Ioi (0 : ℝ) :=
    sdmaSignalPlusInterference_pos net hp₂ cfg
  have hlog :
      a * Real.log (sdmaSignalPlusInterference net p₁ cfg) +
        b * Real.log (sdmaSignalPlusInterference net p₂ cfg) ≤
      Real.log (sdmaSignalPlusInterference net (a • p₁ + b • p₂) cfg) := by
    rw [sdmaSignalPlusInterference_comb net hab]
    set u := sdmaSignalPlusInterference net p₁ cfg
    set v := sdmaSignalPlusInterference net p₂ cfg
    have hu : 0 < u := hs₁
    have hv : 0 < v := hs₂
    have hw : 0 < a * u + b * v := by
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · rw [zero_add] at hab
        rw [hab, zero_mul, zero_add, one_mul]
        exact hv
      · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hu) (mul_nonneg hb hv.le)
    have h1 : Real.log u - Real.log (a * u + b * v) ≤ u / (a * u + b * v) - 1 := by
      rw [← Real.log_div hu.ne' hw.ne']
      exact Real.log_le_sub_one_of_pos (div_pos hu hw)
    have h2 : Real.log v - Real.log (a * u + b * v) ≤ v / (a * u + b * v) - 1 := by
      rw [← Real.log_div hv.ne' hw.ne']
      exact Real.log_le_sub_one_of_pos (div_pos hv hw)
    have hcomb :
        a * (Real.log u - Real.log (a * u + b * v)) +
          b * (Real.log v - Real.log (a * u + b * v)) ≤
        a * (u / (a * u + b * v) - 1) + b * (v / (a * u + b * v) - 1) :=
      add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
    have hrhs : a * (u / (a * u + b * v) - 1) + b * (v / (a * u + b * v) - 1) = 0 := by
      have hw' : a * u + b * v ≠ 0 := hw.ne'
      calc
        a * (u / (a * u + b * v) - 1) + b * (v / (a * u + b * v) - 1)
          = (a * u + b * v) / (a * u + b * v) - (a + b) := by ring
        _ = 1 - 1 := by rw [div_self hw', hab]
        _ = 0 := sub_self 1
    have hlhs :
        a * (Real.log u - Real.log (a * u + b * v)) +
          b * (Real.log v - Real.log (a * u + b * v)) =
        a * Real.log u + b * Real.log v - Real.log (a * u + b * v) := by
      calc
        a * (Real.log u - Real.log (a * u + b * v)) +
            b * (Real.log v - Real.log (a * u + b * v))
          = a * Real.log u + b * Real.log v - (a + b) * Real.log (a * u + b * v) := by ring
        _ = a * Real.log u + b * Real.log v - Real.log (a * u + b * v) := by rw [hab, one_mul]
    linarith
  have hint := sdmaInterference_comb net (p₁ := p₁) (p₂ := p₂) (cfg := cfg) k hab
  have hconst : Real.log (y k) + 1 = a * (Real.log (y k) + 1) + b * (Real.log (y k) + 1) := by
    calc
      Real.log (y k) + 1 = (a + b) * (Real.log (y k) + 1) := by rw [hab, one_mul]
      _ = a * (Real.log (y k) + 1) + b * (Real.log (y k) + 1) := by ring
  have hcore :
      a * (Real.log (sdmaSignalPlusInterference net p₁ cfg) -
            y k * sdmaInterference net p₁ cfg k + Real.log (y k) + 1) +
        b * (Real.log (sdmaSignalPlusInterference net p₂ cfg) -
            y k * sdmaInterference net p₂ cfg k + Real.log (y k) + 1) ≤
      Real.log (sdmaSignalPlusInterference net (a • p₁ + b • p₂) cfg) -
        y k * sdmaInterference net (a • p₁ + b • p₂) cfg k + Real.log (y k) + 1 := by
    rw [hint]
    linarith
  have hscale := mul_le_mul_of_nonneg_left hcore (bandwidth_div_log_two_pos net).le
  simp only [smul_eq_mul]
  linarith

/-- Convexity of the shifted inverse function `t ↦ c / (t - c₀)` on `(c₀, ∞)` for `c ≥ 0`. -/
theorem convexOn_inv_sub {c : ℝ} (hc : 0 ≤ c) (c₀ : ℝ) :
    ConvexOn ℝ (Set.Ioi c₀) (fun t : ℝ ↦ c / (t - c₀)) := by
  refine ⟨convex_Ioi c₀, fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ ?_⟩
  dsimp only
  have h₁ : 0 < t₁ - c₀ := sub_pos.mpr ht₁
  have h₂ : 0 < t₂ - c₀ := sub_pos.mpr ht₂
  have hcomb : 0 < a * t₁ + b * t₂ - c₀ := by
    have hsub_eq : a * t₁ + b * t₂ - c₀ = a * (t₁ - c₀) + b * (t₂ - c₀) := by
      calc
        a * t₁ + b * t₂ - c₀ = a * t₁ + b * t₂ - (a + b) * c₀ := by rw [hab, one_mul]
        _ = a * (t₁ - c₀) + b * (t₂ - c₀) := by ring
    rw [hsub_eq]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_add] at hab
      rw [hab, zero_mul, zero_add, one_mul]
      exact h₂
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos h₁) (mul_nonneg hb h₂.le)
  have hdiff :
      a * (c / (t₁ - c₀)) + b * (c / (t₂ - c₀)) - c / (a * t₁ + b * t₂ - c₀) =
        c * (a * b * (t₁ - t₂) ^ 2) /
          ((t₁ - c₀) * (t₂ - c₀) * (a * t₁ + b * t₂ - c₀)) := by
    have ha_eq : a = 1 - b := eq_sub_of_add_eq hab
    have h₁' : t₁ - c₀ ≠ 0 := h₁.ne'
    have h₂' : t₂ - c₀ ≠ 0 := h₂.ne'
    have hc' : a * t₁ + b * t₂ - c₀ ≠ 0 := hcomb.ne'
    subst ha_eq
    field_simp
    ring
  have hnonneg :
      0 ≤ c * (a * b * (t₁ - t₂) ^ 2) /
          ((t₁ - c₀) * (t₂ - c₀) * (a * t₁ + b * t₂ - c₀)) :=
    div_nonneg (mul_nonneg hc (mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)))
      (mul_pos (mul_pos h₁ h₂) hcomb).le
  rw [← hdiff] at hnonneg
  simpa only [smul_eq_mul] using sub_nonneg.mp hnonneg

/-- Convexity of the feasible set
`{x : (Fin K → ℝ) × ℝ | IsPowerSubproblemFeasible net fL fS cfg y x.1 x.2}` in `(p, t)`. -/
theorem convex_powerSubproblemFeasible (fL fS : Fin K → ℝ) (cfg : StarRisConfig N)
    (y : Fin K → ℝ) :
    Convex ℝ {x : (Fin K → ℝ) × ℝ | IsPowerSubproblemFeasible net fL fS cfg y x.1 x.2} := by
  rintro ⟨p₁, t₁⟩ hx₁ ⟨p₂, t₂⟩ hx₂ a b ha hb hab
  rw [Set.mem_ofPred_eq, isPowerSubproblemFeasible_def] at hx₁ hx₂ ⊢
  rcases hx₁ with ⟨hp₁, hR₁, hdt₁, hT₁, hEl₁, hE₁⟩
  rcases hx₂ with ⟨hp₂, hR₂, hdt₂, hT₂, hEl₂, hE₂⟩
  have hp₁_nn : ∀ j, 0 ≤ p₁ j := fun j ↦ (hp₁ j).1
  have hp₂_nn : ∀ j, 0 ≤ p₂ j := fun j ↦ (hp₂ j).1
  have hconc := fun k ↦ (concaveOn_sdmaRateSurrogate net cfg y k).2 hp₁_nn hp₂_nn ha hb hab
  refine ⟨fun k ↦ ⟨add_nonneg (mul_nonneg ha (hp₁ k).1) (mul_nonneg hb (hp₂ k).1), ?_⟩,
      fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, hEl₁, fun k ↦ ?_⟩
  · calc
      (a • p₁ + b • p₂) k = a * p₁ k + b * p₂ k := rfl
      _ ≤ a * net.userMaxPower k + b * net.userMaxPower k :=
        add_le_add (mul_le_mul_of_nonneg_left (hp₁ k).2 ha)
          (mul_le_mul_of_nonneg_left (hp₂ k).2 hb)
      _ = (a + b) * net.userMaxPower k := by ring
      _ = net.userMaxPower k := by rw [hab, one_mul]
  · have hpos :
        0 < a * sdmaRateSurrogate net p₁ cfg y k + b * sdmaRateSurrogate net p₂ cfg y k := by
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · rw [zero_add] at hab
        rw [hab, zero_mul, zero_add, one_mul]
        exact hR₂ k
      · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hR₁ k))
          (mul_nonneg hb (hR₂ k).le)
    exact hpos.trans_le (hconc k)
  · calc
      localLatency net fL k + edgeLatency net fS k
        = (a + b) * (localLatency net fL k + edgeLatency net fS k) := by rw [hab, one_mul]
      _ = a * (localLatency net fL k + edgeLatency net fS k) +
            b * (localLatency net fL k + edgeLatency net fS k) := by ring
      _ < a * t₁ + b * t₂ := by
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · rw [zero_add] at hab
          rw [hab, zero_mul, zero_add, one_mul, zero_mul, zero_add, one_mul]
          exact hdt₂ k
        · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hdt₁ k) ha_pos)
            (mul_le_mul_of_nonneg_left (hdt₂ k).le hb)
      _ = (a • (p₁, t₁) + b • (p₂, t₂)).2 := rfl
  · set c₀ : ℝ := localLatency net fL k + edgeLatency net fS k
    set c : ℝ := net.pixelBits * net.modelSize k ^ 2
    have hc : 0 ≤ c := mul_nonneg net.pixelBits_pos.le (sq_nonneg _)
    have hinv := (convexOn_inv_sub hc c₀).2 (hdt₁ k) (hdt₂ k) ha hb hab
    have hsub1 : t₁ - localLatency net fL k - edgeLatency net fS k = t₁ - c₀ := by ring
    have hsub2 : t₂ - localLatency net fL k - edgeLatency net fS k = t₂ - c₀ := by ring
    have hsub3 : (a • (p₁, t₁) + b • (p₂, t₂)).2 - localLatency net fL k - edgeLatency net fS k =
        a * t₁ + b * t₂ - c₀ := by
      simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul, c₀]
      ring
    rw [hsub3]
    calc
      c / (a * t₁ + b * t₂ - c₀)
        ≤ a * (c / (t₁ - c₀)) + b * (c / (t₂ - c₀)) := hinv
      _ ≤ a * sdmaRateSurrogate net p₁ cfg y k + b * sdmaRateSurrogate net p₂ cfg y k := by
        rw [← hsub1, ← hsub2]
        exact add_le_add (mul_le_mul_of_nonneg_left (hT₁ k) ha)
          (mul_le_mul_of_nonneg_left (hT₂ k) hb)
      _ ≤ sdmaRateSurrogate net (a • (p₁, t₁) + b • (p₂, t₂)).1 cfg y k := hconc k
  · have hlin :
        net.pixelBits * (a • (p₁, t₁) + b • (p₂, t₂)).1 k * net.modelSize k ^ 2 /
          (net.userMaxEnergy k - localEnergy net fL k) =
        a * (net.pixelBits * p₁ k * net.modelSize k ^ 2 /
          (net.userMaxEnergy k - localEnergy net fL k)) +
        b * (net.pixelBits * p₂ k * net.modelSize k ^ 2 /
          (net.userMaxEnergy k - localEnergy net fL k)) := by
      simp only [Prod.smul_fst, Prod.fst_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hlin]
    calc
      a * (net.pixelBits * p₁ k * net.modelSize k ^ 2 /
            (net.userMaxEnergy k - localEnergy net fL k)) +
          b * (net.pixelBits * p₂ k * net.modelSize k ^ 2 /
            (net.userMaxEnergy k - localEnergy net fL k))
        ≤ a * sdmaRateSurrogate net p₁ cfg y k + b * sdmaRateSurrogate net p₂ cfg y k :=
          add_le_add (mul_le_mul_of_nonneg_left (hE₁ k) ha)
            (mul_le_mul_of_nonneg_left (hE₂ k) hb)
      _ ≤ sdmaRateSurrogate net (a • (p₁, t₁) + b • (p₂, t₂)).1 cfg y k := hconc k

/-- Convexity of the epigraph objective `(p, t) ↦ t` on the convex feasible set of
`IsPowerSubproblemFeasible net fL fS cfg y`. -/
theorem convexOn_powerSubproblemObj (fL fS : Fin K → ℝ) (cfg : StarRisConfig N)
    (y : Fin K → ℝ) :
    ConvexOn ℝ {x : (Fin K → ℝ) × ℝ | IsPowerSubproblemFeasible net fL fS cfg y x.1 x.2}
      (fun x ↦ x.2) := by
  refine ⟨convex_powerSubproblemFeasible net fL fS cfg y, fun x₁ _ x₂ _ a b _ _ _ ↦ ?_⟩
  simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul, le_refl]

end Convexity

end Papers.arxiv_2602_17123
