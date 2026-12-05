module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Songita Das, Gourab Ghatak, Chen Quan,
   Geethu Joseph, "Information Age-Controllability Trade-offs in Communication-Constrained
   Networks", arXiv:2605.28399 (v1), https://arxiv.org/abs/2605.28399. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.RunLength
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Notation
public import Papers.arxiv_2605_28399.ControlSystem

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Run-Length Block Controllability Probability and Two-Regime Recursion

This module formalizes Lemma 2 and Theorem 1 of Section III.A of Songita Das, Gourab Ghatak,
Chen Quan, and Geethu Joseph, *Information Age-Controllability Trade-offs in
Communication-Constrained Networks* (`arXiv:2605.28399v1`).

## Main declarations

- `Papers.arxiv_2605_28399.chi`: closed-form run-length controllability function `χ(x)` for a
  block of `T` slots and controllability index `v`.
- `Papers.arxiv_2605_28399.chi_of_lt`, `Papers.arxiv_2605_28399.chi_self`,
  `Papers.arxiv_2605_28399.chi_rec`: boundary values and Pascal-identity recurrence
  `χ_T(x) = χ_{T-1}(x) + x^v (1 - x) (1 - χ_{T-v-1}(x))`.
- `Papers.arxiv_2605_28399.bernoulliBlockMeasure`, `Papers.arxiv_2605_28399.hasRunEvent`,
  `Papers.arxiv_2605_28399.prob_hasRunEvent_eq_chi`,
  `Papers.arxiv_2605_28399.prob_iIndepFun_longestRun_eq_chi`: exact probabilistic identity
  `ℙ(Õ_k = 1) = χ(p)` for i.i.d. Bernoulli(`p`) slot outcomes (Lemma 2).
- `Papers.arxiv_2605_28399.chi_nonneg`, `Papers.arxiv_2605_28399.chi_le_one`,
  `Papers.arxiv_2605_28399.chi_zero`, `Papers.arxiv_2605_28399.chi_one`,
  `Papers.arxiv_2605_28399.chi_strictMonoOn`: probability bounds, endpoint evaluations, and
  strict monotonicity of `χ(x)` on `[0, 1]` for `1 ≤ v ≤ T`.
- `Papers.arxiv_2605_28399.firstTimeControlProb`, `Papers.arxiv_2605_28399.cumControlProb`,
  `Papers.arxiv_2605_28399.cumControlProb_one`,
  `Papers.arxiv_2605_28399.one_sub_cumControlProb`,
  `Papers.arxiv_2605_28399.firstTimeControlProb_eq_mixture_prob`: first-time block
  controllability probability `π_k` (`\eqref{eq:blockprobability}`) and cumulative controllability
  state probability `P_{O_k}` (`\eqref{eq:state}`, Theorem 1).

## Source correspondence

- `main.tex` (`arXiv:2605.28399v1`):
  - Section III.A, Lemma 2 & Appendix B —
    `chi`, `chi_rec`, `prob_hasRunEvent_eq_chi`, `prob_iIndepFun_longestRun_eq_chi`.
  - Section III.A, Theorem 1, `\eqref{eq:state}`, `\eqref{eq:blockprobability}`
    — `firstTimeControlProb`, `cumControlProb`, `cumControlProb_one`,
    `one_sub_cumControlProb`, `firstTimeControlProb_eq_mixture_prob`.

## Formalization Notes

None in Lemma 2 or Theorem 1.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2605_28399

/-! ### Closed-form run-length controllability function `χ(x)` (Lemma 2) -/

section ChiDefinitionAndAlgebra

/-- Closed-form run-length controllability function `χ(x)` giving the probability of at least
`v` consecutive successful transmissions in a block of `T` slots with slot success probability
`x`. -/
def chi (T v : ℕ) (x : ℝ) : ℝ :=
  ∑ l ∈ Finset.Icc 1 ((T + 1) / (v + 1)),
    (-1 : ℝ) ^ (l + 1) * (x + ((T - l * v + 1 : ℕ) : ℝ) / l * (1 - x)) *
      ((Nat.choose (T - l * v) (l - 1) : ℕ) : ℝ) * x ^ (l * v) * (1 - x) ^ (l - 1)

/-- Defining equation for `chi`. -/
theorem chi_def (T v : ℕ) (x : ℝ) :
    chi T v x =
      ∑ l ∈ Finset.Icc 1 ((T + 1) / (v + 1)),
        (-1 : ℝ) ^ (l + 1) * (x + ((T - l * v + 1 : ℕ) : ℝ) / l * (1 - x)) *
          ((Nat.choose (T - l * v) (l - 1) : ℕ) : ℝ) * x ^ (l * v) * (1 - x) ^ (l - 1) := rfl

@[simp]
theorem chi_of_lt {T v : ℕ} (h : T < v) (x : ℝ) : chi T v x = 0 := by
  have hdiv : (T + 1) / (v + 1) = 0 := Nat.div_eq_of_lt (by omega)
  simp [chi_def, hdiv]

@[simp]
theorem chi_self {v : ℕ} (hv : 1 ≤ v) (x : ℝ) : chi v v x = x ^ v := by
  have hdiv : (v + 1) / (v + 1) = 1 := Nat.div_self (by omega)
  simp [chi_def, hdiv]

theorem chi_two_two (x : ℝ) : chi 2 2 x = x ^ 2 :=
  chi_self (by omega) x

@[simp]
theorem chi_zero {T v : ℕ} (hv : 1 ≤ v) : chi T v 0 = 0 := by
  rw [chi_def]
  refine Finset.sum_eq_zero fun l hl ↦ ?_
  rw [Finset.mem_Icc] at hl
  have hlv : l * v ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  simp [zero_pow hlv]

private lemma choose_factor_eq {T v l : ℕ} (hl1 : 1 ≤ l)
    (hl2 : l ≤ (T + 1) / (v + 1)) (x : ℝ) :
    (x + ((T - l * v + 1 : ℕ) : ℝ) / l * (1 - x)) *
        ((Nat.choose (T - l * v) (l - 1) : ℕ) : ℝ) =
      ((Nat.choose (T - l * v) (l - 1) : ℕ) : ℝ) +
        (1 - x) * ((Nat.choose (T - l * v) l : ℕ) : ℝ) := by
  have hmul : l * (v + 1) ≤ T + 1 := (Nat.le_div_iff_mul_le (Nat.succ_pos v)).mp hl2
  have hlv : l * v ≤ T := by
    have : l * v + l ≤ T + 1 := by linarith
    omega
  have hlin : l * v + l ≤ T + 1 := by linarith
  have hm : l ≤ (T - l * v) + 1 := by omega
  set m := T - l * v
  have hl_ne : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rcases Nat.lt_or_ge m l with hlt | hge
  · have hmeq : m = l - 1 := by omega
    have hch0 : Nat.choose m l = 0 := Nat.choose_eq_zero_of_lt hlt
    have hm1 : ((m + 1 : ℕ) : ℝ) = (l : ℝ) := by exact_mod_cast (by omega : m + 1 = l)
    rw [hch0, Nat.cast_zero, mul_zero, add_zero, hm1, div_self hl_ne]
    ring
  · obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
    have hpas : Nat.choose m (k + 1) * (k + 1) = Nat.choose m k * (m - k) :=
      Nat.choose_succ_right_eq m k
    have hpasR : ((Nat.choose m (k + 1) : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) =
        ((Nat.choose m k : ℕ) : ℝ) * ((m - k : ℕ) : ℝ) := by exact_mod_cast hpas
    have hsub : ((m - k : ℕ) : ℝ) = (m : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.add_sub_cancel]
    push_cast at hpasR ⊢
    rw [hsub] at hpasR
    field_simp [hk1] at hpasR ⊢
    linear_combination (x - 1) * hpasR

private def chiAltTerm (v : ℕ) (x : ℝ) (m l : ℕ) : ℝ :=
  (-1 : ℝ) ^ (l + 1) *
    (((Nat.choose m (l - 1) : ℕ) : ℝ) + (1 - x) * ((Nat.choose m l : ℕ) : ℝ)) *
    x ^ (l * v) * (1 - x) ^ (l - 1)

private lemma chi_eq_sum_chiAltTerm (T v : ℕ) (x : ℝ) :
    chi T v x = ∑ l ∈ Finset.Icc 1 ((T + 1) / (v + 1)), chiAltTerm v x (T - l * v) l := by
  rw [chi_def]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [Finset.mem_Icc] at hl
  have hfac := choose_factor_eq hl.1 hl.2 x
  dsimp only [chiAltTerm]
  calc
    (-1 : ℝ) ^ (l + 1) * (x + ((T - l * v + 1 : ℕ) : ℝ) / l * (1 - x)) *
        ((Nat.choose (T - l * v) (l - 1) : ℕ) : ℝ) * x ^ (l * v) * (1 - x) ^ (l - 1)
      = (-1 : ℝ) ^ (l + 1) *
          ((x + ((T - l * v + 1 : ℕ) : ℝ) / l * (1 - x)) *
            ((Nat.choose (T - l * v) (l - 1) : ℕ) : ℝ)) *
          x ^ (l * v) * (1 - x) ^ (l - 1) := by ring
    _ = _ := by rw [hfac]

private lemma chi_eq_sum_Icc_of_ge {T v : ℕ} (hTv : v ≤ T) (x : ℝ) :
    chi T v x = ∑ l ∈ Finset.Icc 1 (T + 1), chiAltTerm v x (T - l * v) l := by
  rw [chi_eq_sum_chiAltTerm]
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right ?_) fun l hl hnot ↦ ?_
  · exact Nat.div_le_self (T + 1) (v + 1)
  · rw [Finset.mem_Icc] at hl hnot
    push Not at hnot
    have hlgt : (T + 1) / (v + 1) < l := hnot hl.1
    have hl2 : 2 ≤ l := by
      by_contra hlt2
      have hleq1 : l = 1 := by omega
      subst hleq1
      have : 1 ≤ (T + 1) / (v + 1) := (Nat.le_div_iff_mul_le (Nat.succ_pos v)).mpr (by omega)
      omega
    have hmul : T + 1 < l * (v + 1) := (Nat.div_lt_iff_lt_mul (Nat.succ_pos v)).mp hlgt
    have hlt_sub : T - l * v < l - 1 := by
      have : T + 1 < l * v + l := by linarith
      omega
    have hc1 : Nat.choose (T - l * v) (l - 1) = 0 := Nat.choose_eq_zero_of_lt hlt_sub
    have hc2 : Nat.choose (T - l * v) l = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [chiAltTerm, hc1, hc2]

/-- **Pascal recurrence for `chi`.** For `1 ≤ v` and `T ≥ v + 1`, the run-length probability
satisfies `χ_T(x) = χ_{T-1}(x) + x^v (1 - x) (1 - χ_{T-v-1}(x))`. -/
theorem chi_rec {T v : ℕ} (hv : 1 ≤ v) (hTv : v + 1 ≤ T) (x : ℝ) :
    chi T v x = chi (T - 1) v x + x ^ v * (1 - x) * (1 - chi (T - v - 1) v x) := by
  have hT_ge : v ≤ T := by omega
  have hTm1_ge : v ≤ T - 1 := by omega
  have hTm1_sum :
      chi (T - 1) v x = ∑ l ∈ Finset.Icc 1 (T + 1), chiAltTerm v x (T - 1 - l * v) l := by
    rw [chi_eq_sum_Icc_of_ge hTm1_ge]
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) fun l hl hnot ↦ ?_
    rw [Finset.mem_Icc] at hl hnot
    push Not at hnot
    have hl_eq : l = T + 1 := by omega
    subst hl_eq
    have hlv : (T + 1) * v ≥ T + 1 := Nat.le_mul_of_pos_right _ (by omega)
    have hsub0 : T - 1 - (T + 1) * v = 0 := by omega
    have hposT : 0 < T := by omega
    simp [chiAltTerm, hsub0, Nat.choose_eq_zero_of_lt hposT]
  rw [chi_eq_sum_Icc_of_ge hT_ge, hTm1_sum]
  have hsplit : Finset.Icc 1 (T + 1) = insert 1 (Finset.Icc 2 (T + 1)) := by
    ext l
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have h1_not : (1 : ℕ) ∉ Finset.Icc 2 (T + 1) := by simp
  rw [hsplit, Finset.sum_insert h1_not, Finset.sum_insert h1_not]
  have hl1 : chiAltTerm v x (T - 1 * v) 1 - chiAltTerm v x (T - 1 - 1 * v) 1 =
      x ^ v * (1 - x) := by
    have hsub1 : T - v = (T - 1 - v) + 1 := by omega
    simp only [chiAltTerm, one_mul, Nat.sub_self, pow_zero, mul_one,
      Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one]
    rw [hsub1, Nat.cast_add, Nat.cast_one]
    ring
  have hdiv_eq : (T - v - 1 + 1) / (v + 1) = (T + 1) / (v + 1) - 1 := by
    have h1 : T - v - 1 + 1 = T - v := by omega
    rw [h1]
    have h2 : T + 1 = (T - v) + 1 * (v + 1) := by omega
    rw [h2, Nat.add_mul_div_right _ _ (Nat.succ_pos v), Nat.add_sub_cancel]
  have htail :
      (∑ l ∈ Finset.Icc 2 (T + 1),
        (chiAltTerm v x (T - l * v) l - chiAltTerm v x (T - 1 - l * v) l)) =
      - (x ^ v * (1 - x) * chi (T - v - 1) v x) := by
    rw [chi_eq_sum_chiAltTerm, hdiv_eq]
    have hsub_sum :
        (∑ l ∈ Finset.Icc 2 (T + 1),
          (chiAltTerm v x (T - l * v) l - chiAltTerm v x (T - 1 - l * v) l)) =
        ∑ l ∈ Finset.Icc 2 ((T + 1) / (v + 1)),
          (chiAltTerm v x (T - l * v) l - chiAltTerm v x (T - 1 - l * v) l) := by
      symm
      refine Finset.sum_subset (Finset.Icc_subset_Icc_right ?_) fun l hl hnot ↦ ?_
      · exact Nat.div_le_self (T + 1) (v + 1)
      · rw [Finset.mem_Icc] at hl hnot
        push Not at hnot
        have hlgt : (T + 1) / (v + 1) < l := hnot hl.1
        have hmul : T + 1 < l * (v + 1) := (Nat.div_lt_iff_lt_mul (Nat.succ_pos v)).mp hlgt
        have hlt1 : T - l * v < l - 1 := by
          have : T + 1 < l * v + l := by linarith
          omega
        have hlt2 : T - 1 - l * v < l - 1 := by omega
        simp [chiAltTerm, Nat.choose_eq_zero_of_lt hlt1,
          Nat.choose_eq_zero_of_lt (by omega : T - l * v < l),
          Nat.choose_eq_zero_of_lt hlt2,
          Nat.choose_eq_zero_of_lt (by omega : T - 1 - l * v < l)]
    rw [hsub_sum]
    have hreidx :
        (∑ k ∈ Finset.Icc 1 ((T + 1) / (v + 1) - 1), chiAltTerm v x (T - v - 1 - k * v) k) =
        ∑ l ∈ Finset.Icc 2 ((T + 1) / (v + 1)),
          chiAltTerm v x (T - v - 1 - (l - 1) * v) (l - 1) := by
      refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_Icc] at hk ⊢
        omega
      · intro k₁ _ k₂ _ h
        omega
      · intro l hl
        rw [Finset.mem_Icc] at hl
        exact ⟨l - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k _
        simp
    rw [hreidx, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [Finset.mem_Icc] at hl
    have hmul : l * (v + 1) ≤ T + 1 := (Nat.le_div_iff_mul_le (Nat.succ_pos v)).mp hl.2
    have hlv : l * v + 1 ≤ T := by
      have : l * v + l ≤ T + 1 := by linarith
      omega
    obtain ⟨k, rfl⟩ : ∃ k, l = k + 2 := ⟨l - 2, by omega⟩
    have hm_eq : T - (k + 2) * v = (T - 1 - (k + 2) * v) + 1 := by omega
    have hm_prev : T - 1 - (k + 2) * v = T - v - 1 - (k + 1) * v := by
      have : (k + 2) * v = (k + 1) * v + v := by ring
      omega
    have hexp_v : (k + 2) * v = v + (k + 1) * v := by ring
    have hk21 : k + 2 - 1 = k + 1 := rfl
    have hk11 : k + 1 - 1 = k := rfl
    dsimp only [chiAltTerm]
    rw [hk21, hk11, hm_eq, Nat.choose_succ_succ, Nat.choose_succ_succ, ← hm_prev]
    simp only [Nat.cast_add, hexp_v, pow_add, pow_succ]
    ring
  have hsum_split :
      (∑ l ∈ Finset.Icc 2 (T + 1), chiAltTerm v x (T - l * v) l) =
        (∑ l ∈ Finset.Icc 2 (T + 1), chiAltTerm v x (T - 1 - l * v) l) +
          ∑ l ∈ Finset.Icc 2 (T + 1),
            (chiAltTerm v x (T - l * v) l - chiAltTerm v x (T - 1 - l * v) l) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  calc
    chiAltTerm v x (T - 1 * v) 1 + ∑ l ∈ Finset.Icc 2 (T + 1), chiAltTerm v x (T - l * v) l
      = chiAltTerm v x (T - 1 - 1 * v) 1 +
          ∑ l ∈ Finset.Icc 2 (T + 1), chiAltTerm v x (T - 1 - l * v) l +
          ((chiAltTerm v x (T - 1 * v) 1 - chiAltTerm v x (T - 1 - 1 * v) 1) +
            ∑ l ∈ Finset.Icc 2 (T + 1),
              (chiAltTerm v x (T - l * v) l - chiAltTerm v x (T - 1 - l * v) l)) := by
        rw [hsum_split]
        ring
    _ = chiAltTerm v x (T - 1 - 1 * v) 1 +
          ∑ l ∈ Finset.Icc 2 (T + 1), chiAltTerm v x (T - 1 - l * v) l +
          x ^ v * (1 - x) * (1 - chi (T - v - 1) v x) := by
        rw [hl1, htail]
        ring

end ChiDefinitionAndAlgebra

/-! ### Probabilistic proof of Lemma 2 on i.i.d. Bernoulli blocks -/

section ChiProbability

/-- Single-slot Bernoulli(`x`) probability measure on `Bool` for `x ∈ [0, 1]`. -/
def bernoulliBoolMeasure (x : ℝ) : Measure Bool :=
  ENNReal.ofReal x • Measure.dirac true + ENNReal.ofReal (1 - x) • Measure.dirac false

/-- Defining equation for `bernoulliBoolMeasure`. -/
theorem bernoulliBoolMeasure_def (x : ℝ) :
    bernoulliBoolMeasure x =
      ENNReal.ofReal x • Measure.dirac true + ENNReal.ofReal (1 - x) • Measure.dirac false := rfl

@[simp]
theorem bernoulliBoolMeasure_singleton_true (x : ℝ) :
    bernoulliBoolMeasure x {true} = ENNReal.ofReal x := by
  simp [bernoulliBoolMeasure_def]

@[simp]
theorem bernoulliBoolMeasure_singleton_false (x : ℝ) :
    bernoulliBoolMeasure x {false} = ENNReal.ofReal (1 - x) := by
  simp [bernoulliBoolMeasure_def]

theorem isProbabilityMeasure_bernoulliBoolMeasure {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    IsProbabilityMeasure (bernoulliBoolMeasure x) where
  measure_univ := by
    have huniv : (Set.univ : Set Bool) = ({true} : Set Bool) ∪ {false} := by
      ext b; cases b <;> simp
    rw [huniv, measure_union (by simp) (measurableSet_singleton false),
      bernoulliBoolMeasure_singleton_true, bernoulliBoolMeasure_singleton_false,
      ← ENNReal.ofReal_add hx0 (sub_nonneg.mpr hx1)]
    simp

/-- Product Bernoulli(`x`) measure on `T`-slot binary blocks `Fin T → Bool`. -/
def bernoulliBlockMeasure (T : ℕ) (x : ℝ) : Measure (Fin T → Bool) :=
  Measure.pi fun _ : Fin T ↦ bernoulliBoolMeasure x

/-- Defining equation for `bernoulliBlockMeasure`. -/
theorem bernoulliBlockMeasure_def (T : ℕ) (x : ℝ) :
    bernoulliBlockMeasure T x = Measure.pi fun _ : Fin T ↦ bernoulliBoolMeasure x := rfl

theorem isProbabilityMeasure_bernoulliBlockMeasure {T : ℕ} {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    IsProbabilityMeasure (bernoulliBlockMeasure T x) := by
  have := isProbabilityMeasure_bernoulliBoolMeasure hx0 hx1
  rw [bernoulliBlockMeasure_def]
  infer_instance

/-- Event in `Fin T → Bool` that the block contains a contiguous run of at least `v` `true`s. -/
def hasRunEvent (T v : ℕ) : Set (Fin T → Bool) :=
  {w | v ≤ (List.ofFn w).longestRun true}

/-- Defining equation for `hasRunEvent`. -/
theorem hasRunEvent_def (T v : ℕ) :
    hasRunEvent T v = {w | v ≤ (List.ofFn w).longestRun true} := rfl

private lemma le_leadingRun_iff_prefix {α : Type*} [DecidableEq α] (a : α) (v : ℕ)
    (w : List α) :
    v ≤ w.leadingRun a ↔ ∃ (hv : v ≤ w.length), ∀ j (hj : j < v), w[j]'(by omega) = a := by
  induction w generalizing v with
  | nil =>
    cases v with
    | zero => exact ⟨fun _ ↦ ⟨le_rfl, fun _ hj ↦ by omega⟩, fun _ ↦ le_rfl⟩
    | succ v =>
      exact ⟨fun h ↦ by simp at h, fun ⟨hv, _⟩ ↦ by simp at hv⟩
  | cons b w ih =>
    cases v with
    | zero => exact ⟨fun _ ↦ ⟨Nat.zero_le _, fun _ hj ↦ by omega⟩, fun _ ↦ Nat.zero_le _⟩
    | succ v =>
      by_cases hba : b = a
      · subst hba
        rw [List.leadingRun_cons_self, Nat.succ_le_succ_iff, ih]
        constructor
        · rintro ⟨hv, hpref⟩
          refine ⟨Nat.succ_le_succ hv, fun j hj ↦ ?_⟩
          cases j with
          | zero => rfl
          | succ j => exact hpref j (Nat.lt_of_succ_lt_succ hj)
        · rintro ⟨hv, hpref⟩
          exact ⟨Nat.le_of_succ_le_succ hv, fun j hj ↦ hpref (j + 1) (Nat.succ_lt_succ hj)⟩
      · rw [List.leadingRun_cons_of_ne hba]
        exact ⟨fun h ↦ by omega, fun ⟨_, hpref⟩ ↦ False.elim (hba (hpref 0 (Nat.zero_lt_succ v)))⟩

private lemma longestRun_replicate_true_append_cons_false (k : ℕ) (r : List Bool) :
    (List.replicate k true ++ (false :: r)).longestRun true = max k (r.longestRun true) := by
  induction k with
  | zero =>
    simp [List.longestRun_cons_of_ne Bool.false_ne_true]
  | succ k ih =>
    have hlead :
        (true :: (List.replicate k true ++ (false :: r))).leadingRun true = k + 1 := by
      clear ih
      induction k with
      | zero => simp [List.leadingRun_cons]
      | succ k ihk =>
        simpa [List.replicate_succ, List.leadingRun_cons_self] using ihk
    rw [List.replicate_succ, List.cons_append, List.longestRun_cons, hlead, ih]
    omega

private lemma ofFn_tail_eq_replicate_append {m v : ℕ} (hv : 1 ≤ v) (hvm : v ≤ m)
    (w : Fin (m + 1) → Bool)
    (hpref : ∀ i : Fin v, w (Fin.castLE (by omega) i) = true)
    (hfalse : w ⟨v, by omega⟩ = false) :
    List.ofFn (Fin.tail w) =
      List.replicate (v - 1) true ++
        (false :: List.ofFn fun j : Fin (m - v) ↦ w ⟨v + 1 + j.1, by omega⟩) := by
  apply List.ext_getElem
  · simp; omega
  · intro idx h1 h2
    simp only [List.length_ofFn] at h1
    simp only [List.getElem_ofFn, Fin.tail]
    by_cases hlt : idx < v - 1
    · rw [List.getElem_append_left (by simp [hlt]), List.getElem_replicate]
      have hidx1 : idx + 1 < v := by omega
      simpa using hpref ⟨idx + 1, hidx1⟩
    · rw [List.getElem_append_right (by simp; omega)]
      by_cases heq : idx = v - 1
      · have hzero : idx - (List.replicate (v - 1) true).length = 0 := by
          simp only [List.length_replicate]; omega
        simp only [hzero, List.getElem_cons_zero]
        have hsucc : (⟨idx, h1⟩ : Fin m).succ = ⟨v, by omega⟩ := by
          ext; simp [heq]; omega
        rw [hsucc, hfalse]
      · have hsucc_idx : idx - (List.replicate (v - 1) true).length = (idx - v) + 1 := by
          simp only [List.length_replicate]; omega
        simp only [hsucc_idx, List.getElem_cons_succ, List.getElem_ofFn]
        congr 1
        ext
        simp only [Fin.val_succ]
        omega

private lemma mem_hasRunEvent_succ_iff {m v : ℕ} (hv : 1 ≤ v) (hvm : v ≤ m)
    (w : Fin (m + 1) → Bool) :
    w ∈ hasRunEvent (m + 1) v ↔
      (fun i : Fin m ↦ w i.succ) ∈ hasRunEvent m v ∨
        ((∀ i : Fin v, w (Fin.castLE (by omega) i) = true) ∧
          w ⟨v, by omega⟩ = false ∧
          (fun j : Fin (m - v) ↦ w ⟨v + 1 + j.1, by omega⟩) ∉ hasRunEvent (m - v) v) := by
  simp only [hasRunEvent_def, mem_ofPred_eq, List.ofFn_succ, List.longestRun_cons, le_max_iff]
  constructor
  · rintro (hlead | htail)
    · by_cases htail' : v ≤ (List.ofFn fun i : Fin m ↦ w i.succ).longestRun true
      · exact Or.inl htail'
      · right
        obtain ⟨_, hget⟩ :=
          (le_leadingRun_iff_prefix true v (w 0 :: List.ofFn fun i ↦ w i.succ)).mp hlead
        have hpref : ∀ i : Fin v, w (Fin.castLE (by omega) i) = true := by
          rintro ⟨_ | k, hik⟩
          · simpa using hget 0 hik
          · simpa using hget (k + 1) hik
        have hfalse : w ⟨v, by omega⟩ = false := by
          by_contra hnot
          have htrue : w ⟨v, by omega⟩ = true := by
            cases hval : w ⟨v, by omega⟩ <;> simp_all
          have hlead_tail : v ≤ (List.ofFn fun i : Fin m ↦ w i.succ).leadingRun true := by
            rw [le_leadingRun_iff_prefix]
            refine ⟨by simp [hvm], fun j hj ↦ ?_⟩
            simp only [List.getElem_ofFn]
            by_cases hjv : j + 1 < v
            · simpa using hpref ⟨j + 1, hjv⟩
            · have hjeq : (⟨j, by omega⟩ : Fin m).succ = ⟨v, by omega⟩ := by
                ext; simp; omega
              rw [hjeq, htrue]
          exact htail' (hlead_tail.trans (List.leadingRun_le_longestRun true _))
        refine ⟨hpref, hfalse, fun hq ↦ htail' ?_⟩
        change v ≤ (List.ofFn (Fin.tail w)).longestRun true
        rw [ofFn_tail_eq_replicate_append hv hvm w hpref hfalse,
          longestRun_replicate_true_append_cons_false]
        exact le_max_of_le_right hq
    · exact Or.inl htail
  · rintro (htail | ⟨hpref, _, _⟩)
    · exact Or.inr htail
    · left
      rw [le_leadingRun_iff_prefix]
      refine ⟨by simp; omega, fun j hj ↦ ?_⟩
      cases j with
      | zero => simpa using hpref ⟨0, hv⟩
      | succ j => simpa using hpref ⟨j + 1, hj⟩

private lemma bernoulliBlockMeasure_tail {m v : ℕ} {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    bernoulliBlockMeasure (m + 1) x {w | (fun i : Fin m ↦ w i.succ) ∈ hasRunEvent m v} =
      bernoulliBlockMeasure m x (hasRunEvent m v) := by
  have := isProbabilityMeasure_bernoulliBoolMeasure hx0 hx1
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ bernoulliBoolMeasure x) 0
  let S : Set (Bool × (∀ i : Fin m, (fun _ : Fin (m + 1) ↦ Bool) i.succ)) :=
    Set.univ ×ˢ {g | (fun i : Fin m ↦ g i) ∈ hasRunEvent m v}
  have hpre :
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ Bool) 0) ⁻¹' S =
        {w | (fun i : Fin m ↦ w i.succ) ∈ hasRunEvent m v} := by
    ext w
    simp only [mem_preimage, S, mem_prod, mem_univ, true_and, mem_ofPred_eq,
      MeasurableEquiv.piFinSuccAbove_apply]
    rfl
  dsimp only [bernoulliBlockMeasure]
  rw [← hpre, hmp.measure_preimage (MeasurableSet.univ.prod .of_discrete).nullMeasurableSet]
  dsimp only [S]
  rw [Measure.prod_prod, measure_univ, one_mul]
  rfl

private lemma bernoulliBlockMeasure_boundary_event {m v : ℕ} {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hvm : v ≤ m) :
    bernoulliBlockMeasure (m + 1) x
      {w | (∀ i : Fin v, w (Fin.castLE (by omega) i) = true) ∧
        w ⟨v, by omega⟩ = false ∧
        (fun j : Fin (m - v) ↦ w ⟨v + 1 + j.1, by omega⟩) ∉ hasRunEvent (m - v) v} =
      ENNReal.ofReal (x ^ v * (1 - x)) *
        (1 - bernoulliBlockMeasure (m - v) x (hasRunEvent (m - v) v)) := by
  have := isProbabilityMeasure_bernoulliBoolMeasure hx0 hx1
  let eSum : Fin (v + 1) ⊕ Fin (m - v) ≃ Fin (m + 1) :=
    finSumFinEquiv.trans (finCongr (by omega))
  have hmp1 := measurePreserving_piCongrLeft (fun _ : Fin (m + 1) ↦ bernoulliBoolMeasure x) eSum
  have hmp2 := measurePreserving_sumPiEquivProdPi
    (fun _ : Fin (v + 1) ⊕ Fin (m - v) ↦ bernoulliBoolMeasure x)
  have hmp := hmp2.comp hmp1.symm
  let p₀ : Fin (v + 1) → Bool := fun i ↦ if i.1 < v then true else false
  let B : Set ((Fin (v + 1) → Bool) × (Fin (m - v) → Bool)) :=
    {p₀} ×ˢ (hasRunEvent (m - v) v)ᶜ
  have he1 (i : Fin v) : eSum (Sum.inl i.castSucc) = Fin.castLE (by omega) i := by
    ext; simp [eSum]
  have he2 : eSum (Sum.inl (Fin.last v)) = ⟨v, by omega⟩ := by
    ext; simp [eSum]
  have he3 (j : Fin (m - v)) : eSum (Sum.inr j) = ⟨v + 1 + j.1, by omega⟩ := by
    ext; simp [eSum]
  have hpre :
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin (v + 1) ⊕ Fin (m - v) ↦ Bool)) ∘
        (MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 1) ↦ Bool) eSum).symm) ⁻¹' B =
      {w | (∀ i : Fin v, w (Fin.castLE (by omega) i) = true) ∧
        w ⟨v, by omega⟩ = false ∧
        (fun j : Fin (m - v) ↦ w ⟨v + 1 + j.1, by omega⟩) ∉ hasRunEvent (m - v) v} := by
    ext w
    simp only [mem_preimage, Function.comp_apply, B, mem_prod, mem_singleton_iff,
      mem_compl_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨hp, hq⟩
      refine ⟨fun i ↦ ?_, ?_, ?_⟩
      · have hpi := congrFun hp (Fin.castSucc i)
        simpa [MeasurableEquiv.sumPiEquivProdPi, MeasurableEquiv.piCongrLeft,
          Equiv.piCongrLeft_symm_apply, he1, p₀, i.2] using hpi
      · have hpv := congrFun hp (Fin.last v)
        simpa [MeasurableEquiv.sumPiEquivProdPi, MeasurableEquiv.piCongrLeft,
          Equiv.piCongrLeft_symm_apply, he2, p₀] using hpv
      · convert hq using 2
        ext j
        simp [MeasurableEquiv.sumPiEquivProdPi, MeasurableEquiv.piCongrLeft,
          Equiv.piCongrLeft_symm_apply, he3]
    · rintro ⟨hpref, hfalse, hq⟩
      refine ⟨?_, ?_⟩
      · ext i
        by_cases hiv : i.1 < v
        · have hidx : eSum (Sum.inl i) = Fin.castLE (by omega) ⟨i.1, hiv⟩ := by
            ext; simp [eSum]
          simpa [MeasurableEquiv.sumPiEquivProdPi, MeasurableEquiv.piCongrLeft,
            Equiv.piCongrLeft_symm_apply, hidx, p₀, hiv] using hpref ⟨i.1, hiv⟩
        · have hiveq : i = Fin.last v := by ext; simp; omega
          subst hiveq
          simpa [MeasurableEquiv.sumPiEquivProdPi, MeasurableEquiv.piCongrLeft,
            Equiv.piCongrLeft_symm_apply, he2, p₀] using hfalse
      · convert hq using 2
        ext j
        simp [MeasurableEquiv.sumPiEquivProdPi, MeasurableEquiv.piCongrLeft,
          Equiv.piCongrLeft_symm_apply, he3]
  dsimp only [bernoulliBlockMeasure]
  rw [← hpre,
    hmp.measure_preimage ((measurableSet_singleton p₀).prod .of_discrete).nullMeasurableSet,
    Measure.prod_prod]
  have hp₀_set : ({p₀} : Set (Fin (v + 1) → Bool)) = Set.univ.pi fun i ↦ {p₀ i} := by
    ext f; simp [funext_iff]
  have hp₀_meas :
      (Measure.pi fun _ : Fin (v + 1) ↦ bernoulliBoolMeasure x) {p₀} =
        ENNReal.ofReal (x ^ v * (1 - x)) := by
    rw [hp₀_set, Measure.pi_pi, Fin.prod_univ_castSucc]
    have hprod_true :
        (∏ i : Fin v, bernoulliBoolMeasure x {p₀ (Fin.castSucc i)}) = ENNReal.ofReal (x ^ v) := by
      have hterm (i : Fin v) : bernoulliBoolMeasure x {p₀ (Fin.castSucc i)} = ENNReal.ofReal x := by
        simp [p₀, i.2]
      simp_rw [hterm, Finset.prod_const, Finset.card_fin]
      rw [ENNReal.ofReal_pow hx0]
    have hlast : bernoulliBoolMeasure x {p₀ (Fin.last v)} = ENNReal.ofReal (1 - x) := by
      simp [p₀]
    rw [hprod_true, hlast, ← ENNReal.ofReal_mul (pow_nonneg hx0 v)]
  have : IsProbabilityMeasure (bernoulliBlockMeasure (m - v) x) := by
    dsimp only [bernoulliBlockMeasure]; infer_instance
  rw [hp₀_meas, prob_compl_eq_one_sub .of_discrete]

/-- **Lemma 2.** On `Fin T → Bool` under the i.i.d. Bernoulli(`x`) product
measure, the probability of achieving at least `v` consecutive successes equals `χ_T(x)`. -/
theorem prob_hasRunEvent_eq_chi {T v : ℕ} (hv : 1 ≤ v) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (bernoulliBlockMeasure T x).real (hasRunEvent T v) = chi T v x := by
  have := isProbabilityMeasure_bernoulliBoolMeasure hx0 hx1
  have : IsProbabilityMeasure (bernoulliBlockMeasure T x) := by
    dsimp only [bernoulliBlockMeasure]; infer_instance
  induction T using Nat.strong_induction_on with
  | ind T ih =>
    rcases lt_trichotomy T v with hlt | htv | hgt
    · have hemp : hasRunEvent T v = ∅ := by
        ext w
        simp only [hasRunEvent_def, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
        exact (List.longestRun_le_length true (List.ofFn w)).trans_lt
          (by simpa [List.length_ofFn] using hlt)
      rw [hemp, measureReal_empty, chi_of_lt hlt]
    · subst htv
      have hall : hasRunEvent T T = {fun _ ↦ true} := by
        ext w
        simp only [hasRunEvent_def, mem_ofPred_eq, mem_singleton_iff]
        constructor
        · intro hrun
          obtain ⟨s, hs, hslice⟩ := (le_longestRun_iff_exists_run true T (List.ofFn w)).mp hrun
          rw [List.length_ofFn] at hs
          have hs0 : s = 0 := by omega
          subst hs0
          ext i
          have hget := hslice i.1 i.2
          simpa using hget
        · rintro rfl
          have hrep : List.ofFn (fun _ : Fin T ↦ true) = List.replicate T true := by
            apply List.ext_getElem <;> simp
          rw [hrep, List.longestRun_replicate]
      have hset : ({fun _ : Fin T ↦ true} : Set (Fin T → Bool)) = Set.univ.pi fun _ ↦ {true} := by
        ext w; simp [funext_iff]
      rw [hall, chi_self hv, measureReal_def, hset]
      change ((Measure.pi fun _ : Fin T ↦ bernoulliBoolMeasure x)
        (Set.univ.pi fun _ ↦ {true})).toReal = _
      rw [Measure.pi_pi]
      simp_rw [bernoulliBoolMeasure_singleton_true, Finset.prod_const, Finset.card_fin,
        ← ENNReal.ofReal_pow hx0, ENNReal.toReal_ofReal (pow_nonneg hx0 T)]
    · obtain ⟨m, rfl⟩ : ∃ m, T = m + 1 := ⟨T - 1, by omega⟩
      have hvm : v ≤ m := by omega
      have hunion : hasRunEvent (m + 1) v =
          {w | (fun i : Fin m ↦ w i.succ) ∈ hasRunEvent m v} ∪
          {w | (∀ i : Fin v, w (Fin.castLE (by omega) i) = true) ∧
            w ⟨v, by omega⟩ = false ∧
            (fun j : Fin (m - v) ↦ w ⟨v + 1 + j.1, by omega⟩) ∉ hasRunEvent (m - v) v} := by
        ext w
        exact mem_hasRunEvent_succ_iff hv hvm w
      have hdisj : Disjoint
          {w : Fin (m + 1) → Bool | (fun i : Fin m ↦ w i.succ) ∈ hasRunEvent m v}
          {w : Fin (m + 1) → Bool | (∀ i : Fin v, w (Fin.castLE (by omega) i) = true) ∧
            w ⟨v, by omega⟩ = false ∧
            (fun j : Fin (m - v) ↦ w ⟨v + 1 + j.1, by omega⟩) ∉ hasRunEvent (m - v) v} := by
        rw [Set.disjoint_left]
        rintro w htail ⟨hpref, hfalse, hq⟩
        have hrep := ofFn_tail_eq_replicate_append hv hvm w hpref hfalse
        have hlt_run : (List.ofFn (Fin.tail w)).longestRun true < v := by
          rw [hrep, longestRun_replicate_true_append_cons_false]
          exact max_lt (by omega) (not_le.mp hq)
        exact not_le_of_gt hlt_run htail
      have hprob_m : IsProbabilityMeasure (bernoulliBlockMeasure m x) := by
        dsimp only [bernoulliBlockMeasure]; infer_instance
      have : IsProbabilityMeasure (bernoulliBlockMeasure (m + 1) x) := by
        dsimp only [bernoulliBlockMeasure]; infer_instance
      have : IsProbabilityMeasure (bernoulliBlockMeasure (m - v) x) := by
        dsimp only [bernoulliBlockMeasure]; infer_instance
      rw [hunion,
        measureReal_union (μ := bernoulliBlockMeasure (m + 1) x) hdisj .of_discrete
          (measure_ne_top _ _) (measure_ne_top _ _),
        measureReal_def, measureReal_def,
        bernoulliBlockMeasure_tail hx0 hx1,
        bernoulliBlockMeasure_boundary_event hx0 hx1 hvm,
        ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hx0 v) (sub_nonneg.mpr hx1)),
        ENNReal.toReal_sub_of_le (prob_le_one (μ := bernoulliBlockMeasure (m - v) x))
          ENNReal.one_ne_top]
      simp only [ENNReal.toReal_one]
      change (bernoulliBlockMeasure m x).real (hasRunEvent m v) +
        x ^ v * (1 - x) * (1 - (bernoulliBlockMeasure (m - v) x).real (hasRunEvent (m - v) v)) = _
      have hm1 : m + 1 - 1 = m := by omega
      have hmv1 : m + 1 - v - 1 = m - v := by omega
      rw [ih m (by omega) hprob_m, ih (m - v) (by omega) inferInstance,
        chi_rec (T := m + 1) hv (by omega) x, hm1, hmv1]

/-- **Lemma 2 (General i.i.d. Bernoulli Process Form).** For any family `Y : Fin T → Ω → Bool`
of mutually independent Bernoulli(`x`) random variables on a probability space `(Ω, P)`, the
probability of a contiguous run of at least `v` successes equals `χ_T(x)`. -/
theorem prob_iIndepFun_longestRun_eq_chi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T v : ℕ} (hv : 1 ≤ v) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    {Y : Fin T → Ω → Bool} (hind : iIndepFun Y P)
    (hY_meas : ∀ i, Measurable (Y i))
    (hY_prob : ∀ i, P {ω | Y i ω = true} = ENNReal.ofReal x) :
    P.real {ω | v ≤ (List.ofFn fun i ↦ Y i ω).longestRun true} = chi T v x := by
  have := isProbabilityMeasure_bernoulliBoolMeasure hx0 hx1
  have hlaw : ∀ i : Fin T, HasLaw (Y i) (bernoulliBoolMeasure x) P := by
    intro i
    refine ⟨(hY_meas i).aemeasurable, ?_⟩
    ext s _
    rw [Measure.map_apply (hY_meas i) .of_discrete]
    by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
    · have hs : s = Set.univ := by ext b; cases b <;> simp [ht, hf]
      subst hs
      rw [Set.preimage_univ, measure_univ, measure_univ]
    · have hs : s = {true} := by ext b; cases b <;> simp [ht, hf]
      subst hs
      rw [bernoulliBoolMeasure_singleton_true]
      exact hY_prob i
    · have hs : s = {false} := by ext b; cases b <;> simp [ht, hf]
      subst hs
      rw [bernoulliBoolMeasure_singleton_false]
      have hpre : Y i ⁻¹' {false} = ({ω | Y i ω = true})ᶜ := by ext ω; cases Y i ω <;> simp
      have hmeas_true : MeasurableSet {ω | Y i ω = true} := hY_meas i (measurableSet_singleton true)
      rw [hpre, prob_compl_eq_one_sub hmeas_true, hY_prob i,
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hx0]
    · have hs : s = ∅ := by ext b; cases b <;> simp [ht, hf]
      subst hs
      rw [Set.preimage_empty, measure_empty, measure_empty]
  have hpi : HasLaw (fun ω (i : Fin T) ↦ Y i ω) (bernoulliBlockMeasure T x) P :=
    hind.hasLaw_pi hlaw
  have hY_pi_meas : Measurable (fun ω (i : Fin T) ↦ Y i ω) := measurable_pi_iff.mpr hY_meas
  have hpre : (fun ω (i : Fin T) ↦ Y i ω) ⁻¹' hasRunEvent T v =
      {ω | v ≤ (List.ofFn fun i ↦ Y i ω).longestRun true} := rfl
  rw [← hpre, measureReal_def, ← Measure.map_apply hY_pi_meas .of_discrete, hpi.map_eq,
    ← measureReal_def, prob_hasRunEvent_eq_chi hv hx0 hx1]

/-- For `1 ≤ v` and `x ∈ [0, 1]`, `0 ≤ χ_T(x)`. -/
theorem chi_nonneg {T v : ℕ} (hv : 1 ≤ v) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ chi T v x := by
  rw [← prob_hasRunEvent_eq_chi hv hx0 hx1]
  exact measureReal_nonneg

/-- For `1 ≤ v` and `x ∈ [0, 1]`, `χ_T(x) ≤ 1`. -/
theorem chi_le_one {T v : ℕ} (hv : 1 ≤ v) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    chi T v x ≤ 1 := by
  rw [← prob_hasRunEvent_eq_chi hv hx0 hx1]
  have := isProbabilityMeasure_bernoulliBoolMeasure hx0 hx1
  have : IsProbabilityMeasure (bernoulliBlockMeasure T x) := by
    dsimp only [bernoulliBlockMeasure]; infer_instance
  rw [measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.one_ne_top
    (prob_le_one (μ := bernoulliBlockMeasure T x))).trans_eq ENNReal.toReal_one

/-- For `1 ≤ v ≤ T`, `χ_T(1) = 1`. -/
@[simp]
theorem chi_one {T v : ℕ} (hv : 1 ≤ v) (hTv : v ≤ T) : chi T v 1 = 1 := by
  have := isProbabilityMeasure_bernoulliBoolMeasure zero_le_one le_rfl
  have : IsProbabilityMeasure (bernoulliBlockMeasure T 1) := by
    dsimp only [bernoulliBlockMeasure]; infer_instance
  apply le_antisymm (chi_le_one hv zero_le_one le_rfl)
  rw [← prob_hasRunEvent_eq_chi hv zero_le_one le_rfl]
  have hmem : (fun _ : Fin T ↦ true) ∈ hasRunEvent T v := by
    simp only [hasRunEvent_def, mem_ofPred_eq]
    have hrep : List.ofFn (fun _ : Fin T ↦ true) = List.replicate T true := by
      apply List.ext_getElem <;> simp
    rw [hrep, List.longestRun_replicate]
    exact hTv
  have hpt : (bernoulliBlockMeasure T 1).real {fun _ : Fin T ↦ true} = 1 := by
    have hset : ({fun _ : Fin T ↦ true} : Set (Fin T → Bool)) = Set.univ.pi fun _ ↦ {true} := by
      ext w; simp [funext_iff]
    rw [measureReal_def, hset]
    change ((Measure.pi fun _ : Fin T ↦ bernoulliBoolMeasure 1)
      (Set.univ.pi fun _ ↦ {true})).toReal = 1
    rw [Measure.pi_pi]
    simp
  calc
    (1 : ℝ) = (bernoulliBlockMeasure T 1).real {fun _ : Fin T ↦ true} := hpt.symm
    _ ≤ (bernoulliBlockMeasure T 1).real (hasRunEvent T v) :=
      measureReal_mono (μ := bernoulliBlockMeasure T 1)
        (Set.singleton_subset_iff.mpr hmem) (measure_ne_top _ _)

/-- For `1 ≤ v ≤ T`, `χ_T(x)` is strictly increasing on `[0, 1]`. -/
theorem chi_strictMonoOn {T v : ℕ} (hv : 1 ≤ v) (hTv : v ≤ T) {x y : ℝ}
    (hx0 : 0 ≤ x) (hxy : x < y) (hy1 : y ≤ 1) :
    chi T v x < chi T v y := by
  let uMeas : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc 0 1)
  have huProb : IsProbabilityMeasure uMeas := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]
    simp
  let uSpace : Measure (Fin T → ℝ) := Measure.pi fun _ : Fin T ↦ uMeas
  have huSpaceProb : IsProbabilityMeasure uSpace := by
    dsimp only [uSpace]; infer_instance
  let thresh : ℝ → (Fin T → ℝ) → (Fin T → Bool) := fun z u i ↦ decide (u i ≤ z)
  have hthresh_meas (z : ℝ) : Measurable (thresh z) := by
    refine measurable_pi_iff.mpr fun i s _ ↦ ?_
    by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
    · have hs : s = Set.univ := by ext b; cases b <;> simp [ht, hf]
      rw [hs, Set.preimage_univ]
      exact MeasurableSet.univ
    · have hs : s = {true} := by ext b; cases b <;> simp [ht, hf]
      have hpre : (fun u : Fin T → ℝ ↦ decide (u i ≤ z)) ⁻¹' s = {u | u i ≤ z} := by
        rw [hs]; ext u; simp
      rw [hpre]
      exact measurableSet_le (measurable_pi_apply i) measurable_const
    · have hs : s = {false} := by ext b; cases b <;> simp [ht, hf]
      have hpre : (fun u : Fin T → ℝ ↦ decide (u i ≤ z)) ⁻¹' s = {u | z < u i} := by
        rw [hs]; ext u; simp
      rw [hpre]
      exact measurableSet_lt measurable_const (measurable_pi_apply i)
    · have hs : s = ∅ := by ext b; cases b <;> simp [ht, hf]
      rw [hs, Set.preimage_empty]
      exact MeasurableSet.empty
  have hmap (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
      uSpace.map (thresh z) = bernoulliBlockMeasure T z := by
    have := isProbabilityMeasure_bernoulliBoolMeasure hz0 hz1
    refine (Measure.pi_eq fun s _ ↦ ?_).symm
    rw [Measure.map_apply (hthresh_meas z) (.univ_pi fun _ ↦ .of_discrete)]
    have hpre : thresh z ⁻¹' Set.univ.pi s =
        Set.univ.pi fun i ↦ {t : ℝ | decide (t ≤ z) ∈ s i} := by
      ext u; simp [thresh, Set.mem_pi]
    dsimp only [uSpace]
    rw [hpre, Measure.pi_pi]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    by_cases ht : true ∈ s i <;> by_cases hf : false ∈ s i
    · have hsi : s i = Set.univ := by ext b; cases b <;> simp [ht, hf]
      rw [hsi, measure_univ]
      have hset : {t : ℝ | decide (t ≤ z) ∈ (Set.univ : Set Bool)} = Set.univ := by
        ext t; exact iff_true_intro (mem_univ _)
      rw [hset, measure_univ]
    · have hsi : s i = {true} := by ext b; cases b <;> simp [ht, hf]
      rw [hsi, bernoulliBoolMeasure_singleton_true]
      have hset : {t : ℝ | decide (t ≤ z) ∈ ({true} : Set Bool)} = Set.Iic z := by
        ext t; simp
      have hinter : Set.Iic z ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 z := by
        ext t
        simp only [mem_inter_iff, mem_Iic, mem_Icc]
        exact ⟨fun ⟨htz, ht0, _⟩ ↦ ⟨ht0, htz⟩, fun ⟨ht0, htz⟩ ↦ ⟨htz, ht0, htz.trans hz1⟩⟩
      rw [hset, Measure.restrict_apply measurableSet_Iic, hinter, Real.volume_Icc, sub_zero]
    · have hsi : s i = {false} := by ext b; cases b <;> simp [ht, hf]
      rw [hsi, bernoulliBoolMeasure_singleton_false]
      have hset : {t : ℝ | decide (t ≤ z) ∈ ({false} : Set Bool)} = Set.Ioi z := by
        ext t; simp
      have hinter : Set.Ioi z ∩ Set.Icc (0 : ℝ) 1 = Set.Ioc z 1 := by
        ext t
        simp only [mem_inter_iff, mem_Ioi, mem_Icc, mem_Ioc]
        exact ⟨fun ⟨hzt, _, ht1⟩ ↦ ⟨hzt, ht1⟩, fun ⟨hzt, ht1⟩ ↦ ⟨hzt, hz0.trans hzt.le, ht1⟩⟩
      rw [hset, Measure.restrict_apply measurableSet_Ioi, hinter, Real.volume_Ioc]
    · have hsi : s i = ∅ := by ext b; cases b <;> simp [ht, hf]
      rw [hsi, measure_empty]
      have hset : {t : ℝ | decide (t ≤ z) ∈ (∅ : Set Bool)} = ∅ := by ext; simp
      rw [hset, measure_empty]
  have hy0 : 0 ≤ y := hx0.trans hxy.le
  have hx1 : x ≤ 1 := hxy.le.trans hy1
  have hchi_eq (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
      chi T v z = uSpace.real (thresh z ⁻¹' hasRunEvent T v) := by
    rw [← prob_hasRunEvent_eq_chi hv hz0 hz1, measureReal_def, ← hmap z hz0 hz1,
      Measure.map_apply (hthresh_meas z) .of_discrete, measureReal_def]
  rw [hchi_eq x hx0 hx1, hchi_eq y hy0 hy1]
  have hsub : thresh x ⁻¹' hasRunEvent T v ⊆ thresh y ⁻¹' hasRunEvent T v := by
    intro u hu
    rw [mem_preimage, hasRunEvent_def, mem_ofPred_eq, le_longestRun_iff_exists_run] at hu ⊢
    obtain ⟨s, hs, hrun⟩ := hu
    refine ⟨s, by simpa [List.length_ofFn] using hs, fun j hj ↦ ?_⟩
    have hxj := hrun j hj
    simp only [List.getElem_ofFn, thresh, decide_eq_true_eq] at hxj ⊢
    exact hxj.trans hxy.le
  rcases eq_or_lt_of_le hy1 with rfl | hylt
  · let C : Set (Fin T → ℝ) := Set.univ.pi fun _ ↦ Set.Ioc x 1
    have hC_meas : MeasurableSet C := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
    have hdisj : Disjoint (thresh x ⁻¹' hasRunEvent T v) C := by
      rw [Set.disjoint_left]
      intro u hu huC
      rw [mem_preimage, hasRunEvent_def, mem_ofPred_eq, le_longestRun_iff_exists_run] at hu
      obtain ⟨s, hs, hrun⟩ := hu
      have h0 := hrun 0 hv
      simp only [List.length_ofFn] at hs
      simp only [Nat.add_zero, List.getElem_ofFn, thresh, decide_eq_true_eq] at h0
      have huC0 := Set.mem_univ_pi.mp huC ⟨s, by omega⟩
      exact not_lt_of_ge h0 huC0.1
    have hC_pos : 0 < uSpace.real C := by
      dsimp only [uSpace]
      rw [measureReal_def, Measure.pi_pi]
      have hterm : uMeas (Set.Ioc x 1) = ENNReal.ofReal (1 - x) := by
        have hinter : Set.Ioc x 1 ∩ Set.Icc (0 : ℝ) 1 = Set.Ioc x 1 := by
          ext t
          simp only [mem_inter_iff, mem_Ioc, mem_Icc]
          exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, hx0.trans h.1.le, h.2⟩⟩
        rw [Measure.restrict_apply measurableSet_Ioc, hinter, Real.volume_Ioc]
      simp_rw [hterm, Finset.prod_const, Finset.card_fin,
        ← ENNReal.ofReal_pow (sub_nonneg.mpr hxy.le),
        ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.mpr hxy.le) T)]
      exact pow_pos (sub_pos.mpr hxy) T
    have hAy_one : uSpace.real (thresh 1 ⁻¹' hasRunEvent T v) = 1 := by
      rw [← hchi_eq 1 zero_le_one le_rfl, chi_one hv hTv]
    have hle : uSpace.real (thresh x ⁻¹' hasRunEvent T v) + uSpace.real C ≤ 1 := by
      rw [← measureReal_union hdisj hC_meas, measureReal_def]
      exact (ENNReal.toReal_mono ENNReal.one_ne_top
        (prob_le_one (μ := uSpace))).trans_eq ENNReal.toReal_one
    linarith
  · let C : Set (Fin T → ℝ) := Set.univ.pi fun i ↦ if i.1 < v then Set.Ioc x y else Set.Ioc y 1
    have hC_meas : MeasurableSet C :=
      MeasurableSet.univ_pi fun i ↦ by split_ifs <;> exact measurableSet_Ioc
    have hC_sub_y : C ⊆ thresh y ⁻¹' hasRunEvent T v := by
      intro u hu
      rw [mem_preimage, hasRunEvent_def, mem_ofPred_eq, le_longestRun_iff_exists_run]
      refine ⟨0, by simp [hTv], fun j hj ↦ ?_⟩
      have huC := Set.mem_univ_pi.mp hu ⟨j, hj.trans_le hTv⟩
      simp only [hj, ↓reduceIte, mem_Ioc] at huC
      simpa [thresh] using huC.2
    have hC_disj_x : Disjoint (thresh x ⁻¹' hasRunEvent T v) C := by
      rw [Set.disjoint_left]
      intro u hu huC
      rw [mem_preimage, hasRunEvent_def, mem_ofPred_eq, le_longestRun_iff_exists_run] at hu
      obtain ⟨s, hs, hrun⟩ := hu
      have h0 := hrun 0 hv
      simp only [List.length_ofFn] at hs
      simp only [Nat.add_zero, List.getElem_ofFn, thresh, decide_eq_true_eq] at h0
      have huC0 := Set.mem_univ_pi.mp huC ⟨s, by omega⟩
      by_cases hsv : s < v
      · simp only [hsv, ↓reduceIte, mem_Ioc] at huC0
        exact not_lt_of_ge h0 huC0.1
      · simp only [hsv, ↓reduceIte, mem_Ioc] at huC0
        exact not_lt_of_ge h0 (hxy.trans huC0.1)
    have hC_pos : 0 < uSpace.real C := by
      dsimp only [uSpace]
      rw [measureReal_def, Measure.pi_pi]
      have hterm (i : Fin T) :
          uMeas (if i.1 < v then Set.Ioc x y else Set.Ioc y 1) =
            ENNReal.ofReal (if i.1 < v then y - x else 1 - y) := by
        split_ifs
        · have hinter : Set.Ioc x y ∩ Set.Icc (0 : ℝ) 1 = Set.Ioc x y := by
            ext t
            simp only [mem_inter_iff, mem_Ioc, mem_Icc]
            exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, hx0.trans h.1.le, h.2.trans hy1⟩⟩
          rw [Measure.restrict_apply measurableSet_Ioc, hinter, Real.volume_Ioc]
        · have hinter : Set.Ioc y 1 ∩ Set.Icc (0 : ℝ) 1 = Set.Ioc y 1 := by
            ext t
            simp only [mem_inter_iff, mem_Icc, mem_Ioc]
            exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, hy0.trans h.1.le, h.2⟩⟩
          rw [Measure.restrict_apply measurableSet_Ioc, hinter, Real.volume_Ioc]
      simp_rw [hterm]
      have hnonneg (i : Fin T) : 0 ≤ (if i.1 < v then y - x else 1 - y) := by
        split_ifs <;> linarith
      rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ hnonneg i),
        ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ ↦ hnonneg i)]
      refine Finset.prod_pos fun i _ ↦ ?_
      split_ifs <;> linarith
    have hunion_sub : thresh x ⁻¹' hasRunEvent T v ∪ C ⊆ thresh y ⁻¹' hasRunEvent T v :=
      Set.union_subset hsub hC_sub_y
    have hle := measureReal_mono (μ := uSpace) hunion_sub
    rw [measureReal_union hC_disj_x hC_meas] at hle
    linarith

end ChiProbability

/-! ### Two-regime block controllability recursion (Theorem 1, `\eqref{eq:state}`) -/

section RegimeControllability

/-- First-time block controllability probability `π_k = ℙ(Õ_k = 1 | O_{k-1} = 0)` in block `k`
(`\eqref{eq:blockprobability}`). -/
def firstTimeControlProb (T v : ℕ) (ϱ δB δS : ℝ) : ℝ :=
  δB * chi T v ϱ + (1 - δB) * chi T v (δS * ϱ)

/-- Defining equation for `firstTimeControlProb`. -/
theorem firstTimeControlProb_def (T v : ℕ) (ϱ δB δS : ℝ) :
    firstTimeControlProb T v ϱ δB δS =
      δB * chi T v ϱ + (1 - δB) * chi T v (δS * ϱ) := rfl

theorem firstTimeControlProb_mem_Icc {T v : ℕ} (hv : 1 ≤ v) {ϱ δB δS : ℝ}
    (hϱ0 : 0 ≤ ϱ) (hϱ1 : ϱ ≤ 1) (hB0 : 0 ≤ δB) (hB1 : δB ≤ 1)
    (hS0 : 0 ≤ δS) (hS1 : δS ≤ 1) :
    0 ≤ firstTimeControlProb T v ϱ δB δS ∧ firstTimeControlProb T v ϱ δB δS ≤ 1 := by
  have hSϱ0 : 0 ≤ δS * ϱ := mul_nonneg hS0 hϱ0
  have hSϱ1 : δS * ϱ ≤ 1 := by nlinarith
  have hc1 := chi_nonneg (T := T) hv hϱ0 hϱ1
  have hc1' := chi_le_one (T := T) hv hϱ0 hϱ1
  have hc2 := chi_nonneg (T := T) hv hSϱ0 hSϱ1
  have hc2' := chi_le_one (T := T) hv hSϱ0 hSϱ1
  rw [firstTimeControlProb_def]
  constructor
  · nlinarith
  · nlinarith

/-- Cumulative block controllability state probability `P_{O_k} = ℙ(O_k = 1)` defined
recursively from the first-time controllability sequence `π : ℕ → ℝ` (`\eqref{eq:state}`), with
initial condition `P_{O_0} = 0` (`P_{O_1} = π_1`). -/
def cumControlProb (π : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => cumControlProb π k + (1 - cumControlProb π k) * π (k + 1)

@[simp, grind =]
theorem cumControlProb_zero (π : ℕ → ℝ) : cumControlProb π 0 = 0 := rfl

@[simp, grind =]
theorem cumControlProb_succ (π : ℕ → ℝ) (k : ℕ) :
    cumControlProb π (k + 1) = cumControlProb π k + (1 - cumControlProb π k) * π (k + 1) := rfl

theorem cumControlProb_one (π : ℕ → ℝ) : cumControlProb π 1 = π 1 := by
  simp [cumControlProb_succ]

/-- Complementary non-controllability probability `1 - P_{O_k} = ∏_{i=1}^k (1 - π_i)`. -/
theorem one_sub_cumControlProb (π : ℕ → ℝ) (k : ℕ) :
    1 - cumControlProb π k = ∏ i ∈ Finset.Icc 1 k, (1 - π i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.prod_insert hnot, ← ih, cumControlProb_succ]
    ring

theorem cumControlProb_mem_Icc {π : ℕ → ℝ} {k : ℕ}
    (hπ : ∀ i ∈ Finset.Icc 1 k, 0 ≤ π i ∧ π i ≤ 1) :
    0 ≤ cumControlProb π k ∧ cumControlProb π k ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk := ih fun i hi ↦ hπ i (Finset.Icc_subset_Icc_right (Nat.le_succ k) hi)
    have hk1 := hπ (k + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos k, le_rfl⟩)
    rw [cumControlProb_succ]
    constructor <;> nlinarith

/-- **Theorem 1.** In a two-mode pre-controllability selection where the
typical controller chooses block access (`modeB = true`) with probability `δB` and slot access
(`modeB = false`) with probability `1 - δB`, and conditional on the mode achieves block
controllability with probabilities `χ_T(ϱ)` and `χ_T(δS ϱ)` respectively, the unconditional
first-time block controllability probability equals `firstTimeControlProb T v ϱ δB δS`. -/
theorem firstTimeControlProb_eq_mixture_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (T v : ℕ) (ϱ δB δS : ℝ)
    (modeB ctrl : Ω → Bool)
    (hB_meas : Measurable modeB) (hctrl_meas : Measurable ctrl)
    (hB_prob : P.real {ω | modeB ω = true} = δB)
    (hctrl_B : P.real ({ω | ctrl ω = true} ∩ {ω | modeB ω = true}) =
      P.real {ω | modeB ω = true} * chi T v ϱ)
    (hctrl_S : P.real ({ω | ctrl ω = true} ∩ {ω | modeB ω = false}) =
      P.real {ω | modeB ω = false} * chi T v (δS * ϱ)) :
    P.real {ω | ctrl ω = true} = firstTimeControlProb T v ϱ δB δS := by
  have hB_set : MeasurableSet {ω | modeB ω = true} := hB_meas (measurableSet_singleton true)
  have hS_set : MeasurableSet {ω | modeB ω = false} := hB_meas (measurableSet_singleton false)
  have hC_set : MeasurableSet {ω | ctrl ω = true} := hctrl_meas (measurableSet_singleton true)
  have hunion : {ω | ctrl ω = true} =
      ({ω | ctrl ω = true} ∩ {ω | modeB ω = true}) ∪
      ({ω | ctrl ω = true} ∩ {ω | modeB ω = false}) := by
    ext ω; rcases h : modeB ω with _ | _ <;> simp [h]
  have hdisj : Disjoint
      ({ω | ctrl ω = true} ∩ {ω | modeB ω = true})
      ({ω | ctrl ω = true} ∩ {ω | modeB ω = false}) := by
    rw [Set.disjoint_left]
    intro ω h1 h2
    simp only [mem_inter_iff, mem_ofPred_eq] at h1 h2
    rw [h1.2] at h2
    cases h2.2
  have hS_prob : P.real {ω | modeB ω = false} = 1 - δB := by
    have hcompl : {ω | modeB ω = false} = ({ω | modeB ω = true})ᶜ := by
      ext ω; simp
    rw [measureReal_def, hcompl, prob_compl_eq_one_sub hB_set,
      ENNReal.toReal_sub_of_le (prob_le_one (μ := P)) ENNReal.one_ne_top,
      ENNReal.toReal_one, ← measureReal_def, hB_prob]
  rw [hunion, measureReal_union hdisj (hC_set.inter hS_set), hctrl_B, hctrl_S, hB_prob, hS_prob,
    firstTimeControlProb_def]

end RegimeControllability

end Papers.arxiv_2605_28399
