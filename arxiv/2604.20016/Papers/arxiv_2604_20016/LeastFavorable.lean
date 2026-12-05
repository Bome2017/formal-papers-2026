module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beibei Li, Wenge Guo, "Weighted Holm
   Procedures: Theory, Properties, and Recommendations", arXiv:2604.20016 (v1),
   https://arxiv.org/abs/2604.20016. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.MultipleTesting.BenjaminiHochberg
public import Papers.arxiv_2604_20016.Defs

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Section 6 (Least Favorable Configuration Distributions)

Formalizes the Least Favorable Configuration (LFC) joint $p$-value constructions used in
Section 6 (`\label{optimality}`) and Sections 10.5–10.7 of Li and Guo, *Weighted Holm
Procedures: Theory, Properties, and Recommendations* (`arXiv:2604.20016v1`):

1. **Clamped interval-swap LFC coupling (`lfcPValue`, `whpLfcPValue`)**:
   - Coupling on `Statistics.uniformUnitIntervalMeasure` with exact $[0, 1]$ range everywhere,
     measurability (`measurable_lfcPValue`), and exact $\mathrm{Unif}(0, 1)$ true-null marginals
     (`lfcPValue_marginal_uniform`, `isSuperUniformIcc_lfcPValue`, `isSuperUniform_lfcPValue`).
   - Disjoint selection windows `lfcWindow` and strict dominance on the selected coordinate
     (`lfcPValue_lt_of_mem_lfcWindow_ne`).
2. **Independent-$U_2^j$ mixture LFC measure (`indepLfcMeasure`)**:
   - Direct Borel probability measure construction on $\mathbb{R}^m$ corresponding to Sections
     10.5 and 10.7 (`unifIccMeasure`, `branchCoordMeasure`, `branchMeasure`, `indepLfcMeasure`),
     where a selected true null $i \in I_0$ has distribution
     $\mathrm{Unif}(0, w_i / W_0)$, all remaining true nulls $j \in I_0 \setminus \{i\}$ have
     independent $\mathrm{Unif}(w_j / W_0, 1)$ marginals, and all false nulls are $\delta_0$.
   - Proof that `indepLfcMeasure` is a probability measure supported on $[0, 1]^m$ with exact
     $\mathrm{Unif}(0, 1)$ true-null marginals (`indepLfcMeasure_real_le`,
     `isSuperUniformIcc_indepLfcMeasure`, `isSuperUniform_indepLfcMeasure`).
3. **Counterexample joint distribution (`remark6_1PValue`)**:
   - Concrete two-hypothesis joint distribution on `Statistics.uniformUnitIntervalMeasure` with
     weights $w = (1, 10)$, level $\alpha = 1/2$, and exact $\mathrm{Unif}(0, 1)$ marginals.

## Main declarations

- `uniformUnitIntervalMeasure_real_Ioc`, `uniformUnitIntervalMeasure_real_Ioc_zero_one`,
  `uniformUnitIntervalMeasure_real_congr_Ioc`, `ae_mem_Ioc_uniformUnitIntervalMeasure`.
- `lfcWindow`, `lfcWindow_subset_Ioc`, `disjoint_lfcWindow`,
  `uniformUnitIntervalMeasure_real_lfcWindow`, `uniformUnitIntervalMeasure_real_biUnion_lfcWindow`.
- `lfcPValue`, `lfcPValue_of_not_mem`, `lfcPValue_of_mem`, `lfcPValue_mem_Icc`,
  `measurable_lfcPValue`, `lfcPValue_marginal_uniform`, `isSuperUniformIcc_lfcPValue`,
  `isSuperUniform_lfcPValue`, `lfcPValue_le_iff_mem_lfcWindow`, `lfcPValue_lt_of_mem_lfcWindow_ne`,
  `mul_tau_lt_lfcPValue_of_mem_lfcWindow_ne`.
- `whpLfcPValue`, `whpLfcPValue_of_not_mem`, `whpLfcPValue_of_mem`, `whpLfcPValue_mem_Icc`,
  `measurable_whpLfcPValue`, `isSuperUniformIcc_whpLfcPValue`, `isSuperUniform_whpLfcPValue`.
- `unifIccMeasure`, `branchCoordMeasure`, `branchMeasure`, `indepLfcMeasure`,
  `isProbabilityMeasure_indepLfcMeasure`, `indepLfcMeasure_real_apply`,
  `ae_mem_Icc_indepLfcMeasure`, `ae_branchMeasure`, `indepLfcMeasure_real_le`,
  `isSuperUniformIcc_indepLfcMeasure`, `isSuperUniform_indepLfcMeasure`.
- `remark6_1Weight`, `remark6_1Weight_pos`, `remark6_1PValue`, `measurable_remark6_1PValue`,
  `remark6_1PValue_mem_Icc`, `isSuperUniformIcc_remark6_1PValue`,
  `isSuperUniform_remark6_1PValue`, and piecewise evaluation lemmas on $(0, 1]$.

## Source correspondence

From `WHP_R1.tex`:
- Section 10.5 (`\label{append}`, lines 962–1008) & Section 10.6 (lines 1048–1061):
  `lfcPValue`, `whpLfcPValue`, `lfcPValue_marginal_uniform`, `indepLfcMeasure`,
  `indepLfcMeasure_real_le`.
- Section 6.2 & Section 10.7 (lines 518–523, 1120–1128, 1142–1146): `indepLfcMeasure`,
  `remark6_1Weight`, `remark6_1PValue`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Finset

namespace Papers.arxiv_2604_20016

variable {m : ℕ}

/-! ### Measure Helpers on `Statistics.uniformUnitIntervalMeasure` -/

/-- For $0 \le a \le b \le 1$, the uniform probability measure on $[0, 1]$ assigns real measure
$b - a$ to the half-open interval $(a, b]$. -/
theorem uniformUnitIntervalMeasure_real_Ioc {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    Statistics.uniformUnitIntervalMeasure.real (Set.Ioc a b) = b - a := by
  have hsub : Set.Ioc a b ⊆ Set.Iic b := Set.Ioc_subset_Iic_self
  have hdiff : Set.Iic b \ Set.Ioc a b = Set.Iic a := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_Iic, Set.mem_Ioc, not_and, not_le]
    exact ⟨fun ⟨hxb, h⟩ ↦ le_of_not_gt fun hax ↦ not_le_of_gt (h hax) hxb,
      fun hxa ↦ ⟨hxa.trans hab, fun hax ↦ absurd hxa (not_le_of_gt hax)⟩⟩
  have hmeas : MeasurableSet (Set.Ioc a b) := measurableSet_Ioc
  have hb_mem : b ∈ Set.Icc (0 : ℝ) 1 := ⟨ha.trans hab, hb⟩
  have ha_mem : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha, hab.trans hb⟩
  have hdiff_real :=
    measureReal_sdiff (μ := Statistics.uniformUnitIntervalMeasure) hsub hmeas
  rw [hdiff, Statistics.uniformUnitIntervalMeasure_real_Iic hb_mem,
    Statistics.uniformUnitIntervalMeasure_real_Iic ha_mem] at hdiff_real
  linarith

/-- The uniform probability measure on $[0, 1]$ assigns real measure $0$ to $(-\infty, 0]$. -/
private theorem uniformUnitIntervalMeasure_real_Iic_zero :
    Statistics.uniformUnitIntervalMeasure.real (Set.Iic (0 : ℝ)) = 0 :=
  Statistics.uniformUnitIntervalMeasure_real_Iic ⟨le_rfl, zero_le_one⟩

/-- The uniform probability measure on $[0, 1]$ assigns real measure $1$ to $(0, 1]$. -/
theorem uniformUnitIntervalMeasure_real_Ioc_zero_one :
    Statistics.uniformUnitIntervalMeasure.real (Set.Ioc (0 : ℝ) 1) = 1 := by
  simpa using uniformUnitIntervalMeasure_real_Ioc le_rfl zero_le_one le_rfl

/-- Almost every point under `Statistics.uniformUnitIntervalMeasure` lies in $(0, 1]$. -/
theorem ae_mem_Ioc_uniformUnitIntervalMeasure :
    ∀ᵐ ω ∂Statistics.uniformUnitIntervalMeasure, ω ∈ Set.Ioc (0 : ℝ) 1 := by
  have hcompl : {ω : ℝ | ω ∉ Set.Ioc (0 : ℝ) 1} = (Set.Ioc (0 : ℝ) 1)ᶜ := by ext; simp
  rw [ae_iff, hcompl, prob_compl_eq_zero_iff measurableSet_Ioc]
  have h1 : Statistics.uniformUnitIntervalMeasure.real (Set.Ioc (0 : ℝ) 1) = 1 :=
    uniformUnitIntervalMeasure_real_Ioc_zero_one
  rw [Measure.real] at h1
  exact (ENNReal.toReal_eq_one_iff _).mp h1

/-- Two sets that agree on $(0, 1]$ have identical `Statistics.uniformUnitIntervalMeasure.real`. -/
theorem uniformUnitIntervalMeasure_real_congr_Ioc {S T : Set ℝ}
    (hST : Set.Ioc (0 : ℝ) 1 ∩ S = Set.Ioc (0 : ℝ) 1 ∩ T) :
    Statistics.uniformUnitIntervalMeasure.real S =
      Statistics.uniformUnitIntervalMeasure.real T := by
  have hcompl : Statistics.uniformUnitIntervalMeasure (Set.Ioc (0 : ℝ) 1)ᶜ = 0 := by
    rw [prob_compl_eq_zero_iff measurableSet_Ioc]
    have h1 : Statistics.uniformUnitIntervalMeasure.real (Set.Ioc (0 : ℝ) 1) = 1 :=
      uniformUnitIntervalMeasure_real_Ioc_zero_one
    rw [Measure.real] at h1
    exact (ENNReal.toReal_eq_one_iff _).mp h1
  have hinter : ∀ A : Set ℝ,
      Statistics.uniformUnitIntervalMeasure A =
        Statistics.uniformUnitIntervalMeasure (Set.Ioc (0 : ℝ) 1 ∩ A) := by
    intro A
    have hsub : A \ (Set.Ioc (0 : ℝ) 1 ∩ A) ⊆ (Set.Ioc (0 : ℝ) 1)ᶜ := by
      intro x hx
      simp only [Set.mem_sdiff, Set.mem_inter_iff, not_and] at hx
      exact fun hIoc ↦ hx.2 hIoc hx.1
    exact (measure_eq_measure_of_null_sdiff Set.inter_subset_right
      (measure_mono_null hsub hcompl)).symm
  simp only [Measure.real, hinter S, hinter T, hST]

/-! ### Clamped Interval-Swap Coupling and Parameterized LFC Family -/

/-- Clamped measure-preserving piecewise translation on $[0, 1]$ mapping the selection window
$(a, a + \mathrm{len}]$ onto $(0, \mathrm{len}]$, shifting $(0, a]$ to
$(\mathrm{len}, a + \mathrm{len}]$, and fixing $(a + \mathrm{len}, 1]$. -/
noncomputable def intervalSwap (a len ω : ℝ) : ℝ :=
  if ω ≤ 0 then 0
  else if ω ≤ a then ω + len
  else if ω ≤ a + len then ω - a
  else if ω ≤ 1 then ω
  else 1

theorem intervalSwap_def (a len ω : ℝ) :
    intervalSwap a len ω =
      if ω ≤ 0 then 0
      else if ω ≤ a then ω + len
      else if ω ≤ a + len then ω - a
      else if ω ≤ 1 then ω
      else 1 := by
  unfold intervalSwap; rfl

private theorem measurable_intervalSwap (a len : ℝ) :
    Measurable (intervalSwap a len) := by
  unfold intervalSwap
  refine Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const ?_
  refine Measurable.ite (measurableSet_le measurable_id measurable_const)
    (measurable_id.add measurable_const) ?_
  refine Measurable.ite (measurableSet_le measurable_id measurable_const)
    (measurable_id.sub measurable_const) ?_
  exact Measurable.ite (measurableSet_le measurable_id measurable_const)
    measurable_id measurable_const

private theorem intervalSwap_mem_Icc {a len : ℝ} (ha : 0 ≤ a) (hlen : 0 ≤ len)
    (halen : a + len ≤ 1) (ω : ℝ) :
    intervalSwap a len ω ∈ Set.Icc (0 : ℝ) 1 := by
  unfold intervalSwap
  split_ifs with h0 h1 h2 h3
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨by linarith, by linarith⟩
  · exact ⟨by linarith, by linarith⟩
  · exact ⟨by linarith, h3⟩
  · exact ⟨zero_le_one, le_rfl⟩

private theorem intervalSwap_of_mem_Ioc_left {a len ω : ℝ}
    (hω : ω ∈ Set.Ioc 0 a) :
    intervalSwap a len ω = ω + len := by
  rcases hω with ⟨h0, ha⟩
  have hnot0 : ¬ ω ≤ 0 := not_le_of_gt h0
  simp only [intervalSwap, hnot0, ha, ↓reduceIte]

private theorem intervalSwap_of_mem_Ioc_window {a len ω : ℝ} (ha : 0 ≤ a)
    (hω : ω ∈ Set.Ioc a (a + len)) :
    intervalSwap a len ω = ω - a := by
  rcases hω with ⟨h1, h2⟩
  have h0 : 0 < ω := lt_of_le_of_lt ha h1
  have hnot0 : ¬ ω ≤ 0 := not_le_of_gt h0
  have hnota : ¬ ω ≤ a := not_le_of_gt h1
  simp only [intervalSwap, hnot0, hnota, h2, ↓reduceIte]

private theorem intervalSwap_of_Ioc_tail {a len ω : ℝ} (ha : 0 ≤ a) (hlen : 0 ≤ len)
    (hω1 : a + len < ω) (hω2 : ω ≤ 1) :
    intervalSwap a len ω = ω := by
  have h0 : 0 < ω := lt_of_le_of_lt (add_nonneg ha hlen) hω1
  have ha' : a < ω := lt_of_le_of_lt (le_add_of_nonneg_right hlen) hω1
  simp only [intervalSwap, not_le_of_gt h0, not_le_of_gt ha', not_le_of_gt hω1, hω2, ↓reduceIte]

private theorem intervalSwap_pos_of_Ioc {a len ω : ℝ} (hlen : 0 ≤ len)
    (hω : ω ∈ Set.Ioc (0 : ℝ) 1) :
    0 < intervalSwap a len ω := by
  rcases hω with ⟨hω0, _⟩
  unfold intervalSwap
  split_ifs <;> linarith

private theorem intervalSwap_le_iff_mem_Ioc_of_le_len {a len c ω : ℝ}
    (ha : 0 ≤ a) (hclen : c ≤ len) (hω : ω ∈ Set.Ioc (0 : ℝ) 1) :
    intervalSwap a len ω ≤ c ↔ ω ∈ Set.Ioc a (a + c) := by
  rcases hω with ⟨hω0, hω1⟩
  have hnot0 : ¬ ω ≤ 0 := not_le_of_gt hω0
  by_cases h1 : ω ≤ a
  · simp only [intervalSwap, hnot0, h1, ↓reduceIte, Set.mem_Ioc]
    constructor
    · intro hle
      linarith
    · rintro ⟨hgt, _⟩
      exact absurd h1 (not_le_of_gt hgt)
  · push Not at h1
    by_cases h2 : ω ≤ a + len
    · simp only [intervalSwap, hnot0, not_le_of_gt h1, h2, ↓reduceIte, Set.mem_Ioc, h1,
        true_and]
      constructor <;> intro h <;> linarith
    · push Not at h2
      simp only [intervalSwap, hnot0, not_le_of_gt h1, not_le_of_gt h2, hω1, ↓reduceIte,
        Set.mem_Ioc, h1, true_and]
      constructor <;> intro h <;> linarith

private theorem len_lt_intervalSwap_of_not_mem_Ioc {a len ω : ℝ}
    (ha : 0 ≤ a) (hω : ω ∈ Set.Ioc (0 : ℝ) 1)
    (hnot : ω ∉ Set.Ioc a (a + len)) :
    len < intervalSwap a len ω := by
  rcases hω with ⟨hω0, hω1⟩
  have hnot0 : ¬ ω ≤ 0 := not_le_of_gt hω0
  by_cases h1 : ω ≤ a
  · simp only [intervalSwap, hnot0, h1, ↓reduceIte]
    linarith
  · push Not at h1
    have h2 : ¬ ω ≤ a + len := fun hle ↦ hnot ⟨h1, hle⟩
    simp only [intervalSwap, hnot0, not_le_of_gt h1, h2, hω1, ↓reduceIte]
    push Not at h2
    linarith

private theorem uniformUnitIntervalMeasure_real_intervalSwap_le {a len u : ℝ}
    (ha : 0 ≤ a) (hlen : 0 ≤ len) (halen : a + len ≤ 1) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    Statistics.uniformUnitIntervalMeasure.real {ω : ℝ | intervalSwap a len ω ≤ u} = u := by
  rcases hu with ⟨hu₀, hu₁⟩
  by_cases h1 : u ≤ len
  · have hEq : Set.Ioc (0 : ℝ) 1 ∩ {ω : ℝ | intervalSwap a len ω ≤ u} =
        Set.Ioc (0 : ℝ) 1 ∩ Set.Ioc a (a + u) := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact and_congr_right fun hω ↦ intervalSwap_le_iff_mem_Ioc_of_le_len ha h1 hω
    rw [uniformUnitIntervalMeasure_real_congr_Ioc hEq,
      uniformUnitIntervalMeasure_real_Ioc ha (by linarith) (by linarith)]
    ring
  · push Not at h1
    by_cases h2 : u ≤ a + len
    · have hEq : Set.Ioc (0 : ℝ) 1 ∩ {ω : ℝ | intervalSwap a len ω ≤ u} =
          Set.Ioc (0 : ℝ) 1 ∩ (Set.Ioc 0 (u - len) ∪ Set.Ioc a (a + len)) := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_ofPred_eq, Set.mem_union]
        constructor
        · rintro ⟨⟨hω0, hω1⟩, hle⟩
          refine ⟨⟨hω0, hω1⟩, ?_⟩
          have hnot0 : ¬ ω ≤ 0 := not_le_of_gt hω0
          by_cases hωa : ω ≤ a
          · simp only [intervalSwap, hnot0, hωa, ↓reduceIte] at hle
            exact Or.inl ⟨hω0, by linarith⟩
          · push Not at hωa
            by_cases hωal : ω ≤ a + len
            · exact Or.inr ⟨hωa, hωal⟩
            · push Not at hωal
              simp only [intervalSwap, hnot0, not_le_of_gt hωa, not_le_of_gt hωal, hω1,
                ↓reduceIte] at hle
              linarith
        · rintro ⟨⟨hω0, hω1⟩, hmem⟩
          refine ⟨⟨hω0, hω1⟩, ?_⟩
          have hnot0 : ¬ ω ≤ 0 := not_le_of_gt hω0
          rcases hmem with ⟨_, hωu⟩ | ⟨hωa, hωal⟩
          · have hωa : ω ≤ a := by linarith
            simp only [intervalSwap, hnot0, hωa, ↓reduceIte]
            linarith
          · simp only [intervalSwap, hnot0, not_le_of_gt hωa, hωal, ↓reduceIte]
            linarith
      rw [uniformUnitIntervalMeasure_real_congr_Ioc hEq]
      have hdisj : Disjoint (Set.Ioc 0 (u - len)) (Set.Ioc a (a + len)) := by
        rw [Set.disjoint_iff]
        rintro ω ⟨⟨_, hω1⟩, ⟨hω2, _⟩⟩
        linarith
      rw [measureReal_union hdisj measurableSet_Ioc,
        uniformUnitIntervalMeasure_real_Ioc le_rfl (by linarith) (by linarith),
        uniformUnitIntervalMeasure_real_Ioc ha (by linarith) halen]
      ring
    · push Not at h2
      have hEq : Set.Ioc (0 : ℝ) 1 ∩ {ω : ℝ | intervalSwap a len ω ≤ u} =
          Set.Ioc (0 : ℝ) 1 ∩ Set.Ioc 0 u := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨⟨hω0, hω1⟩, hle⟩
          refine ⟨⟨hω0, hω1⟩, hω0, ?_⟩
          have hnot0 : ¬ ω ≤ 0 := not_le_of_gt hω0
          by_cases hωa : ω ≤ a
          · linarith
          · push Not at hωa
            by_cases hωal : ω ≤ a + len
            · linarith
            · push Not at hωal
              simp only [intervalSwap, hnot0, not_le_of_gt hωa, not_le_of_gt hωal, hω1,
                ↓reduceIte] at hle
              exact hle
        · rintro ⟨⟨hω0, hω1⟩, _, hωu⟩
          refine ⟨⟨hω0, hω1⟩, ?_⟩
          have hnot0 : ¬ ω ≤ 0 := not_le_of_gt hω0
          by_cases hωa : ω ≤ a
          · simp only [intervalSwap, hnot0, hωa, ↓reduceIte]
            linarith
          · push Not at hωa
            by_cases hωal : ω ≤ a + len
            · simp only [intervalSwap, hnot0, not_le_of_gt hωa, hωal, ↓reduceIte]
              linarith
            · push Not at hωal
              simp only [intervalSwap, hnot0, not_le_of_gt hωa, not_le_of_gt hωal, hω1,
                ↓reduceIte]
              exact hωu
      rw [uniformUnitIntervalMeasure_real_congr_Ioc hEq,
        uniformUnitIntervalMeasure_real_Ioc le_rfl hu₀ hu₁, sub_zero]

/-- Cumulative prefix offset $\sum_{k \in I_0, k < i} w_k \tau$ for the selection window of
true null hypothesis $i \in I_0$. -/
def lfcOffset (I₀ : Finset (Fin m)) (w : Fin m → ℝ) (τ : ℝ) (i : Fin m) : ℝ :=
  ∑ k ∈ I₀.filter (· < i), w k * τ

theorem lfcOffset_def (I₀ : Finset (Fin m)) (w : Fin m → ℝ) (τ : ℝ) (i : Fin m) :
    lfcOffset I₀ w τ i = ∑ k ∈ I₀.filter (· < i), w k * τ := by
  unfold lfcOffset; rfl

/-- The selection window $(a_i, a_i + w_i c]$ for hypothesis $i \in I_0$ at threshold $c$. -/
def lfcWindow (I₀ : Finset (Fin m)) (w : Fin m → ℝ) (τ : ℝ) (i : Fin m) (c : ℝ) : Set ℝ :=
  Set.Ioc (lfcOffset I₀ w τ i) (lfcOffset I₀ w τ i + w i * c)

theorem lfcWindow_def (I₀ : Finset (Fin m)) (w : Fin m → ℝ) (τ : ℝ) (i : Fin m) (c : ℝ) :
    lfcWindow I₀ w τ i c = Set.Ioc (lfcOffset I₀ w τ i) (lfcOffset I₀ w τ i + w i * c) := by
  unfold lfcWindow; rfl

private theorem lfcOffset_nonneg {I₀ : Finset (Fin m)} {w : Fin m → ℝ} {τ : ℝ}
    (hw : ∀ i, 0 < w i) (hτ : 0 ≤ τ) (i : Fin m) :
    0 ≤ lfcOffset I₀ w τ i :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw k).le hτ

private theorem lfcOffset_add_le_of_lt {I₀ : Finset (Fin m)} {w : Fin m → ℝ} {τ : ℝ}
    (hw : ∀ k, 0 < w k) (hτ : 0 ≤ τ) {i j : Fin m} (hi : i ∈ I₀) (hij : i < j) :
    lfcOffset I₀ w τ i + w i * τ ≤ lfcOffset I₀ w τ j := by
  have hmem : i ∈ I₀.filter (· < j) := Finset.mem_filter.mpr ⟨hi, hij⟩
  have hnot : i ∉ I₀.filter (· < i) := by simp
  have hsub : insert i (I₀.filter (· < i)) ⊆ I₀.filter (· < j) := by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk'
    · exact hmem
    · rcases Finset.mem_filter.mp hk' with ⟨hkI, hki⟩
      exact Finset.mem_filter.mpr ⟨hkI, hki.trans hij⟩
  have hins : ∑ k ∈ insert i (I₀.filter (· < i)), w k * τ =
      lfcOffset I₀ w τ i + w i * τ := by
    rw [Finset.sum_insert hnot, add_comm, lfcOffset]
  rw [← hins, lfcOffset]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ mul_nonneg (hw k).le hτ

private theorem lfcOffset_add_le_sum {I₀ : Finset (Fin m)} {w : Fin m → ℝ} {τ : ℝ}
    (hw : ∀ k, 0 < w k) (hτ : 0 ≤ τ) {i : Fin m} (hi : i ∈ I₀) :
    lfcOffset I₀ w τ i + w i * τ ≤ (∑ k ∈ I₀, w k) * τ := by
  rw [Finset.sum_mul]
  have hnot : i ∉ I₀.filter (· < i) := by simp
  have hsub : insert i (I₀.filter (· < i)) ⊆ I₀ := by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk'
    · exact hi
    · exact (Finset.mem_filter.mp hk').1
  have hins : ∑ k ∈ insert i (I₀.filter (· < i)), w k * τ =
      lfcOffset I₀ w τ i + w i * τ := by
    rw [Finset.sum_insert hnot, add_comm, lfcOffset]
  rw [← hins]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ mul_nonneg (hw k).le hτ

/-- For distinct $i, j \in I_0$ and $c_1, c_2 \le \tau$, the selection windows
`lfcWindow I₀ w τ i c₁` and `lfcWindow I₀ w τ j c₂` are disjoint. -/
theorem disjoint_lfcWindow {I₀ : Finset (Fin m)} {w : Fin m → ℝ} {τ c₁ c₂ : ℝ}
    (hw : ∀ k, 0 < w k) (hτ : 0 ≤ τ) (hc₁ : c₁ ≤ τ) (hc₂ : c₂ ≤ τ)
    {i j : Fin m} (hi : i ∈ I₀) (hj : j ∈ I₀) (hij : i ≠ j) :
    Disjoint (lfcWindow I₀ w τ i c₁) (lfcWindow I₀ w τ j c₂) := by
  rw [lfcWindow_def, lfcWindow_def, Set.disjoint_iff]
  rintro ω ⟨⟨hi1, hi2⟩, ⟨hj1, hj2⟩⟩
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hbound := lfcOffset_add_le_of_lt hw hτ hi hlt
    have hwi : w i * c₁ ≤ w i * τ := mul_le_mul_of_nonneg_left hc₁ (hw i).le
    linarith
  · have hbound := lfcOffset_add_le_of_lt hw hτ hj hgt
    have hwj : w j * c₂ ≤ w j * τ := mul_le_mul_of_nonneg_left hc₂ (hw j).le
    linarith

/-- For $i \in I_0$ and $0 \le c \le \tau$ with $(\sum_{k \in I_0} w_k)\tau \le 1$,
`lfcWindow I₀ w τ i c` is a subset of $(0, 1]$. -/
theorem lfcWindow_subset_Ioc {I₀ : Finset (Fin m)} {w : Fin m → ℝ} {τ c : ℝ}
    (hw : ∀ k, 0 < w k) (hτ₀ : 0 ≤ τ) (hτ₁ : (∑ k ∈ I₀, w k) * τ ≤ 1)
    {i : Fin m} (hi : i ∈ I₀) (hc : c ≤ τ) :
    lfcWindow I₀ w τ i c ⊆ Set.Ioc (0 : ℝ) 1 := by
  rw [lfcWindow_def]
  rintro ω ⟨h1, h2⟩
  have hoff0 : 0 ≤ lfcOffset I₀ w τ i := lfcOffset_nonneg hw hτ₀ i
  have hoff1 : lfcOffset I₀ w τ i + w i * τ ≤ 1 :=
    (lfcOffset_add_le_sum hw hτ₀ hi).trans hτ₁
  have hwic : w i * c ≤ w i * τ := mul_le_mul_of_nonneg_left hc (hw i).le
  exact ⟨lt_of_le_of_lt hoff0 h1, by linarith⟩

theorem uniformUnitIntervalMeasure_real_lfcWindow {I₀ : Finset (Fin m)} {w : Fin m → ℝ}
    {τ c : ℝ} (hw : ∀ k, 0 < w k) (hτ₀ : 0 ≤ τ) (hτ₁ : (∑ k ∈ I₀, w k) * τ ≤ 1)
    {i : Fin m} (hi : i ∈ I₀) (hc₀ : 0 ≤ c) (hc : c ≤ τ) :
    Statistics.uniformUnitIntervalMeasure.real (lfcWindow I₀ w τ i c) = w i * c := by
  rw [lfcWindow_def]
  have hoff0 : 0 ≤ lfcOffset I₀ w τ i := lfcOffset_nonneg hw hτ₀ i
  have hoff1 : lfcOffset I₀ w τ i + w i * τ ≤ 1 :=
    (lfcOffset_add_le_sum hw hτ₀ hi).trans hτ₁
  have hwic0 : 0 ≤ w i * c := mul_nonneg (hw i).le hc₀
  have hwic : w i * c ≤ w i * τ := mul_le_mul_of_nonneg_left hc (hw i).le
  rw [uniformUnitIntervalMeasure_real_Ioc hoff0 (by linarith) (by linarith)]
  ring

theorem uniformUnitIntervalMeasure_real_biUnion_lfcWindow {I₀ : Finset (Fin m)}
    {w : Fin m → ℝ} {τ c : ℝ} (hw : ∀ k, 0 < w k) (hτ₀ : 0 ≤ τ)
    (hτ₁ : (∑ k ∈ I₀, w k) * τ ≤ 1) (hc₀ : 0 ≤ c) (hc : c ≤ τ) :
    Statistics.uniformUnitIntervalMeasure.real (⋃ i ∈ I₀, lfcWindow I₀ w τ i c) =
      (∑ i ∈ I₀, w i) * c := by
  have hdisj : (I₀ : Set (Fin m)).PairwiseDisjoint (fun i ↦ lfcWindow I₀ w τ i c) :=
    fun i hi j hj hij ↦ disjoint_lfcWindow hw hτ₀ hc hc hi hj hij
  rw [measureReal_biUnion_finset hdisj (fun _ _ ↦ by rw [lfcWindow_def]; exact measurableSet_Ioc)]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  exact uniformUnitIntervalMeasure_real_lfcWindow hw hτ₀ hτ₁ hi hc₀ hc

/-- The parameterized Least Favorable Configuration (LFC) joint $p$-value coupling: false null
$p$-values ($i \notin I_0$) are identically $0$, and true null $p$-values ($i \in I_0$) are defined
via the clamped interval swap on `Statistics.uniformUnitIntervalMeasure`. -/
noncomputable def lfcPValue (I₀ : Finset (Fin m)) (w : Fin m → ℝ) (τ : ℝ)
    (i : Fin m) (ω : ℝ) : ℝ :=
  if i ∈ I₀ then intervalSwap (lfcOffset I₀ w τ i) (w i * τ) ω else 0

@[simp]
theorem lfcPValue_of_not_mem {I₀ : Finset (Fin m)} (w : Fin m → ℝ) (τ : ℝ)
    {i : Fin m} (hi : i ∉ I₀) (ω : ℝ) :
    lfcPValue I₀ w τ i ω = 0 := by
  unfold lfcPValue
  simp [hi]

@[simp]
theorem lfcPValue_of_mem {I₀ : Finset (Fin m)} (w : Fin m → ℝ) (τ : ℝ)
    {i : Fin m} (hi : i ∈ I₀) (ω : ℝ) :
    lfcPValue I₀ w τ i ω = intervalSwap (lfcOffset I₀ w τ i) (w i * τ) ω := by
  unfold lfcPValue
  simp [hi]

theorem lfcPValue_mem_Icc {I₀ : Finset (Fin m)} {w : Fin m → ℝ} {τ : ℝ}
    (hw : ∀ k, 0 < w k) (hτ₀ : 0 ≤ τ) (hτ₁ : (∑ k ∈ I₀, w k) * τ ≤ 1)
    (i : Fin m) (ω : ℝ) :
    lfcPValue I₀ w τ i ω ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hi : i ∈ I₀
  · rw [lfcPValue_of_mem w τ hi]
    exact intervalSwap_mem_Icc (lfcOffset_nonneg hw hτ₀ i) (mul_nonneg (hw i).le hτ₀)
      ((lfcOffset_add_le_sum hw hτ₀ hi).trans hτ₁) ω
  · rw [lfcPValue_of_not_mem w τ hi]
    exact ⟨le_rfl, zero_le_one⟩

theorem measurable_lfcPValue (I₀ : Finset (Fin m)) (w : Fin m → ℝ) (τ : ℝ) :
    Measurable (fun ω i ↦ lfcPValue I₀ w τ i ω) := by
  refine Measurable.of_eval fun i ↦ ?_
  by_cases hi : i ∈ I₀
  · simp only [lfcPValue_of_mem w τ hi]
    exact measurable_intervalSwap _ _
  · simp only [lfcPValue_of_not_mem w τ hi]
    exact measurable_const

theorem lfcPValue_pos_of_mem {I₀ : Finset (Fin m)} {w : Fin m → ℝ} {τ ω : ℝ}
    (hw : ∀ k, 0 < w k) (hτ₀ : 0 ≤ τ) {i : Fin m} (hi : i ∈ I₀)
    (hω : ω ∈ Set.Ioc (0 : ℝ) 1) :
    0 < lfcPValue I₀ w τ i ω := by
  rw [lfcPValue_of_mem w τ hi]
  exact intervalSwap_pos_of_Ioc (mul_nonneg (hw i).le hτ₀) hω

theorem lfcPValue_nonneg {I₀ : Finset (Fin m)} {w : Fin m → ℝ} {τ ω : ℝ}
    (hw : ∀ k, 0 < w k) (hτ₀ : 0 ≤ τ) (hτ₁ : (∑ k ∈ I₀, w k) * τ ≤ 1) (i : Fin m) :
    0 ≤ lfcPValue I₀ w τ i ω :=
  (lfcPValue_mem_Icc hw hτ₀ hτ₁ i ω).1

/-- For every true null $i \in I_0$ and $u \in [0, 1]$, `lfcPValue I₀ w τ i` has exact
$\mathrm{Unif}(0, 1)$ marginal distribution under `Statistics.uniformUnitIntervalMeasure`. -/
theorem lfcPValue_marginal_uniform {I₀ : Finset (Fin m)} {w : Fin m → ℝ} {τ : ℝ}
    (hw : ∀ k, 0 < w k) (hτ₀ : 0 ≤ τ) (hτ₁ : (∑ k ∈ I₀, w k) * τ ≤ 1)
    {i : Fin m} (hi : i ∈ I₀) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    Statistics.uniformUnitIntervalMeasure.real {ω : ℝ | lfcPValue I₀ w τ i ω ≤ u} = u := by
  simp only [lfcPValue_of_mem w τ hi]
  exact uniformUnitIntervalMeasure_real_intervalSwap_le (lfcOffset_nonneg hw hτ₀ i)
    (mul_nonneg (hw i).le hτ₀) ((lfcOffset_add_le_sum hw hτ₀ hi).trans hτ₁) hu

/-- `lfcPValue I₀ w τ` satisfies `IsSuperUniformIcc` on $I_0$. -/
theorem isSuperUniformIcc_lfcPValue {I₀ : Finset (Fin m)} {w : Fin m → ℝ} {τ : ℝ}
    (hw : ∀ k, 0 < w k) (hτ₀ : 0 ≤ τ) (hτ₁ : (∑ k ∈ I₀, w k) * τ ≤ 1) :
    IsSuperUniformIcc I₀ Statistics.uniformUnitIntervalMeasure (lfcPValue I₀ w τ) :=
  (isSuperUniformIcc_iff _ _ _).mpr fun _ hi _ hu ↦
    (lfcPValue_marginal_uniform hw hτ₀ hτ₁ hi hu).le

/-- `lfcPValue I₀ w τ` satisfies `IsSuperUniform` on $I_0$. -/
theorem isSuperUniform_lfcPValue {I₀ : Finset (Fin m)} {w : Fin m → ℝ} {τ : ℝ}
    (hw : ∀ k, 0 < w k) (hτ₀ : 0 ≤ τ) (hτ₁ : (∑ k ∈ I₀, w k) * τ ≤ 1) :
    IsSuperUniform I₀ Statistics.uniformUnitIntervalMeasure (lfcPValue I₀ w τ) :=
  (isSuperUniformIcc_lfcPValue hw hτ₀ hτ₁).isSuperUniform

/-- On $(0, 1]$, for $i \in I_0$ and $0 \le c \le \tau$, $P_i(\omega) \le w_i c$ holds iff
$\omega \in \mathrm{lfcWindow}\, I_0\, w\, \tau\, i\, c$. -/
theorem lfcPValue_le_iff_mem_lfcWindow {I₀ : Finset (Fin m)} {w : Fin m → ℝ} {τ c ω : ℝ}
    (hw : ∀ k, 0 < w k) (hc₀ : 0 ≤ c) (hc : c ≤ τ) {i : Fin m} (hi : i ∈ I₀)
    (hω : ω ∈ Set.Ioc (0 : ℝ) 1) :
    lfcPValue I₀ w τ i ω ≤ w i * c ↔ ω ∈ lfcWindow I₀ w τ i c := by
  have hτ₀ : 0 ≤ τ := hc₀.trans hc
  rw [lfcPValue_of_mem w τ hi, lfcWindow_def]
  exact intervalSwap_le_iff_mem_Ioc_of_le_len (lfcOffset_nonneg hw hτ₀ i)
    (mul_le_mul_of_nonneg_left hc (hw i).le) hω

/-- When $\omega \in \mathrm{lfcWindow}\, I_0\, w\, \tau\, i\, c$ ($c \le \tau$), every other true
null $j \in I_0$ ($j \ne i$) satisfies $w_j \tau < P_j(\omega)$. -/
theorem mul_tau_lt_lfcPValue_of_mem_lfcWindow_ne {I₀ : Finset (Fin m)} {w : Fin m → ℝ}
    {τ c ω : ℝ} (hw : ∀ k, 0 < w k) (hτ₀ : 0 ≤ τ)
    (hc : c ≤ τ) {i j : Fin m} (hi : i ∈ I₀) (hj : j ∈ I₀) (hij : i ≠ j)
    (hω : ω ∈ Set.Ioc (0 : ℝ) 1) (hωw : ω ∈ lfcWindow I₀ w τ i c) :
    w j * τ < lfcPValue I₀ w τ j ω := by
  rw [lfcPValue_of_mem w τ hj]
  have hdisj := disjoint_lfcWindow hw hτ₀ hc le_rfl hi hj hij
  have hnot : ω ∉ lfcWindow I₀ w τ j τ := Set.disjoint_left.mp hdisj hωw
  rw [lfcWindow_def] at hnot
  exact len_lt_intervalSwap_of_not_mem_Ioc (lfcOffset_nonneg hw hτ₀ j) hω hnot

/-- Inside the selection window of $i \in I_0$, the raw $p$-value of $i$ is strictly smaller than
every other true null $j \in I_0 \setminus \{i\}$. -/
theorem lfcPValue_lt_of_mem_lfcWindow_ne {I₀ : Finset (Fin m)} {w : Fin m → ℝ}
    {τ c ω : ℝ} (hw : ∀ k, 0 < w k) (hτ₀ : 0 ≤ τ)
    (hc : c ≤ τ) {i j : Fin m} (hi : i ∈ I₀) (hj : j ∈ I₀) (hij : i ≠ j)
    (hω : ω ∈ Set.Ioc (0 : ℝ) 1) (hωw : ω ∈ lfcWindow I₀ w τ i c) :
    lfcPValue I₀ w τ i ω < lfcPValue I₀ w τ j ω := by
  rw [lfcWindow_def] at hωw
  have hwi : w i * c ≤ w i * τ := mul_le_mul_of_nonneg_left hc (hw i).le
  have hω_win : ω ∈ Set.Ioc (lfcOffset I₀ w τ i) (lfcOffset I₀ w τ i + w i * τ) :=
    ⟨hωw.1, by linarith [hωw.2]⟩
  have hpi : lfcPValue I₀ w τ i ω = ω - lfcOffset I₀ w τ i := by
    rw [lfcPValue_of_mem w τ hi]
    exact intervalSwap_of_mem_Ioc_window (lfcOffset_nonneg hw hτ₀ i) hω_win
  rw [hpi, lfcPValue_of_mem w τ hj]
  rcases lt_or_gt_of_ne hij with hij_lt | hji_lt
  · have hle_off : lfcOffset I₀ w τ i + w i * τ ≤ lfcOffset I₀ w τ j :=
      lfcOffset_add_le_of_lt hw hτ₀ hi hij_lt
    have hmem_left : ω ∈ Set.Ioc 0 (lfcOffset I₀ w τ j) :=
      ⟨hω.1, hω_win.2.trans hle_off⟩
    have hpj : intervalSwap (lfcOffset I₀ w τ j) (w j * τ) ω = ω + w j * τ :=
      intervalSwap_of_mem_Ioc_left hmem_left
    have hτpos : 0 < τ := lt_of_le_of_lt (lfcOffset_nonneg hw hτ₀ i) hω_win.1 |> fun _ ↦
      by
        by_contra hle0
        have hτ0 : τ = 0 := le_antisymm (not_lt.mp hle0) hτ₀
        simp only [hτ0, lfcOffset, mul_zero, Finset.sum_const_zero, zero_add] at hω_win
        exact absurd hω_win.1 (not_lt_of_ge hω_win.2)
    have hoff_nonneg : 0 ≤ lfcOffset I₀ w τ i := lfcOffset_nonneg hw hτ₀ i
    have hwj_pos : 0 < w j * τ := mul_pos (hw j) hτpos
    rw [hpj]
    linarith
  · have hle_off : lfcOffset I₀ w τ j + w j * τ ≤ lfcOffset I₀ w τ i :=
      lfcOffset_add_le_of_lt hw hτ₀ hj hji_lt
    have hlt_ω : lfcOffset I₀ w τ j + w j * τ < ω := lt_of_le_of_lt hle_off hω_win.1
    have hpj : intervalSwap (lfcOffset I₀ w τ j) (w j * τ) ω = ω :=
      intervalSwap_of_Ioc_tail (lfcOffset_nonneg hw hτ₀ j) (mul_nonneg (hw j).le hτ₀) hlt_ω hω.2
    have hτpos : 0 < τ := by
      by_contra hle0
      have hτ0 : τ = 0 := le_antisymm (not_lt.mp hle0) hτ₀
      simp only [hτ0, lfcOffset, mul_zero, Finset.sum_const_zero, zero_add] at hω_win
      exact absurd hω_win.1 (not_lt_of_ge hω_win.2)
    have hwj_pos : 0 < w j * τ := mul_pos (hw j) hτpos
    have hj_mem_filt : j ∈ I₀.filter (· < i) := Finset.mem_filter.mpr ⟨hj, hji_lt⟩
    have hoff_pos : 0 < lfcOffset I₀ w τ i := by
      rw [lfcOffset]
      exact Finset.sum_pos (fun k _ ↦ mul_pos (hw k) hτpos) ⟨j, hj_mem_filt⟩
    rw [hpj]
    linarith

/-- The WHP/WAP LFC joint coupling, setting $\tau = 1 / \sum_{k \in I_0} w_k$. -/
noncomputable def whpLfcPValue (I₀ : Finset (Fin m)) (w : Fin m → ℝ)
    (i : Fin m) (ω : ℝ) : ℝ :=
  lfcPValue I₀ w (1 / ∑ k ∈ I₀, w k) i ω

theorem whpLfcPValue_apply (I₀ : Finset (Fin m)) (w : Fin m → ℝ) (i : Fin m) (ω : ℝ) :
    whpLfcPValue I₀ w i ω = lfcPValue I₀ w (1 / ∑ k ∈ I₀, w k) i ω := by
  unfold whpLfcPValue; rfl

@[simp]
theorem whpLfcPValue_of_not_mem {I₀ : Finset (Fin m)} (w : Fin m → ℝ)
    {i : Fin m} (hi : i ∉ I₀) (ω : ℝ) :
    whpLfcPValue I₀ w i ω = 0 := by
  rw [whpLfcPValue_apply, lfcPValue_of_not_mem w _ hi]

@[simp]
theorem whpLfcPValue_of_mem {I₀ : Finset (Fin m)} (w : Fin m → ℝ)
    {i : Fin m} (hi : i ∈ I₀) (ω : ℝ) :
    whpLfcPValue I₀ w i ω =
      intervalSwap (lfcOffset I₀ w (1 / ∑ k ∈ I₀, w k) i)
        (w i * (1 / ∑ k ∈ I₀, w k)) ω := by
  rw [whpLfcPValue_apply, lfcPValue_of_mem w _ hi]

theorem sum_mul_one_div_le_one (I₀ : Finset (Fin m)) {w : Fin m → ℝ} (hw : ∀ k, 0 < w k) :
    (∑ k ∈ I₀, w k) * (1 / ∑ k ∈ I₀, w k) ≤ 1 := by
  by_cases hI : I₀.Nonempty
  · have hpos : 0 < ∑ k ∈ I₀, w k := Finset.sum_pos (fun k _ ↦ hw k) hI
    rw [mul_one_div_cancel hpos.ne']
  · rw [Finset.not_nonempty_iff_eq_empty.mp hI]
    simp

theorem whpLfcPValue_mem_Icc (I₀ : Finset (Fin m)) {w : Fin m → ℝ} (hw : ∀ k, 0 < w k)
    (i : Fin m) (ω : ℝ) :
    whpLfcPValue I₀ w i ω ∈ Set.Icc (0 : ℝ) 1 := by
  rw [whpLfcPValue_apply]
  have hsum : 0 ≤ ∑ k ∈ I₀, w k := Finset.sum_nonneg fun k _ ↦ (hw k).le
  exact lfcPValue_mem_Icc hw (one_div_nonneg.mpr hsum) (sum_mul_one_div_le_one I₀ hw) i ω

theorem measurable_whpLfcPValue (I₀ : Finset (Fin m)) (w : Fin m → ℝ) :
    Measurable (fun ω i ↦ whpLfcPValue I₀ w i ω) := by
  simpa only [whpLfcPValue_apply] using measurable_lfcPValue I₀ w (1 / ∑ k ∈ I₀, w k)

theorem isSuperUniformIcc_whpLfcPValue (I₀ : Finset (Fin m)) {w : Fin m → ℝ}
    (hw : ∀ k, 0 < w k) :
    IsSuperUniformIcc I₀ Statistics.uniformUnitIntervalMeasure (whpLfcPValue I₀ w) := by
  rw [isSuperUniformIcc_iff]
  intro i hi u hu
  rw [show {ω : ℝ | whpLfcPValue I₀ w i ω ≤ u} =
      {ω : ℝ | lfcPValue I₀ w (1 / ∑ k ∈ I₀, w k) i ω ≤ u} by
    ext ω; simp only [Set.mem_ofPred_eq, whpLfcPValue_apply]]
  have hsum : 0 ≤ ∑ k ∈ I₀, w k := Finset.sum_nonneg fun k _ ↦ (hw k).le
  exact (isSuperUniformIcc_iff _ _ _).mp (isSuperUniformIcc_lfcPValue hw
    (one_div_nonneg.mpr hsum) (sum_mul_one_div_le_one I₀ hw)) i hi u hu

theorem isSuperUniform_whpLfcPValue (I₀ : Finset (Fin m)) {w : Fin m → ℝ}
    (hw : ∀ k, 0 < w k) :
    IsSuperUniform I₀ Statistics.uniformUnitIntervalMeasure (whpLfcPValue I₀ w) :=
  (isSuperUniformIcc_whpLfcPValue I₀ hw).isSuperUniform

/-! ### Independent-$U_2^j$ Mixture LFC Probability Measure -/

/-- The uniform probability measure on $[a, b]$, obtained by pushing forward
`Statistics.uniformUnitIntervalMeasure` along $\omega \mapsto a + (b - a)\omega$. -/
noncomputable def unifIccMeasure (a b : ℝ) : Measure ℝ :=
  Statistics.uniformUnitIntervalMeasure.map (fun ω ↦ a + (b - a) * ω)

theorem unifIccMeasure_def (a b : ℝ) :
    unifIccMeasure a b =
      Statistics.uniformUnitIntervalMeasure.map (fun ω ↦ a + (b - a) * ω) := by
  unfold unifIccMeasure; rfl

private theorem measurable_affineScale (a len : ℝ) :
    Measurable (fun ω : ℝ ↦ a + len * ω) :=
  measurable_const.add (measurable_const.mul measurable_id)

instance instIsProbabilityMeasureUnifIccMeasure (a b : ℝ) :
    IsProbabilityMeasure (unifIccMeasure a b) := by
  rw [unifIccMeasure_def]
  exact MeasureTheory.instIsProbabilityMeasureMap

theorem unifIccMeasure_real_Iic_of_lt_left {a b x : ℝ} (hab : a ≤ b) (hx : x < a) :
    (unifIccMeasure a b).real (Set.Iic x) = 0 := by
  rw [unifIccMeasure_def, Measure.real,
    Measure.map_apply (measurable_affineScale a (b - a)) measurableSet_Iic]
  change Statistics.uniformUnitIntervalMeasure.real
      {ω : ℝ | a + (b - a) * ω ≤ x} = 0
  have hEq : Set.Ioc (0 : ℝ) 1 ∩ {ω : ℝ | a + (b - a) * ω ≤ x} =
      Set.Ioc (0 : ℝ) 1 ∩ (∅ : Set ℝ) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
      and_false, iff_false, not_and, not_le]
    rintro ⟨hω0, _⟩
    have hmul : 0 ≤ (b - a) * ω := mul_nonneg (sub_nonneg.mpr hab) hω0.le
    linarith
  rw [uniformUnitIntervalMeasure_real_congr_Ioc hEq]
  simp

theorem unifIccMeasure_real_Iic_of_right_le {a b x : ℝ} (hab : a ≤ b) (hx : b ≤ x) :
    (unifIccMeasure a b).real (Set.Iic x) = 1 := by
  rw [unifIccMeasure_def, Measure.real,
    Measure.map_apply (measurable_affineScale a (b - a)) measurableSet_Iic]
  change Statistics.uniformUnitIntervalMeasure.real
      {ω : ℝ | a + (b - a) * ω ≤ x} = 1
  have hEq : Set.Ioc (0 : ℝ) 1 ∩ {ω : ℝ | a + (b - a) * ω ≤ x} =
      Set.Ioc (0 : ℝ) 1 ∩ Set.Ioc (0 : ℝ) 1 := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_ofPred_eq, and_self]
    refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
    have hmul : (b - a) * ω ≤ (b - a) * 1 := mul_le_mul_of_nonneg_left h.2 (sub_nonneg.mpr hab)
    linarith
  rw [uniformUnitIntervalMeasure_real_congr_Ioc hEq]
  exact uniformUnitIntervalMeasure_real_Ioc_zero_one

theorem unifIccMeasure_real_Iic_of_mem_Icc {a b x : ℝ} (hab : a < b)
    (hax : a ≤ x) (hxb : x ≤ b) :
    (unifIccMeasure a b).real (Set.Iic x) = (x - a) / (b - a) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [unifIccMeasure_def, Measure.real,
    Measure.map_apply (measurable_affineScale a (b - a)) measurableSet_Iic]
  have hpre : (fun ω : ℝ ↦ a + (b - a) * ω) ⁻¹' Set.Iic x = Set.Iic ((x - a) / (b - a)) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_Iic]
    rw [le_div_iff₀ hba, mul_comm ω (b - a)]
    constructor <;> intro h <;> linarith
  rw [hpre]
  exact Statistics.uniformUnitIntervalMeasure_real_Iic
    ⟨div_nonneg (sub_nonneg.mpr hax) hba.le, (div_le_one hba).mpr (by linarith)⟩

theorem unifIccMeasure_real_Ioc_of_subset {a b c d : ℝ} (hab : a < b)
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
    (unifIccMeasure a b).real (Set.Ioc c d) = (d - c) / (b - a) := by
  have hsub : Set.Ioc c d ⊆ Set.Iic d := Set.Ioc_subset_Iic_self
  have hdiff : Set.Iic d \ Set.Ioc c d = Set.Iic c := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_Iic, Set.mem_Ioc, not_and, not_le]
    exact ⟨fun ⟨hxd, h⟩ ↦ le_of_not_gt fun hcx ↦ not_le_of_gt (h hcx) hxd,
      fun hxc ↦ ⟨hxc.trans hcd, fun hcx ↦ absurd hxc (not_le_of_gt hcx)⟩⟩
  have hd_real := measureReal_sdiff (μ := unifIccMeasure a b) hsub measurableSet_Ioc
  rw [hdiff, unifIccMeasure_real_Iic_of_mem_Icc hab (hac.trans hcd) hdb,
    unifIccMeasure_real_Iic_of_mem_Icc hab hac (hcd.trans hdb)] at hd_real
  linarith [show (d - c) / (b - a) = (d - a) / (b - a) - (c - a) / (b - a) by ring]

theorem ae_mem_Ioc_unifIccMeasure {a b : ℝ} (hab : a < b) :
    ∀ᵐ x ∂unifIccMeasure a b, x ∈ Set.Ioc a b := by
  have hcompl : {x : ℝ | x ∉ Set.Ioc a b} = (Set.Ioc a b)ᶜ := by ext; simp
  rw [ae_iff, hcompl, prob_compl_eq_zero_iff measurableSet_Ioc]
  have h1 : (unifIccMeasure a b).real (Set.Ioc a b) = 1 := by
    rw [unifIccMeasure_real_Ioc_of_subset hab le_rfl hab.le le_rfl,
      div_self (sub_pos.mpr hab).ne']
  rw [Measure.real] at h1
  exact (ENNReal.toReal_eq_one_iff _).mp h1

theorem ae_mem_Icc_unifIccMeasure {a b : ℝ} (hab : a ≤ b) (ha0 : 0 ≤ a) (hb1 : b ≤ 1) :
    ∀ᵐ x ∂unifIccMeasure a b, x ∈ Set.Icc (0 : ℝ) 1 := by
  have hcompl : {x : ℝ | x ∉ Set.Icc (0 : ℝ) 1} = (Set.Icc (0 : ℝ) 1)ᶜ := by ext; simp
  rw [ae_iff, hcompl, prob_compl_eq_zero_iff measurableSet_Icc]
  have hsub : Set.Ioc (0 : ℝ) 1 ⊆ (fun ω ↦ a + (b - a) * ω) ⁻¹' Set.Icc 0 1 := by
    intro ω ⟨hω0, hω1⟩
    have hmul0 : 0 ≤ (b - a) * ω := mul_nonneg (sub_nonneg.mpr hab) hω0.le
    have hmul1 : (b - a) * ω ≤ b - a :=
      mul_le_of_le_one_right (sub_nonneg.mpr hab) hω1
    exact ⟨by linarith, by linarith⟩
  rw [unifIccMeasure_def, Measure.map_apply (measurable_affineScale a (b - a)) measurableSet_Icc]
  apply le_antisymm prob_le_one
  have hIoc1 : Statistics.uniformUnitIntervalMeasure (Set.Ioc (0 : ℝ) 1) = 1 := by
    have hr := uniformUnitIntervalMeasure_real_Ioc_zero_one
    rw [Measure.real] at hr
    exact (ENNReal.toReal_eq_one_iff _).mp hr
  exact hIoc1 ▸ measure_mono hsub

/-- Coordinate marginal probability measure for branch `i` of the independent-$U_2^j$ LFC
distribution: $\delta_0$ on false nulls ($k \notin I_0$), $\mathrm{Unif}(0, w_i / W_0)$ on the
selected true null $k = i$, and $\mathrm{Unif}(w_k / W_0, 1)$ on all remaining true nulls
$k \in I_0 \setminus \{i\}$. -/
noncomputable def branchCoordMeasure (I₀ : Finset (Fin m)) (w : Fin m → ℝ)
    (i k : Fin m) : Measure ℝ :=
  if k ∉ I₀ then Measure.dirac 0
  else if k = i then unifIccMeasure 0 (w i / ∑ r ∈ I₀, w r)
  else unifIccMeasure (w k / ∑ r ∈ I₀, w r) 1

theorem branchCoordMeasure_def (I₀ : Finset (Fin m)) (w : Fin m → ℝ) (i k : Fin m) :
    branchCoordMeasure I₀ w i k =
      if k ∉ I₀ then Measure.dirac 0
      else if k = i then unifIccMeasure 0 (w i / ∑ r ∈ I₀, w r)
      else unifIccMeasure (w k / ∑ r ∈ I₀, w r) 1 := by
  unfold branchCoordMeasure; rfl

@[simp]
theorem branchCoordMeasure_of_notMem {I₀ : Finset (Fin m)} (w : Fin m → ℝ) (i : Fin m)
    {k : Fin m} (hk : k ∉ I₀) :
    branchCoordMeasure I₀ w i k = Measure.dirac 0 := by
  rw [branchCoordMeasure_def, ite_eq_left hk]

@[simp]
theorem branchCoordMeasure_self {I₀ : Finset (Fin m)} (w : Fin m → ℝ)
    {i : Fin m} (hi : i ∈ I₀) :
    branchCoordMeasure I₀ w i i = unifIccMeasure 0 (w i / ∑ r ∈ I₀, w r) := by
  rw [branchCoordMeasure_def, ite_eq_right (not_not.mpr hi), ite_eq_left rfl]

@[simp]
theorem branchCoordMeasure_of_mem_ne {I₀ : Finset (Fin m)} (w : Fin m → ℝ) (i : Fin m)
    {k : Fin m} (hk : k ∈ I₀) (hki : k ≠ i) :
    branchCoordMeasure I₀ w i k = unifIccMeasure (w k / ∑ r ∈ I₀, w r) 1 := by
  rw [branchCoordMeasure_def, ite_eq_right (not_not.mpr hk), ite_eq_right hki]

instance instIsProbabilityMeasureBranchCoordMeasure (I₀ : Finset (Fin m)) (w : Fin m → ℝ)
    (i k : Fin m) :
    IsProbabilityMeasure (branchCoordMeasure I₀ w i k) := by
  rw [branchCoordMeasure_def]
  split_ifs <;> infer_instance

/-- Joint product probability measure for branch `i` of the independent-$U_2^j$ LFC
distribution on $\mathbb{R}^m$. -/
noncomputable def branchMeasure (I₀ : Finset (Fin m)) (w : Fin m → ℝ)
    (i : Fin m) : Measure (Fin m → ℝ) :=
  Measure.pi (branchCoordMeasure I₀ w i)

theorem branchMeasure_def (I₀ : Finset (Fin m)) (w : Fin m → ℝ) (i : Fin m) :
    branchMeasure I₀ w i = Measure.pi (branchCoordMeasure I₀ w i) := by
  unfold branchMeasure; rfl

instance instIsProbabilityMeasureBranchMeasure (I₀ : Finset (Fin m)) (w : Fin m → ℝ)
    (i : Fin m) :
    IsProbabilityMeasure (branchMeasure I₀ w i) := by
  rw [branchMeasure_def]; infer_instance

theorem branchMeasure_real_pi (I₀ : Finset (Fin m)) (w : Fin m → ℝ) (i : Fin m)
    (s : Fin m → Set ℝ) :
    (branchMeasure I₀ w i).real (Set.univ.pi s) =
      ∏ k : Fin m, (branchCoordMeasure I₀ w i k).real (s k) := by
  rw [branchMeasure_def, Measure.real, Measure.pi_pi]
  simp [Measure.real]

theorem branchMeasure_eval_apply (I₀ : Finset (Fin m)) (w : Fin m → ℝ) (i k : Fin m)
    (S : Set ℝ) :
    branchMeasure I₀ w i {p : Fin m → ℝ | p k ∈ S} = branchCoordMeasure I₀ w i k S := by
  let s : Fin m → Set ℝ := Function.update (fun _ ↦ Set.univ) k S
  have hpre : {p : Fin m → ℝ | p k ∈ S} = Set.univ.pi s := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left, s]
    constructor
    · intro hp j
      by_cases hjk : j = k
      · subst hjk; simpa
      · simp [hjk]
    · intro hp
      simpa using hp k
  rw [hpre, branchMeasure_def, Measure.pi_pi]
  have hprod : ∏ j : Fin m, branchCoordMeasure I₀ w i j (s j) =
      branchCoordMeasure I₀ w i k S := by
    rw [Finset.prod_eq_single k]
    · simp [s]
    · intro j _ hjk
      simp [s, hjk, measure_univ]
    · intro hnot
      exact absurd (Finset.mem_univ k) hnot
  exact hprod

theorem branchMeasure_real_eval_le (I₀ : Finset (Fin m)) (w : Fin m → ℝ) (i k : Fin m)
    (u : ℝ) :
    (branchMeasure I₀ w i).real {p : Fin m → ℝ | p k ≤ u} =
      (branchCoordMeasure I₀ w i k).real (Set.Iic u) := by
  have hset : {p : Fin m → ℝ | p k ≤ u} = {p : Fin m → ℝ | p k ∈ Set.Iic u} := by
    ext p; simp
  rw [hset, Measure.real, branchMeasure_eval_apply, Measure.real]

/-- Almost sure branch behavior under `branchMeasure I₀ w i` ($i \in I_0$): every coordinate lies
in $[0, 1]$, false nulls vanish, $P_i \in (0, w_i / W_0]$, and every other true null
$j \in I_0 \setminus \{i\}$ satisfies $P_j \in (w_j / W_0, 1]$. -/
theorem ae_branchMeasure {I₀ : Finset (Fin m)} {w : Fin m → ℝ}
    (hw : ∀ k, 0 < w k) {i : Fin m} (hi : i ∈ I₀) :
    ∀ᵐ p ∂branchMeasure I₀ w i,
      (∀ k, p k ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ k ∉ I₀, p k = 0) ∧
      p i ∈ Set.Ioc 0 (w i / ∑ r ∈ I₀, w r) ∧
      (∀ j ∈ I₀.erase i, p j ∈ Set.Ioc (w j / ∑ r ∈ I₀, w r) 1) := by
  set W₀ := ∑ r ∈ I₀, w r
  have hW₀ : 0 < W₀ := Finset.sum_pos (fun r _ ↦ hw r) ⟨i, hi⟩
  have hw_le_W₀ : ∀ k ∈ I₀, w k ≤ W₀ := fun k hk ↦
    Finset.single_le_sum (fun r _ ↦ (hw r).le) hk
  have h1 : ∀ k, ∀ᵐ p ∂branchMeasure I₀ w i, p k ∈ Set.Icc (0 : ℝ) 1 := by
    intro k
    have hset : {p : Fin m → ℝ | p k ∉ Set.Icc (0 : ℝ) 1} =
        {p : Fin m → ℝ | p k ∈ {x : ℝ | x ∉ Set.Icc (0 : ℝ) 1}} := by
      ext p; simp
    rw [ae_iff, hset, branchMeasure_eval_apply]
    by_cases hkI : k ∈ I₀
    · by_cases hki : k = i
      · subst hki
        rw [branchCoordMeasure_self w hi]
        have hae := ae_mem_Icc_unifIccMeasure (div_nonneg (hw k).le hW₀.le) le_rfl
          ((div_le_one hW₀).mpr (hw_le_W₀ k hi))
        rwa [ae_iff] at hae
      · rw [branchCoordMeasure_of_mem_ne w i hkI hki]
        have hae := ae_mem_Icc_unifIccMeasure ((div_le_one hW₀).mpr (hw_le_W₀ k hkI))
          (div_nonneg (hw k).le hW₀.le) le_rfl
        rwa [ae_iff] at hae
    · rw [branchCoordMeasure_of_notMem w i hkI]
      simp
  have h2 : ∀ k ∉ I₀, ∀ᵐ p ∂branchMeasure I₀ w i, p k = 0 := by
    intro k hk
    have hset : {p : Fin m → ℝ | ¬ p k = 0} =
        {p : Fin m → ℝ | p k ∈ {x : ℝ | ¬ x = 0}} := by
      ext p; simp
    rw [ae_iff, hset, branchMeasure_eval_apply, branchCoordMeasure_of_notMem w i hk]
    simp
  have h3 : ∀ᵐ p ∂branchMeasure I₀ w i, p i ∈ Set.Ioc 0 (w i / W₀) := by
    have hset : {p : Fin m → ℝ | p i ∉ Set.Ioc 0 (w i / W₀)} =
        {p : Fin m → ℝ | p i ∈ {x : ℝ | x ∉ Set.Ioc 0 (w i / W₀)}} := by
      ext p; simp
    rw [ae_iff, hset, branchMeasure_eval_apply, branchCoordMeasure_self w hi]
    have hae := ae_mem_Ioc_unifIccMeasure (div_pos (hw i) hW₀)
    rwa [ae_iff] at hae
  have h4 : ∀ j ∈ I₀.erase i, ∀ᵐ p ∂branchMeasure I₀ w i, p j ∈ Set.Ioc (w j / W₀) 1 := by
    intro j hj
    have hjI : j ∈ I₀ := Finset.mem_of_mem_erase hj
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    have hlt1 : w j / W₀ < 1 := by
      rw [div_lt_one hW₀]
      have hsub : ({i, j} : Finset (Fin m)) ⊆ I₀ := by
        intro r hr
        rcases Finset.mem_insert.mp hr with rfl | hr'
        · exact hi
        · rcases Finset.mem_singleton.mp hr' with rfl; exact hjI
      have hsum : w i + w j ≤ W₀ := by
        rw [← Finset.sum_pair hji.symm]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ ↦ (hw r).le
      linarith [hw i]
    have hset : {p : Fin m → ℝ | p j ∉ Set.Ioc (w j / W₀) 1} =
        {p : Fin m → ℝ | p j ∈ {x : ℝ | x ∉ Set.Ioc (w j / W₀) 1}} := by
      ext p; simp
    rw [ae_iff, hset, branchMeasure_eval_apply, branchCoordMeasure_of_mem_ne w i hjI hji]
    have hae := ae_mem_Ioc_unifIccMeasure hlt1
    rwa [ae_iff] at hae
  rw [← ae_all_iff] at h1
  have h2' : ∀ᵐ p ∂branchMeasure I₀ w i, ∀ k ∉ I₀, p k = 0 := by
    rw [ae_all_iff]
    intro k
    by_cases hk : k ∉ I₀
    · filter_upwards [h2 k hk] with p hp _
      exact hp
    · exact ae_of_all _ fun _ hnk ↦ absurd hnk hk
  have h4' : ∀ᵐ p ∂branchMeasure I₀ w i, ∀ j ∈ I₀.erase i, p j ∈ Set.Ioc (w j / W₀) 1 := by
    rw [ae_all_iff]
    intro j
    by_cases hj : j ∈ I₀.erase i
    · filter_upwards [h4 j hj] with p hp _
      exact hp
    · exact ae_of_all _ fun _ hnj ↦ absurd hnj hj
  filter_upwards [h1, h2', h3, h4'] with p hp1 hp2 hp3 hp4
  exact ⟨hp1, hp2, hp3, hp4⟩

/-- The independent-$U_2^j$ Least Favorable Configuration probability measure on $\mathbb{R}^m$:
selects branch $i \in I_0$ with probability $w_i / \sum_{r \in I_0} w_r$. -/
noncomputable def indepLfcMeasure (I₀ : Finset (Fin m)) (w : Fin m → ℝ) :
    Measure (Fin m → ℝ) :=
  ∑ i ∈ I₀, ENNReal.ofReal (w i / ∑ r ∈ I₀, w r) • branchMeasure I₀ w i

theorem indepLfcMeasure_def (I₀ : Finset (Fin m)) (w : Fin m → ℝ) :
    indepLfcMeasure I₀ w =
      ∑ i ∈ I₀, ENNReal.ofReal (w i / ∑ r ∈ I₀, w r) • branchMeasure I₀ w i := by
  unfold indepLfcMeasure; rfl

theorem isProbabilityMeasure_indepLfcMeasure {I₀ : Finset (Fin m)} (hI₀ : I₀.Nonempty)
    {w : Fin m → ℝ} (hw : ∀ k, 0 < w k) :
    IsProbabilityMeasure (indepLfcMeasure I₀ w) := by
  refine ⟨?_⟩
  rw [indepLfcMeasure_def, sum_apply]
  have hW₀ : 0 < ∑ r ∈ I₀, w r := Finset.sum_pos (fun r _ ↦ hw r) hI₀
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ div_nonneg (hw i).le hW₀.le)]
  rw [← Finset.sum_div, div_self hW₀.ne', ENNReal.ofReal_one]

theorem indepLfcMeasure_real_apply {I₀ : Finset (Fin m)} {w : Fin m → ℝ}
    (hw : ∀ k, 0 < w k) (s : Set (Fin m → ℝ)) :
    (indepLfcMeasure I₀ w).real s =
      ∑ i ∈ I₀, (w i / ∑ r ∈ I₀, w r) * (branchMeasure I₀ w i).real s := by
  rw [indepLfcMeasure_def, Measure.real, sum_apply]
  have hW₀ : 0 ≤ ∑ r ∈ I₀, w r := Finset.sum_nonneg fun r _ ↦ (hw r).le
  have hsum : (∑ i ∈ I₀, (ENNReal.ofReal (w i / ∑ r ∈ I₀, w r) • branchMeasure I₀ w i) s).toReal =
      ∑ i ∈ I₀, ((ENNReal.ofReal (w i / ∑ r ∈ I₀, w r) • branchMeasure I₀ w i) s).toReal := by
    refine ENNReal.toReal_sum fun i _ ↦ ?_
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  rw [hsum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (div_nonneg (hw i).le hW₀)]
  rfl

theorem ae_mem_Icc_indepLfcMeasure {I₀ : Finset (Fin m)} {w : Fin m → ℝ}
    (hw : ∀ k, 0 < w k) :
    ∀ᵐ p ∂indepLfcMeasure I₀ w, ∀ k, p k ∈ Set.Icc (0 : ℝ) 1 := by
  rw [ae_iff, indepLfcMeasure_def, sum_apply]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [smul_apply, smul_eq_mul]
  have hae : (branchMeasure I₀ w i) {p : Fin m → ℝ | ¬ ∀ k, p k ∈ Set.Icc (0 : ℝ) 1} = 0 := by
    have h1 := ae_branchMeasure hw hi
    have h2 : ∀ᵐ p ∂branchMeasure I₀ w i, ∀ k, p k ∈ Set.Icc (0 : ℝ) 1 := by
      filter_upwards [h1] with p hp
      exact hp.1
    rwa [ae_iff] at h2
  rw [hae, mul_zero]

/-- Under `indepLfcMeasure I₀ w`, every true null coordinate $k \in I_0$ has exact
$\mathrm{Unif}(0, 1)$ marginal distribution on $[0, 1]$. -/
theorem indepLfcMeasure_real_le {I₀ : Finset (Fin m)} {w : Fin m → ℝ}
    (hw : ∀ k, 0 < w k) {k : Fin m} (hk : k ∈ I₀) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    (indepLfcMeasure I₀ w).real {p : Fin m → ℝ | p k ≤ u} = u := by
  set W₀ := ∑ r ∈ I₀, w r
  have hW₀ : 0 < W₀ := Finset.sum_pos (fun r _ ↦ hw r) ⟨k, hk⟩
  have hW₀_ne : W₀ ≠ 0 := hW₀.ne'
  have hwk_ne : w k ≠ 0 := (hw k).ne'
  rw [indepLfcMeasure_real_apply hw]
  simp_rw [branchMeasure_real_eval_le]
  rw [← Finset.add_sum_erase I₀ _ hk]
  have hle_W₀ : w k / W₀ ≤ 1 := by
    rw [div_le_one hW₀]
    exact Finset.single_le_sum (fun r _ ↦ (hw r).le) hk
  have hk_term : (w k / W₀) * (branchCoordMeasure I₀ w k k).real (Set.Iic u) =
      (w k / W₀) * (unifIccMeasure 0 (w k / W₀)).real (Set.Iic u) := by
    rw [branchCoordMeasure_self w hk]
  have hother : ∑ i ∈ I₀.erase k, (w i / W₀) * (branchCoordMeasure I₀ w i k).real (Set.Iic u) =
      (1 - w k / W₀) * (unifIccMeasure (w k / W₀) 1).real (Set.Iic u) := by
    have hcongr : ∑ i ∈ I₀.erase k, (w i / W₀) * (branchCoordMeasure I₀ w i k).real (Set.Iic u) =
        ∑ i ∈ I₀.erase k, (w i / W₀) * (unifIccMeasure (w k / W₀) 1).real (Set.Iic u) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hki : k ≠ i := (Finset.ne_of_mem_erase hi).symm
      rw [branchCoordMeasure_of_mem_ne w i hk hki]
    rw [hcongr, ← Finset.sum_mul]
    have hsum_er : ∑ i ∈ I₀.erase k, w i / W₀ = 1 - w k / W₀ := by
      rw [← Finset.sum_div]
      have hadd := Finset.add_sum_erase I₀ w hk
      field_simp
      linarith
    rw [hsum_er]
  rw [hk_term, hother]
  by_cases hlt1 : w k / W₀ < 1
  · by_cases hu_split : u ≤ w k / W₀
    · have h1 : (unifIccMeasure 0 (w k / W₀)).real (Set.Iic u) = u / (w k / W₀) := by
        rw [unifIccMeasure_real_Iic_of_mem_Icc (div_pos (hw k) hW₀) hu.1 hu_split]
        ring
      have h2 : (unifIccMeasure (w k / W₀) 1).real (Set.Iic u) = 0 := by
        rcases lt_or_eq_of_le hu_split with hlt | rfl
        · exact unifIccMeasure_real_Iic_of_lt_left hle_W₀ hlt
        · rw [unifIccMeasure_real_Iic_of_mem_Icc hlt1 le_rfl hle_W₀]
          simp
      rw [h1, h2]
      field_simp
      ring
    · push Not at hu_split
      have h1 : (unifIccMeasure 0 (w k / W₀)).real (Set.Iic u) = 1 :=
        unifIccMeasure_real_Iic_of_right_le (div_nonneg (hw k).le hW₀.le) hu_split.le
      have h2 : (unifIccMeasure (w k / W₀) 1).real (Set.Iic u) =
          (u - w k / W₀) / (1 - w k / W₀) :=
        unifIccMeasure_real_Iic_of_mem_Icc hlt1 hu_split.le hu.2
      have hWsub : W₀ - w k ≠ 0 := sub_ne_zero.mpr ((div_lt_one hW₀).mp hlt1).ne'
      rw [h1, h2]
      field_simp
      ring
  · have hEq1 : w k / W₀ = 1 := le_antisymm hle_W₀ (not_lt.mp hlt1)
    have h1 : (unifIccMeasure 0 (w k / W₀)).real (Set.Iic u) = u := by
      rw [hEq1, unifIccMeasure_real_Iic_of_mem_Icc zero_lt_one hu.1 hu.2]
      ring
    rw [h1, hEq1]
    ring

theorem isSuperUniformIcc_indepLfcMeasure {I₀ : Finset (Fin m)} {w : Fin m → ℝ}
    (hw : ∀ k, 0 < w k) :
    IsSuperUniformIcc I₀ (indepLfcMeasure I₀ w) (fun i p ↦ p i) :=
  (isSuperUniformIcc_iff _ _ _).mpr fun _ hk _ hu ↦ (indepLfcMeasure_real_le hw hk hu).le

theorem isSuperUniform_indepLfcMeasure {I₀ : Finset (Fin m)} {w : Fin m → ℝ}
    (hw : ∀ k, 0 < w k) :
    IsSuperUniform I₀ (indepLfcMeasure I₀ w) (fun i p ↦ p i) :=
  (isSuperUniformIcc_indepLfcMeasure hw).isSuperUniform

/-! ### Counterexample Joint Distribution for Unbalanced Weights -/

/-- Weight vector $w = (1, 10)$ violating the weight-ratio condition at level $\alpha = 1/2$. -/
def remark6_1Weight : Fin 2 → ℝ := ![1, 10]

theorem remark6_1Weight_pos (i : Fin 2) : 0 < remark6_1Weight i := by
  fin_cases i <;> norm_num [remark6_1Weight]

@[simp]
theorem remark6_1Weight_zero : remark6_1Weight 0 = 1 := by
  unfold remark6_1Weight; rfl

@[simp]
theorem remark6_1Weight_one : remark6_1Weight 1 = 10 := by
  unfold remark6_1Weight; rfl

/-- Counterexample joint $p$-value distribution on $m = 2$ with $w = (1, 10)$ and exact
$\mathrm{Unif}(0, 1)$ marginals under `Statistics.uniformUnitIntervalMeasure`. -/
noncomputable def remark6_1PValue (i : Fin 2) (ω : ℝ) : ℝ :=
  if i = 0 then intervalSwap (2 / 11) (8 / 11) ω
  else intervalSwap (1 / 11) (10 / 11) ω

theorem remark6_1PValue_zero_apply (ω : ℝ) :
    remark6_1PValue 0 ω = intervalSwap (2 / 11) (8 / 11) ω := by
  unfold remark6_1PValue; simp

theorem remark6_1PValue_one_apply (ω : ℝ) :
    remark6_1PValue 1 ω = intervalSwap (1 / 11) (10 / 11) ω := by
  unfold remark6_1PValue; simp

theorem measurable_remark6_1PValue :
    Measurable (fun ω i ↦ remark6_1PValue i ω) := by
  refine Measurable.of_eval fun i ↦ ?_
  fin_cases i
  · simpa only [Fin.zero_eta, Fin.isValue, remark6_1PValue_zero_apply] using
      measurable_intervalSwap (2 / 11) (8 / 11)
  · simpa only [Fin.mk_one, Fin.isValue, remark6_1PValue_one_apply] using
      measurable_intervalSwap (1 / 11) (10 / 11)

theorem remark6_1PValue_mem_Icc (i : Fin 2) (ω : ℝ) :
    remark6_1PValue i ω ∈ Set.Icc (0 : ℝ) 1 := by
  fin_cases i
  · change remark6_1PValue 0 ω ∈ Set.Icc (0 : ℝ) 1
    rw [remark6_1PValue_zero_apply]
    exact intervalSwap_mem_Icc (by norm_num) (by norm_num) (by norm_num) ω
  · change remark6_1PValue 1 ω ∈ Set.Icc (0 : ℝ) 1
    rw [remark6_1PValue_one_apply]
    exact intervalSwap_mem_Icc (by norm_num) (by norm_num) (by norm_num) ω

theorem isSuperUniformIcc_remark6_1PValue :
    IsSuperUniformIcc (Finset.univ : Finset (Fin 2))
      Statistics.uniformUnitIntervalMeasure remark6_1PValue := by
  rw [isSuperUniformIcc_iff]
  intro i _ u hu
  fin_cases i
  · change Statistics.uniformUnitIntervalMeasure.real
        {ω : ℝ | remark6_1PValue 0 ω ≤ u} ≤ u
    rw [show {ω : ℝ | remark6_1PValue 0 ω ≤ u} =
        {ω : ℝ | intervalSwap (2 / 11) (8 / 11) ω ≤ u} by
      ext ω; simp only [Set.mem_ofPred_eq, remark6_1PValue_zero_apply]]
    exact (uniformUnitIntervalMeasure_real_intervalSwap_le
      (by norm_num) (by norm_num) (by norm_num) hu).le
  · change Statistics.uniformUnitIntervalMeasure.real
        {ω : ℝ | remark6_1PValue 1 ω ≤ u} ≤ u
    rw [show {ω : ℝ | remark6_1PValue 1 ω ≤ u} =
        {ω : ℝ | intervalSwap (1 / 11) (10 / 11) ω ≤ u} by
      ext ω; simp only [Set.mem_ofPred_eq, remark6_1PValue_one_apply]]
    exact (uniformUnitIntervalMeasure_real_intervalSwap_le
      (by norm_num) (by norm_num) (by norm_num) hu).le

theorem isSuperUniform_remark6_1PValue :
    IsSuperUniform (Finset.univ : Finset (Fin 2))
      Statistics.uniformUnitIntervalMeasure remark6_1PValue :=
  isSuperUniformIcc_remark6_1PValue.isSuperUniform

theorem remark6_1PValue_zero_of_mem_Ioc_left {ω : ℝ} (hω : ω ∈ Set.Ioc (0 : ℝ) (2 / 11)) :
    remark6_1PValue 0 ω = ω + 8 / 11 := by
  rw [remark6_1PValue_zero_apply]
  exact intervalSwap_of_mem_Ioc_left hω

theorem remark6_1PValue_zero_of_mem_Ioc_mid {ω : ℝ} (hω : ω ∈ Set.Ioc (2 / 11 : ℝ) (10 / 11)) :
    remark6_1PValue 0 ω = ω - 2 / 11 := by
  rw [remark6_1PValue_zero_apply]
  exact intervalSwap_of_mem_Ioc_window (by norm_num) ⟨hω.1, by linarith [hω.2]⟩

theorem remark6_1PValue_zero_of_mem_Ioc_right {ω : ℝ} (hω : ω ∈ Set.Ioc (10 / 11 : ℝ) 1) :
    remark6_1PValue 0 ω = ω := by
  have hgt : (2 / 11 : ℝ) + 8 / 11 < ω := by linarith [hω.1]
  rw [remark6_1PValue_zero_apply]
  exact intervalSwap_of_Ioc_tail (by norm_num) (by norm_num) hgt hω.2

theorem remark6_1PValue_one_of_mem_Ioc_left {ω : ℝ} (hω : ω ∈ Set.Ioc (0 : ℝ) (1 / 11)) :
    remark6_1PValue 1 ω = ω + 10 / 11 := by
  rw [remark6_1PValue_one_apply]
  exact intervalSwap_of_mem_Ioc_left hω

theorem remark6_1PValue_one_of_mem_Ioc_right {ω : ℝ} (hω : ω ∈ Set.Ioc (1 / 11 : ℝ) 1) :
    remark6_1PValue 1 ω = ω - 1 / 11 := by
  rw [remark6_1PValue_one_apply]
  exact intervalSwap_of_mem_Ioc_window (by norm_num) ⟨hω.1, by linarith [hω.2]⟩

end Papers.arxiv_2604_20016
