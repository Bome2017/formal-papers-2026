module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weibo Fu, Qian Qin, Guanyang Wang,
   "Spectral Gap for the Binary Fixed-Margin Swap Chain", arXiv:2606.22636,
   https://arxiv.org/abs/2606.22636. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22636.Defs
public import Papers.arxiv_2606_22636.Connectivity
public import Papers.arxiv_2606_22636.HeatBathComparison
public import Papers.arxiv_2606_22636.ThreeRowReduction
public import Papers.arxiv_2606_22636.ThreeRowSpectrum
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.MarkovChain.DisjointDecomposition
public import PaperLib.Probability.MarkovChain.RelaxationTime

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Theorem: Spectral Gap and Mixing Time of the Binary Fixed-Margin Swap Chain

This module formalizes Section 6 and Theorem 2.2 (`thm:main`) of Weibo Fu, Qian Qin, and
Guanyang Wang, *Spectral Gap for the Binary Fixed-Margin Swap Chain* (`arXiv:2606.22636`),
assembling the comparison with the two-row heat-bath (Curveball) chain (Lemma 3.1), the
three-row reduction (Lemma 4.1), the three-row projection inequality (Theorem 5.1), and
swap connectivity / primitivity (Proposition 2.1).

## Main Results

- `spectralGap_heatBathMatrix_ge`: for every feasible pair of margins `(r, c)` with `2 ≤ m`,
  the two-row heat-bath (row-pair Curveball) chain satisfies
  `((m.choose 2 : ℝ)⁻¹) ≤ (heatBathMatrix r c).spectralGap`.
- `mixingTime_heatBathMatrix_le` and `mixingTime_heatBathMatrix_le_two_pow`: unconditional
  polynomial mixing-time bounds for the two-row heat-bath (Curveball) chain.
- `spectralGap_lazySwapMatrix_ge` (**Theorem 2.2, spectral gap**): for every feasible pair of
  margins `(r, c)` with `2 ≤ m` and `2 ≤ n`,
  `((m.choose 2 : ℝ)⁻¹ * (n.choose 2 : ℝ)⁻¹) ≤ (lazySwapMatrix r c).spectralGap`.
- `mixingTime_lazySwapMatrix_le` and `mixingTime_lazySwapMatrix_le_two_pow`
  (**Theorem 2.2, mixing time**): for `0 < ε ≤ 1`,
  `t_mix(ε) ≤ (m.choose 2) * (n.choose 2) * (log |Ω(r, c)| + log ε⁻¹)
             ≤ (m.choose 2) * (n.choose 2) * (m * n * log 2 + log ε⁻¹)`.
- `theorem_main`: bundled statement of Theorem 2.2.
- `nonvacuity_perm3`: concrete non-vacuity witness on the `3 × 3` binary fixed-margin space of
  permutation matrices (`|Ω| ≥ 2`), instantiating the main theorems jointly.

All results are proved unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2606_22636

open Finset Matrix ProbabilityTheory

/-! ## Logarithmic Cardinality Helpers -/

private lemma log_inv_mul_uniformDist {S : Type*} [Fintype S] [Nonempty S]
    {ε : ℝ} (hε : 0 < ε) :
    Real.log (ε * Finset.univ.inf' Finset.univ_nonempty (uniformDist S))⁻¹ =
      Real.log (Fintype.card S : ℝ) + Real.log ε⁻¹ := by
  rw [inf'_uniformDist, mul_inv, inv_inv, mul_comm]
  have hcard_ne : (Fintype.card S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hε_ne : ε⁻¹ ≠ 0 := inv_ne_zero hε.ne'
  exact Real.log_mul hcard_ne hε_ne

private lemma log_card_add_log_inv_nonneg {S : Type*} [Fintype S] [Nonempty S]
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    0 ≤ Real.log (Fintype.card S : ℝ) + Real.log ε⁻¹ := by
  have h1 : (1 : ℝ) ≤ (Fintype.card S : ℝ) := by exact_mod_cast Fintype.card_pos (α := S)
  have h2 : (1 : ℝ) ≤ ε⁻¹ := (one_le_inv₀ hε).mpr hε1
  exact add_nonneg (Real.log_nonneg h1) (Real.log_nonneg h2)

private lemma log_card_fixedMarginSpace_le {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ)
    [Nonempty (FixedMarginSpace r c)] :
    Real.log (Fintype.card (FixedMarginSpace r c) : ℝ) ≤ (m * n : ℝ) * Real.log 2 := by
  have hpos : (0 : ℝ) < (Fintype.card (FixedMarginSpace r c) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hle : (Fintype.card (FixedMarginSpace r c) : ℝ) ≤ (2 : ℝ) ^ (m * n) := by
    exact_mod_cast card_fixedMarginSpace_le r c
  calc
    Real.log (Fintype.card (FixedMarginSpace r c) : ℝ)
        ≤ Real.log ((2 : ℝ) ^ (m * n)) := Real.log_le_log hpos hle
    _ = ((m * n : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (m * n)
    _ = (m * n : ℝ) * Real.log 2 := by push_cast; rfl

/-! ## Spectral Gap and Mixing Time of the Two-Row Heat-Bath (Curveball) Chain -/

/-- **Two-row heat-bath (Curveball) spectral gap bound**: for every feasible pair of margins
`(r, c)` with `2 ≤ m`, the two-row heat-bath chain has spectral gap at least `(m.choose 2)⁻¹`. -/
theorem spectralGap_heatBathMatrix_ge {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ)
    (hm : 2 ≤ m) [Nonempty (FixedMarginSpace r c)] :
    (m.choose 2 : ℝ)⁻¹ ≤ (heatBathMatrix r c).spectralGap := by
  by_cases hm2 : m = 2
  · subst hm2
    rw [spectralGap_heatBathMatrix_two_rows r c]
    norm_num
  · have hm3 : 3 ≤ m := by omega
    refine spectralGap_heatBathMatrix_of_threeRow r c hm3 fun T X₀ ↦ ?_
    have : Nonempty (FixedMarginSpace (tripleRowMargin r T) (tripleColMargin T X₀)) :=
      ⟨tripleFibreEquiv T X₀ ⟨X₀, rfl⟩⟩
    exact spectralGap_heatBathMatrix_three_rows (tripleRowMargin r T) (tripleColMargin T X₀)

/-- **Mixing time of the two-row heat-bath (Curveball) chain**: for `2 ≤ m`, feasible `(r, c)`,
and `0 < ε ≤ 1`,
`t_mix(ε) ≤ (m.choose 2) * (log |Ω(r, c)| + log ε⁻¹)`. -/
theorem mixingTime_heatBathMatrix_le {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ)
    (hm : 2 ≤ m) [Nonempty (FixedMarginSpace r c)] {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ((heatBathMatrix r c).mixingTime (uniformDist (FixedMarginSpace r c)) ε : ℝ) ≤
      (m.choose 2 : ℝ) *
        (Real.log (Fintype.card (FixedMarginSpace r c) : ℝ) + Real.log ε⁻¹) := by
  have hmix := Matrix.mixingTime_le_relaxationTime_mul_log_inv_mul_of_le_one
    (isStochasticMatrix_heatBathMatrix r c hm)
    (isPrimitive_heatBathMatrix r c hm)
    (isReversibleMeasure_heatBathMatrix r c)
    (isProbDist_uniformDist (FixedMarginSpace r c))
    hε hε1
  rw [log_inv_mul_uniformDist hε, Matrix.relaxationTime_def,
    absSpectralGap_heatBathMatrix_eq_spectralGap r c hm, one_div] at hmix
  have hm_pos : (0 : ℝ) < (m.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm)
  have hgap : (m.choose 2 : ℝ)⁻¹ ≤ (heatBathMatrix r c).spectralGap :=
    spectralGap_heatBathMatrix_ge r c hm
  have hgap_inv : ((heatBathMatrix r c).spectralGap)⁻¹ ≤ (m.choose 2 : ℝ) := by
    have h := inv_anti₀ (inv_pos.mpr hm_pos) hgap
    rwa [inv_inv] at h
  exact hmix.trans (mul_le_mul_of_nonneg_right hgap_inv (log_card_add_log_inv_nonneg hε hε1))

/-- **Explicit mixing-time bound for the two-row heat-bath (Curveball) chain**:
`t_mix(ε) ≤ (m.choose 2) * (m * n * log 2 + log ε⁻¹)`. -/
theorem mixingTime_heatBathMatrix_le_two_pow {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ)
    (hm : 2 ≤ m) [Nonempty (FixedMarginSpace r c)] {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ((heatBathMatrix r c).mixingTime (uniformDist (FixedMarginSpace r c)) ε : ℝ) ≤
      (m.choose 2 : ℝ) * ((m * n : ℝ) * Real.log 2 + Real.log ε⁻¹) := by
  refine (mixingTime_heatBathMatrix_le r c hm hε hε1).trans ?_
  exact mul_le_mul_of_nonneg_left
    (add_le_add (log_card_fixedMarginSpace_le r c) le_rfl) (by positivity)

/-! ## Theorem 2.2 (`thm:main`): Main Spectral Gap and Mixing-Time Bounds -/

/-- **Theorem 2.2 (`thm:main`, spectral gap bound)**: for every feasible pair of margins `(r, c)`
on an `m × n` binary matrix with `2 ≤ m` and `2 ≤ n`, the lazy swap chain satisfies
`γ_sw ≥ (m.choose 2)⁻¹ * (n.choose 2)⁻¹`. -/
theorem spectralGap_lazySwapMatrix_ge {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ)
    (hm : 2 ≤ m) (hn : 2 ≤ n) [Nonempty (FixedMarginSpace r c)] :
    (m.choose 2 : ℝ)⁻¹ * (n.choose 2 : ℝ)⁻¹ ≤ (lazySwapMatrix r c).spectralGap := by
  have h1 := spectralGap_heatBathMatrix_ge r c hm
  have h2 := spectralGap_lazySwapMatrix_ge_heatBath r c hm hn
  have h3 : (n.choose 2 : ℝ)⁻¹ * (m.choose 2 : ℝ)⁻¹ ≤
      (n.choose 2 : ℝ)⁻¹ * (heatBathMatrix r c).spectralGap :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  linarith [h3.trans h2]

/-- **Theorem 2.2 (`thm:main`, first mixing-time bound)**: for every feasible pair of margins
`(r, c)` with `2 ≤ m`, `2 ≤ n`, and `0 < ε ≤ 1`,
`t_mix(ε) ≤ (m.choose 2) * (n.choose 2) * (log |Ω(r, c)| + log ε⁻¹)`. -/
theorem mixingTime_lazySwapMatrix_le {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ)
    (hm : 2 ≤ m) (hn : 2 ≤ n) [Nonempty (FixedMarginSpace r c)]
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ((lazySwapMatrix r c).mixingTime (uniformDist (FixedMarginSpace r c)) ε : ℝ) ≤
      (m.choose 2 : ℝ) * (n.choose 2 : ℝ) *
        (Real.log (Fintype.card (FixedMarginSpace r c) : ℝ) + Real.log ε⁻¹) := by
  have hmix := Matrix.mixingTime_le_relaxationTime_mul_log_inv_mul_of_le_one
    (isStochasticMatrix_lazySwapMatrix r c hm hn)
    (isPrimitive_lazySwapMatrix r c hm hn)
    (isReversibleMeasure_lazySwapMatrix r c)
    (isProbDist_uniformDist (FixedMarginSpace r c))
    hε hε1
  rw [log_inv_mul_uniformDist hε, Matrix.relaxationTime_def,
    absSpectralGap_lazySwapMatrix_eq_spectralGap r c hm hn, one_div] at hmix
  have hm_pos : (0 : ℝ) < (m.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm)
  have hn_pos : (0 : ℝ) < (n.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hn)
  have hprod_pos : (0 : ℝ) < (m.choose 2 : ℝ) * (n.choose 2 : ℝ) := mul_pos hm_pos hn_pos
  have hgap : ((m.choose 2 : ℝ) * (n.choose 2 : ℝ))⁻¹ ≤ (lazySwapMatrix r c).spectralGap := by
    rw [mul_inv]
    exact spectralGap_lazySwapMatrix_ge r c hm hn
  have hgap_inv : ((lazySwapMatrix r c).spectralGap)⁻¹ ≤ (m.choose 2 : ℝ) * (n.choose 2 : ℝ) := by
    have h := inv_anti₀ (inv_pos.mpr hprod_pos) hgap
    rwa [inv_inv] at h
  exact hmix.trans (mul_le_mul_of_nonneg_right hgap_inv (log_card_add_log_inv_nonneg hε hε1))

/-- **Theorem 2.2 (`thm:main`, explicit mixing-time bound)**: for every feasible pair of margins
`(r, c)` with `2 ≤ m`, `2 ≤ n`, and `0 < ε ≤ 1`,
`t_mix(ε) ≤ (m.choose 2) * (n.choose 2) * (m * n * log 2 + log ε⁻¹)`. -/
theorem mixingTime_lazySwapMatrix_le_two_pow {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ)
    (hm : 2 ≤ m) (hn : 2 ≤ n) [Nonempty (FixedMarginSpace r c)]
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ((lazySwapMatrix r c).mixingTime (uniformDist (FixedMarginSpace r c)) ε : ℝ) ≤
      (m.choose 2 : ℝ) * (n.choose 2 : ℝ) * ((m * n : ℝ) * Real.log 2 + Real.log ε⁻¹) := by
  refine (mixingTime_lazySwapMatrix_le r c hm hn hε hε1).trans ?_
  exact mul_le_mul_of_nonneg_left
    (add_le_add (log_card_fixedMarginSpace_le r c) le_rfl) (by positivity)

/-- **Theorem 2.2 (`thm:main`, combined statement)**: for every feasible pair of margins `(r, c)`
on an `m × n` binary matrix with `2 ≤ m` and `2 ≤ n`, the lazy swap chain has spectral gap at
least `(m.choose 2)⁻¹ * (n.choose 2)⁻¹`, and for every `0 < ε ≤ 1` its `ε`-mixing time satisfies
both bounds in Theorem 2.2. -/
theorem theorem_main {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ)
    (hm : 2 ≤ m) (hn : 2 ≤ n) [Nonempty (FixedMarginSpace r c)] :
    (m.choose 2 : ℝ)⁻¹ * (n.choose 2 : ℝ)⁻¹ ≤ (lazySwapMatrix r c).spectralGap ∧
      ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
        ((lazySwapMatrix r c).mixingTime (uniformDist (FixedMarginSpace r c)) ε : ℝ) ≤
            (m.choose 2 : ℝ) * (n.choose 2 : ℝ) *
              (Real.log (Fintype.card (FixedMarginSpace r c) : ℝ) + Real.log ε⁻¹) ∧
          ((lazySwapMatrix r c).mixingTime (uniformDist (FixedMarginSpace r c)) ε : ℝ) ≤
            (m.choose 2 : ℝ) * (n.choose 2 : ℝ) * ((m * n : ℝ) * Real.log 2 + Real.log ε⁻¹) :=
  ⟨spectralGap_lazySwapMatrix_ge r c hm hn,
    fun hε hε1 ↦ ⟨mixingTime_lazySwapMatrix_le r c hm hn hε hε1,
      mixingTime_lazySwapMatrix_le_two_pow r c hm hn hε hε1⟩⟩

/-! ## Non-Vacuity Witness on `3 × 3` Permutation Matrices -/

private def perm3Mat0 : FixedMarginSpace (fun _ : Fin 3 ↦ (1 : ℕ)) (fun _ : Fin 3 ↦ (1 : ℕ)) :=
  ⟨Matrix.of fun i j ↦ decide (i = j),
    fun i ↦ by rw [rowSum_apply]; fin_cases i <;> decide,
    fun j ↦ by rw [colSum_apply]; fin_cases j <;> decide⟩

private def perm3Mat1 : FixedMarginSpace (fun _ : Fin 3 ↦ (1 : ℕ)) (fun _ : Fin 3 ↦ (1 : ℕ)) :=
  ⟨Matrix.of fun i j ↦ decide (i.1 + j.1 = 2),
    fun i ↦ by rw [rowSum_apply]; fin_cases i <;> decide,
    fun j ↦ by rw [colSum_apply]; fin_cases j <;> decide⟩

/-- Non-vacuity witness: on the nontrivial `3 × 3` fixed-margin space of permutation matrices
(`r = c = (1, 1, 1)`, `|Ω(r, c)| ≥ 2`), all hypotheses of Theorem 2.2 and Theorem 5.1 hold
jointly, giving `gap(P_H) ≥ 1 / 3`, `gap(P_sw) ≥ 1 / 9`, and the explicit `ε = 1 / 4`
mixing-time bound. -/
theorem nonvacuity_perm3 :
    let r : Fin 3 → ℕ := fun _ ↦ 1
    let c : Fin 3 → ℕ := fun _ ↦ 1
    Nontrivial (FixedMarginSpace r c) ∧
      (1 / 3 : ℝ) ≤ (heatBathMatrix r c).spectralGap ∧
      (1 / 9 : ℝ) ≤ (lazySwapMatrix r c).spectralGap ∧
      ((lazySwapMatrix r c).mixingTime (uniformDist (FixedMarginSpace r c)) (1 / 4) : ℝ) ≤
        9 * (9 * Real.log 2 + Real.log (4 : ℝ)) := by
  intro r c
  have hne : perm3Mat0 ≠ perm3Mat1 := by
    intro h
    have h00 := congrFun (congrFun (congrArg Subtype.val h) 0) 0
    simp [perm3Mat0, perm3Mat1] at h00
  have hnt : Nontrivial (FixedMarginSpace r c) := ⟨⟨perm3Mat0, perm3Mat1, hne⟩⟩
  have : Nonempty (FixedMarginSpace r c) := ⟨perm3Mat0⟩
  have hH : (1 / 3 : ℝ) ≤ (heatBathMatrix r c).spectralGap := by
    simpa [Nat.choose] using spectralGap_heatBathMatrix_ge r c (by omega)
  have hS : (1 / 9 : ℝ) ≤ (lazySwapMatrix r c).spectralGap := by
    have h := spectralGap_lazySwapMatrix_ge r c (by omega) (by omega)
    have hval : ((Nat.choose 3 2 : ℝ)⁻¹ * (Nat.choose 3 2 : ℝ)⁻¹) = (1 / 9 : ℝ) := by norm_num
    rwa [hval] at h
  have hM : ((lazySwapMatrix r c).mixingTime (uniformDist (FixedMarginSpace r c)) (1 / 4) : ℝ) ≤
      9 * (9 * Real.log 2 + Real.log (4 : ℝ)) := by
    have h := mixingTime_lazySwapMatrix_le_two_pow r c (by omega) (by omega)
      (ε := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
    have hval : (Nat.choose 3 2 : ℝ) * (Nat.choose 3 2 : ℝ) *
        (((3 : ℕ) : ℝ) * ((3 : ℕ) : ℝ) * Real.log 2 + Real.log (1 / 4 : ℝ)⁻¹) =
        9 * (9 * Real.log 2 + Real.log (4 : ℝ)) := by
      norm_num
    rwa [hval] at h
  exact ⟨hnt, hH, hS, hM⟩

end Papers.arxiv_2606_22636

end
