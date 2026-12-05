module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yitzchak Shmalo, "Finite-state
   counterexamples to Ross's second queueing conjecture", arXiv:2609.25084 (v1),
   https://arxiv.org/abs/2609.25084. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_25084.CyclicGenerators

import Mathlib.Analysis.Matrix.Spectrum

/-!
# 128-State Positive-Autocovariance Generator and Reversible CTMC Spectral Covariance

Constructs the 128-state product-plus-refresh generator `positiveCovGenerator` on
`ZMod 64 × ZMod 2` and observable `positiveCovObservable` (`\eqref{eq:positivegenerator}`,
`\eqref{eq:positiveF}`, `\label{lem:positivecov}`), and proves the spectral covariance expansion
`Cov(f(X₀), f(X_t)) = ∑ k, α_k^2 * exp (-γ_k |t|)` for stationary reversible finite-state
continuous-time Markov chains (`\eqref{eq:revcov}`, `\label{cor:reversible}`).

## Main declarations

* `Papers.«arxiv-2609.25084».flipGeneratorTwo`, `Papers.«arxiv-2609.25084».zmodTwoSpin`,
  `Papers.«arxiv-2609.25084».positiveCovGenerator`,
  `Papers.«arxiv-2609.25084».positiveCovObservable`,
  `Papers.«arxiv-2609.25084».uniformProd128`.
* `Papers.«arxiv-2609.25084».isMarkovGenerator_positiveCovGenerator`,
  `Papers.«arxiv-2609.25084».pos_offDiag_positiveCovGenerator`,
  `Papers.«arxiv-2609.25084».isIrreducible_offDiagPart_positiveCovGenerator`,
  `Papers.«arxiv-2609.25084».isProbDist_uniformProd128`,
  `Papers.«arxiv-2609.25084».vecMul_positiveCovGenerator_uniform`,
  `Papers.«arxiv-2609.25084».injective_positiveCovObservable`,
  `Papers.«arxiv-2609.25084».positiveCovObservable_mem_Ioo`,
  `Papers.«arxiv-2609.25084».integral_positiveCovObservable`,
  `Papers.«arxiv-2609.25084».covariance_positiveCovObservable`,
  `Papers.«arxiv-2609.25084».positiveCovObservable_cov_bounds`,
  `Papers.«arxiv-2609.25084».positiveCovObservable_cov_pos`.
* `Papers.«arxiv-2609.25084».exists_spectral_covariance_of_isReversibleMeasure`.

## Source correspondence

`main.tex` (`arXiv:2609.25084v1`):
* Section `\label{sec:positive}` (`\eqref{eq:positivegenerator}`, `\eqref{eq:positiveF}`,
  `\label{lem:positivecov}`, `\eqref{eq:positivecov}`, `\eqref{eq:positivecovbound}`):
  `positiveCovGenerator`, `positiveCovObservable`, `covariance_positiveCovObservable`,
  `positiveCovObservable_cov_bounds`, `positiveCovObservable_cov_pos`.
* Section `\label{sec:variance}` (`\eqref{eq:revcov}`, `\label{cor:reversible}`):
  `exists_spectral_covariance_of_isReversibleMeasure`.

## Formalization notes

None.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix NNReal ENNReal Topology

namespace Papers.arxiv_2609_25084

/-! ### 3. 128-state positive-autocovariance generator (`\label{lem:positivecov}`) -/

section PositiveAutocovariance

/-- Two-state symmetric flip generator `Q_Z` on `ZMod 2` with off-diagonal flip rate `α / 2`. -/
public noncomputable def flipGeneratorTwo (α : ℝ) : Matrix (ZMod 2) (ZMod 2) ℝ :=
  Matrix.of fun z₁ z₂ : ZMod 2 ↦ if z₁ = z₂ then -(α / 2) else α / 2

/-- Spin coordinate `σ(z) ∈ {-1, 1}` on `ZMod 2` (`σ 0 = -1`, `σ 1 = 1`). -/
public def zmodTwoSpin (z : ZMod 2) : ℝ := if z = 0 then -1 else 1

/-- 128-state product-plus-refresh Markov generator
`𝒬 = Q_{64, 1/2048} ⊗ I + I ⊗ Q_Z + ζ (Π_{128} - I)` on `ZMod 64 × ZMod 2`, with
`α = 1 / 10000` and `ζ = 1 / 100000`. -/
public noncomputable def positiveCovGenerator :
    Matrix (ZMod 64 × ZMod 2) (ZMod 64 × ZMod 2) ℝ :=
  Matrix.of fun p q : ZMod 64 × ZMod 2 ↦
    (if p.2 = q.2 then cyclicGenerator 64 (1 / 2048) p.1 q.1 else 0) +
    (if p.1 = q.1 then flipGeneratorTwo (1 / 10000) p.2 q.2 else 0) +
    (1 / 100000 : ℝ) * ((1 / 128 : ℝ) - if p = q then 1 else 0)

/-- 128-state arrival-rate observable
`f_+(j, z) = 3 + σ(z) + cos(2π j.val / 64 + π / 128) = g_{64}(j) + 1 + σ(z)`. -/
public noncomputable def positiveCovObservable (p : ZMod 64 × ZMod 2) : ℝ :=
  cyclicObservable 64 p.1 + 1 + zmodTwoSpin p.2

/-- Uniform probability distribution `π_{128}(p) = 1 / 128` on `ZMod 64 × ZMod 2`. -/
public noncomputable def uniformProd128 : ZMod 64 × ZMod 2 → ℝ := fun _ ↦ 1 / 128

private lemma sum_zmodTwo_real (f : ZMod 2 → ℝ) : ∑ z : ZMod 2, f z = f 0 + f 1 := by
  have h : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [h, Finset.sum_pair (by decide)]

private lemma sum_zmodTwo_complex (f : ZMod 2 → ℂ) : ∑ z : ZMod 2, f z = f 0 + f 1 := by
  have h : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [h, Finset.sum_pair (by decide)]

private lemma zmodTwo_eq_one_of_ne_zero {z : ZMod 2} (hz : z ≠ 0) : z = 1 := by
  have hall : z ∈ ({0, 1} : Finset (ZMod 2)) := by
    rw [← show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide]; exact Finset.mem_univ z
  simp only [Finset.mem_insert, Finset.mem_singleton] at hall
  exact hall.resolve_left hz

private lemma flipGeneratorTwo_row_sum (r : ℝ) (z : ZMod 2) :
    flipGeneratorTwo r z 0 + flipGeneratorTwo r z 1 = 0 := by
  by_cases hz : z = 0
  · subst hz
    simp only [flipGeneratorTwo, Matrix.of_apply, ↓reduceIte,
      ite_eq_right_iff.mpr (fun h : (0 : ZMod 2) = 1 ↦ absurd h (by decide))]
    ring
  · have hz1 : z = 1 := zmodTwo_eq_one_of_ne_zero hz
    subst hz1
    simp only [flipGeneratorTwo, Matrix.of_apply, ↓reduceIte,
      ite_eq_right_iff.mpr (fun h : (1 : ZMod 2) = 0 ↦ absurd h (by decide))]
    ring

private lemma flipGeneratorTwo_col_sum (r : ℝ) (z : ZMod 2) :
    flipGeneratorTwo r 0 z + flipGeneratorTwo r 1 z = 0 := by
  by_cases hz : z = 0
  · subst hz
    simp only [flipGeneratorTwo, Matrix.of_apply, ↓reduceIte,
      ite_eq_right_iff.mpr (fun h : (1 : ZMod 2) = 0 ↦ absurd h (by decide))]
    ring
  · have hz1 : z = 1 := zmodTwo_eq_one_of_ne_zero hz
    subst hz1
    simp only [flipGeneratorTwo, Matrix.of_apply, ↓reduceIte,
      ite_eq_right_iff.mpr (fun h : (0 : ZMod 2) = 1 ↦ absurd h (by decide))]
    ring

private lemma flipGeneratorTwo_mulVec_spin (r : ℝ) (z : ZMod 2) :
    flipGeneratorTwo r z 0 * zmodTwoSpin 0 + flipGeneratorTwo r z 1 * zmodTwoSpin 1 =
      -r * zmodTwoSpin z := by
  have hs0 : zmodTwoSpin 0 = -1 := rfl
  have hs1 : zmodTwoSpin 1 = 1 := by
    simp only [zmodTwoSpin, ite_eq_right_iff.mpr (fun h : (1 : ZMod 2) = 0 ↦ absurd h (by decide))]
  rw [hs0, hs1]
  by_cases hz : z = 0
  · subst hz
    rw [hs0]
    simp only [flipGeneratorTwo, Matrix.of_apply, ↓reduceIte,
      ite_eq_right_iff.mpr (fun h : (0 : ZMod 2) = 1 ↦ absurd h (by decide))]
    ring
  · have hz1 : z = 1 := zmodTwo_eq_one_of_ne_zero hz
    subst hz1
    rw [hs1]
    simp only [flipGeneratorTwo, Matrix.of_apply, ↓reduceIte,
      ite_eq_right_iff.mpr (fun h : (1 : ZMod 2) = 0 ↦ absurd h (by decide))]
    ring

/-- Every off-diagonal transition rate of `positiveCovGenerator` is at least `ζ / 128 > 0`. -/
public theorem pos_offDiag_positiveCovGenerator {p q : ZMod 64 × ZMod 2} (hpq : p ≠ q) :
    0 < positiveCovGenerator p q := by
  have hQ64 := isMarkovGenerator_cyclicGenerator (m := 64) (η := 1 / 2048) (by norm_num)
    (by norm_num)
  simp only [positiveCovGenerator, Matrix.of_apply,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hpq), sub_zero]
  have h1 : 0 ≤ if p.2 = q.2 then cyclicGenerator 64 (1 / 2048) p.1 q.1 else 0 := by
    split_ifs with hz
    · have hj : p.1 ≠ q.1 := fun h1 ↦ hpq (Prod.ext h1 hz)
      exact hQ64.offDiag hj
    · exact le_rfl
  have h2 : 0 ≤ if p.1 = q.1 then flipGeneratorTwo (1 / 10000) p.2 q.2 else 0 := by
    split_ifs with hj
    · have hz : p.2 ≠ q.2 := fun h2 ↦ hpq (Prod.ext hj h2)
      simp only [flipGeneratorTwo, Matrix.of_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hz)]
      norm_num
    · exact le_rfl
  linarith [show (0 : ℝ) < (1 / 100000 : ℝ) * (1 / 128 : ℝ) by norm_num]

/-- `positiveCovGenerator` is a valid Markov generator on `ZMod 64 × ZMod 2`. -/
public theorem isMarkovGenerator_positiveCovGenerator :
    positiveCovGenerator.IsMarkovGenerator := by
  rw [Matrix.isMarkovGenerator_iff, Matrix.isMetzler_iff]
  refine ⟨fun p q hpq ↦ (pos_offDiag_positiveCovGenerator hpq).le, fun p ↦ ?_⟩
  rcases p with ⟨i, z₀⟩
  have hQ64 := isMarkovGenerator_cyclicGenerator (m := 64) (η := 1 / 2048) (by norm_num)
    (by norm_num)
  simp only [positiveCovGenerator, Matrix.of_apply]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hs1 : ∑ j : ZMod 64, ∑ z : ZMod 2,
      (if z₀ = z then cyclicGenerator 64 (1 / 2048) i j else 0) = 0 := by
    rw [Finset.sum_comm]
    have hinner (z : ZMod 2) : ∑ j : ZMod 64,
        (if z₀ = z then cyclicGenerator 64 (1 / 2048) i j else 0) = 0 := by
      by_cases hz : z₀ = z
      · simp only [hz, ↓reduceIte]
        exact hQ64.row_sum i
      · simp [hz]
    simp_rw [hinner, Finset.sum_const_zero]
  have hs2 : ∑ j : ZMod 64, ∑ z : ZMod 2,
      (if i = j then flipGeneratorTwo (1 / 10000) z₀ z else 0) = 0 := by
    have hinner (j : ZMod 64) : ∑ z : ZMod 2,
        (if i = j then flipGeneratorTwo (1 / 10000) z₀ z else 0) = 0 := by
      by_cases hj : i = j
      · simp only [hj, ↓reduceIte, sum_zmodTwo_real]
        exact flipGeneratorTwo_row_sum (1 / 10000) z₀
      · simp [hj]
    simp_rw [hinner, Finset.sum_const_zero]
  have hs3 : ∑ q : ZMod 64 × ZMod 2,
      (1 / 100000 : ℝ) * ((1 / 128 : ℝ) - if (i, z₀) = q then 1 else 0) = 0 := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, ZMod.card, ZMod.card, nsmul_eq_mul,
      Finset.sum_ite_eq Finset.univ (i, z₀) (fun _ ↦ (1 : ℝ)),
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ _) h]
    norm_num
  rw [hs1, hs2, hs3, add_zero, add_zero]

/-- Off-diagonal irreducibility of `positiveCovGenerator`. -/
public theorem isIrreducible_offDiagPart_positiveCovGenerator :
    positiveCovGenerator.offDiagPart.IsIrreducible :=
  isIrreducible_offDiagPart_of_pos_offDiag isMarkovGenerator_positiveCovGenerator
    fun _ _ hpq ↦ pos_offDiag_positiveCovGenerator hpq

/-- `uniformProd128` is a probability distribution on `ZMod 64 × ZMod 2`. -/
public theorem isProbDist_uniformProd128 : IsProbDist uniformProd128 := by
  refine ⟨fun _ ↦ by unfold uniformProd128; norm_num, ?_⟩
  simp [uniformProd128, Fintype.card_prod, ZMod.card]

/-- `uniformProd128` is stationary for `positiveCovGenerator`. -/
public theorem vecMul_positiveCovGenerator_uniform :
    uniformProd128 ᵥ* positiveCovGenerator = 0 := by
  have hunif64 := vecMul_cyclicGenerator_uniform (m := 64) (by norm_num) (1 / 2048)
  ext ⟨i₀, z₀⟩
  simp only [Matrix.vecMul, dotProduct, uniformProd128, positiveCovGenerator, Matrix.of_apply,
    Pi.zero_apply]
  rw [← Finset.mul_sum, mul_eq_zero]
  right
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hs1 : ∑ j : ZMod 64, ∑ z : ZMod 2,
      (if z = z₀ then cyclicGenerator 64 (1 / 2048) j i₀ else 0) = 0 := by
    rw [Finset.sum_comm]
    have hinner (z : ZMod 2) : ∑ j : ZMod 64,
        (if z = z₀ then cyclicGenerator 64 (1 / 2048) j i₀ else 0) = 0 := by
      by_cases hz : z = z₀
      · simp only [hz, ↓reduceIte]
        have hcol := congrFun hunif64 i₀
        simp only [Matrix.vecMul, dotProduct, uniformZMod_apply, Pi.zero_apply] at hcol
        have h64 : ((64 : ℕ) : ℝ)⁻¹ ≠ 0 := by norm_num
        exact mul_left_cancel₀ h64 (by rw [Finset.mul_sum]; simpa using hcol)
      · simp [hz]
    simp_rw [hinner, Finset.sum_const_zero]
  have hs2 : ∑ j : ZMod 64, ∑ z : ZMod 2,
      (if j = i₀ then flipGeneratorTwo (1 / 10000) z z₀ else 0) = 0 := by
    have hinner (j : ZMod 64) : ∑ z : ZMod 2,
        (if j = i₀ then flipGeneratorTwo (1 / 10000) z z₀ else 0) = 0 := by
      by_cases hj : j = i₀
      · simp only [hj, ↓reduceIte, sum_zmodTwo_real]
        exact flipGeneratorTwo_col_sum (1 / 10000) z₀
      · simp [hj]
    simp_rw [hinner, Finset.sum_const_zero]
  have hs3 : ∑ p : ZMod 64 × ZMod 2,
      (1 / 100000 : ℝ) * ((1 / 128 : ℝ) - if p = (i₀, z₀) then 1 else 0) = 0 := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, ZMod.card, ZMod.card, nsmul_eq_mul,
      Finset.sum_ite_eq' Finset.univ (i₀, z₀) (fun _ ↦ (1 : ℝ)),
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ _) h]
    norm_num
  rw [hs1, hs2, hs3, add_zero, add_zero]

private lemma zmodTwoSpin_cases (z : ZMod 2) : zmodTwoSpin z = -1 ∨ zmodTwoSpin z = 1 := by
  by_cases h : z = 0
  · left; simp [zmodTwoSpin, h]
  · right; simp [zmodTwoSpin, h]

private lemma zmodTwoSpin_injective : Function.Injective zmodTwoSpin := by
  intro a b hab
  by_cases ha : a = 0 <;> by_cases hb : b = 0
  · exact ha.trans hb.symm
  · simp [zmodTwoSpin, ha, hb] at hab; norm_num at hab
  · simp [zmodTwoSpin, ha, hb] at hab; norm_num at hab
  · have ha1 : a = 1 := by
      have hall : a ∈ ({0, 1} : Finset (ZMod 2)) := by
        rw [← show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide]; exact Finset.mem_univ a
      simp only [Finset.mem_insert, Finset.mem_singleton] at hall
      exact hall.resolve_left ha
    have hb1 : b = 1 := by
      have hall : b ∈ ({0, 1} : Finset (ZMod 2)) := by
        rw [← show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide]; exact Finset.mem_univ b
      simp only [Finset.mem_insert, Finset.mem_singleton] at hall
      exact hall.resolve_left hb
    exact ha1.trans hb1.symm

/-- Injectivity of `positiveCovObservable` on the 128-state space `ZMod 64 × ZMod 2`. -/
public theorem injective_positiveCovObservable : Function.Injective positiveCovObservable := by
  intro ⟨j₁, z₁⟩ ⟨j₂, z₂⟩ h
  have hb1 := cyclicObservable_mem_Ioo (m := 64) (by norm_num) j₁
  have hb2 := cyclicObservable_mem_Ioo (m := 64) (by norm_num) j₂
  simp only [positiveCovObservable, Set.mem_Ioo] at h hb1 hb2
  have hz : z₁ = z₂ := by
    rcases zmodTwoSpin_cases z₁ with h1 | h1 <;> rcases zmodTwoSpin_cases z₂ with h2 | h2
    · exact zmodTwoSpin_injective (h1.trans h2.symm)
    · exfalso; linarith [hb1.1, hb2.2]
    · exfalso; linarith [hb1.2, hb2.1]
    · exact zmodTwoSpin_injective (h1.trans h2.symm)
  subst hz
  exact Prod.ext (injective_cyclicObservable (by norm_num) (by linarith)) rfl

/-- Strict range bounds `1 < positiveCovObservable p < 5` on `ZMod 64 × ZMod 2`. -/
public theorem positiveCovObservable_mem_Ioo (p : ZMod 64 × ZMod 2) :
    positiveCovObservable p ∈ Set.Ioo 1 5 := by
  rcases p with ⟨j, z⟩
  have hb := cyclicObservable_mem_Ioo (m := 64) (by norm_num) j
  simp only [positiveCovObservable, Set.mem_Ioo] at hb ⊢
  rcases zmodTwoSpin_cases z with hz | hz <;> constructor <;> linarith [hb.1, hb.2]

private lemma sum_zmodTwoSpin : ∑ z : ZMod 2, zmodTwoSpin z = 0 := by
  rw [sum_zmodTwo_real]
  have hs0 : zmodTwoSpin 0 = -1 := rfl
  have hs1 : zmodTwoSpin 1 = 1 := by
    simp only [zmodTwoSpin, ite_eq_right_iff.mpr (fun h : (1 : ZMod 2) = 0 ↦ absurd h (by decide))]
  rw [hs0, hs1]; ring

private lemma sum_zmodTwoSpin_sq : ∑ z : ZMod 2, (zmodTwoSpin z) ^ 2 = 2 := by
  rw [sum_zmodTwo_real]
  have hs0 : zmodTwoSpin 0 = -1 := rfl
  have hs1 : zmodTwoSpin 1 = 1 := by
    simp only [zmodTwoSpin, ite_eq_right_iff.mpr (fun h : (1 : ZMod 2) = 0 ↦ absurd h (by decide))]
  rw [hs0, hs1]; norm_num

private lemma positiveCovGenerator_mulVec_spin :
    positiveCovGenerator *ᵥ (fun p : ZMod 64 × ZMod 2 ↦ zmodTwoSpin p.2) =
      (-(1 / 10000 + 1 / 100000 : ℝ)) • (fun p : ZMod 64 × ZMod 2 ↦ zmodTwoSpin p.2) := by
  ext ⟨j, z⟩
  simp only [Matrix.mulVec, dotProduct, positiveCovGenerator, Matrix.of_apply, Pi.smul_apply,
    smul_eq_mul]
  simp_rw [add_mul]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hs1 : ∑ j' : ZMod 64, ∑ z' : ZMod 2,
      (if z = z' then cyclicGenerator 64 (1 / 2048) j j' else 0) * zmodTwoSpin z' = 0 := by
    rw [Finset.sum_comm]
    have hinner (z' : ZMod 2) : ∑ j' : ZMod 64,
        (if z = z' then cyclicGenerator 64 (1 / 2048) j j' else 0) * zmodTwoSpin z' = 0 := by
      by_cases hz : z = z'
      · simp only [hz, ↓reduceIte, ← Finset.sum_mul]
        have hQ := isMarkovGenerator_cyclicGenerator (m := 64) (η := 1 / 2048) (by norm_num)
          (by norm_num)
        rw [hQ.row_sum j, zero_mul]
      · simp [hz]
    simp_rw [hinner, Finset.sum_const_zero]
  have hs2 : ∑ j' : ZMod 64, ∑ z' : ZMod 2,
      (if j = j' then flipGeneratorTwo (1 / 10000) z z' else 0) * zmodTwoSpin z' =
      -(1 / 10000 : ℝ) * zmodTwoSpin z := by
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte, sum_zmodTwo_real]
      exact flipGeneratorTwo_mulVec_spin (1 / 10000) z
    · intro j' _ hj'; simp [Ne.symm hj']
    · intro h; exact absurd (Finset.mem_univ _) h
  have hs3 : ∑ p : ZMod 64 × ZMod 2,
      (1 / 100000 : ℝ) * ((1 / 128 : ℝ) - if (j, z) = p then 1 else 0) *
        zmodTwoSpin p.2 = -(1 / 100000 : ℝ) * zmodTwoSpin z := by
    have hrew : ∀ p : ZMod 64 × ZMod 2,
        (1 / 100000 : ℝ) * ((1 / 128 : ℝ) - if (j, z) = p then 1 else 0) * zmodTwoSpin p.2 =
        (1 / 100000 : ℝ) * (1 / 128 : ℝ) * zmodTwoSpin p.2 -
          (1 / 100000 : ℝ) * (if (j, z) = p then zmodTwoSpin p.2 else 0) := fun p ↦ by
      split_ifs <;> ring
    simp_rw [hrew]
    rw [Finset.sum_sub_distrib]
    have hfirst : ∑ p : ZMod 64 × ZMod 2,
        (1 / 100000 : ℝ) * (1 / 128 : ℝ) * zmodTwoSpin p.2 = 0 := by
      calc ∑ p : ZMod 64 × ZMod 2, (1 / 100000 : ℝ) * (1 / 128 : ℝ) * zmodTwoSpin p.2
          = (1 / 100000 : ℝ) * (1 / 128 : ℝ) * ∑ p : ZMod 64 × ZMod 2, zmodTwoSpin p.2 := by
              rw [Finset.mul_sum]
        _ = 0 := by rw [Fintype.sum_prod_type]; simp [sum_zmodTwoSpin]
    rw [hfirst, zero_sub, ← Finset.mul_sum, Finset.sum_eq_single (j, z)]
    · simp
    · intro p _ hp; simp [Ne.symm hp]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hs1, hs2, hs3]
  ring

private lemma positiveCovGenerator_mulVec_cyclicChar :
    positiveCovGenerator.map Complex.ofReal *ᵥ
        (fun p : ZMod 64 × ZMod 2 ↦ cyclicChar 64 p.1) =
      (((-(cyclicDamping 64 (1 / 2048) + 1 / 100000) : ℝ) : ℂ) + Complex.I) •
        (fun p : ZMod 64 × ZMod 2 ↦ cyclicChar 64 p.1) := by
  ext ⟨j, z⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul]
  have hterm (p : ZMod 64 × ZMod 2) :
      ((positiveCovGenerator (j, z) p : ℝ) : ℂ) * cyclicChar 64 p.1 =
      (if z = p.2 then ((cyclicGenerator 64 (1 / 2048) j p.1 : ℝ) : ℂ) else 0) *
        cyclicChar 64 p.1 +
      (if j = p.1 then ((flipGeneratorTwo (1 / 10000) z p.2 : ℝ) : ℂ) else 0) *
        cyclicChar 64 p.1 +
      (1 / 100000 : ℂ) * ((1 / 128 : ℂ) - if (j, z) = p then 1 else 0) * cyclicChar 64 p.1 := by
    simp only [positiveCovGenerator, Matrix.of_apply]
    split_ifs <;> push_cast <;> ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hs1 : ∑ j' : ZMod 64, ∑ z' : ZMod 2,
      (if z = z' then ((cyclicGenerator 64 (1 / 2048) j j' : ℝ) : ℂ) else 0) *
        cyclicChar 64 j' =
      (((-(cyclicDamping 64 (1 / 2048) : ℝ) : ℂ) + Complex.I) * cyclicChar 64 j) := by
    rw [Finset.sum_comm, Finset.sum_eq_single z]
    · simp only [↓reduceIte]
      simpa [Matrix.mulVec, dotProduct] using
        congrFun (cyclicGenerator_mulVec_cyclicChar (m := 64) (by norm_num) (1 / 2048)) j
    · intro z' _ hz'; simp [Ne.symm hz']
    · intro h; exact absurd (Finset.mem_univ _) h
  have hs2 : ∑ j' : ZMod 64, ∑ z' : ZMod 2,
      (if j = j' then ((flipGeneratorTwo (1 / 10000) z z' : ℝ) : ℂ) else 0) *
        cyclicChar 64 j' = 0 := by
    have hinner (j' : ZMod 64) : ∑ z' : ZMod 2,
        (if j = j' then ((flipGeneratorTwo (1 / 10000) z z' : ℝ) : ℂ) else 0) *
          cyclicChar 64 j' = 0 := by
      by_cases hj : j = j'
      · simp only [hj, ↓reduceIte, ← Finset.sum_mul, sum_zmodTwo_complex]
        have hrow : (((flipGeneratorTwo (1 / 10000) z 0 : ℝ) : ℂ) +
            ((flipGeneratorTwo (1 / 10000) z 1 : ℝ) : ℂ)) = 0 := by
          exact_mod_cast flipGeneratorTwo_row_sum (1 / 10000) z
        rw [hrow, zero_mul]
      · simp [hj]
    simp_rw [hinner, Finset.sum_const_zero]
  have hs3 : ∑ p : ZMod 64 × ZMod 2,
      (1 / 100000 : ℂ) * ((1 / 128 : ℂ) - if (j, z) = p then 1 else 0) *
        cyclicChar 64 p.1 = -(1 / 100000 : ℂ) * cyclicChar 64 j := by
    have hrew : ∀ p : ZMod 64 × ZMod 2,
        (1 / 100000 : ℂ) * ((1 / 128 : ℂ) - if (j, z) = p then 1 else 0) * cyclicChar 64 p.1 =
        (1 / 100000 : ℂ) * (1 / 128 : ℂ) * cyclicChar 64 p.1 -
          (1 / 100000 : ℂ) * (if (j, z) = p then cyclicChar 64 p.1 else 0) := fun p ↦ by
      split_ifs <;> ring
    simp_rw [hrew]
    rw [Finset.sum_sub_distrib]
    have hfirst : ∑ p : ZMod 64 × ZMod 2,
        (1 / 100000 : ℂ) * (1 / 128 : ℂ) * cyclicChar 64 p.1 = 0 := by
      calc ∑ p : ZMod 64 × ZMod 2, (1 / 100000 : ℂ) * (1 / 128 : ℂ) * cyclicChar 64 p.1
          = (1 / 100000 : ℂ) * (1 / 128 : ℂ) * ∑ p : ZMod 64 × ZMod 2, cyclicChar 64 p.1 := by
              rw [Finset.mul_sum]
        _ = 0 := by
              rw [Fintype.sum_prod_type]
              dsimp only
              rw [Finset.sum_comm, sum_cyclicChar_eq_zero (m := 64) (by norm_num)]
              simp
    rw [hfirst, zero_sub, ← Finset.mul_sum, Finset.sum_eq_single (j, z)]
    · simp
    · intro p _ hp; simp [Ne.symm hp]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hs1, hs2, hs3]
  push_cast
  ring

private lemma mulVec_exp_smul_real_eigenvector {S : Type*} [Fintype S] [DecidableEq S]
    {Q : Matrix S S ℝ} (v : S → ℝ) (μ : ℝ) (hv : Q *ᵥ v = μ • v) (t : ℝ) :
    NormedSpace.exp (t • Q) *ᵥ v = Real.exp (t * μ) • v := by
  have hc : Q.map Complex.ofReal *ᵥ (fun s ↦ (v s : ℂ)) = (μ : ℂ) • (fun s ↦ (v s : ℂ)) := by
    ext s
    have hs := congrArg Complex.ofReal (congrFun hv s)
    simpa [Matrix.mulVec, dotProduct] using hs
  have hr := congrFun (mulVec_exp_smul_re_eigenvector (fun s ↦ (v s : ℂ)) (μ : ℂ) hc t)
  ext s
  have hrs := hr s
  rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, Complex.re_ofReal_mul] at hrs
  simpa using hrs

private noncomputable def dampedChar64 (s : ℝ) (j : ZMod 64) : ℝ :=
  (Complex.exp ((s : ℂ) *
    (((-(cyclicDamping 64 (1 / 2048) + 1 / 100000) : ℝ) : ℂ) + Complex.I)) *
    cyclicChar 64 j).re

/-- Stationary expectation `𝔼[F_+(t)] = 3` for the 128-state process. -/
public theorem integral_positiveCovObservable (t : ℝ) :
    ∫ ω, positiveCovObservable (ctmcProcess t ω) ∂(ctmcPathMeasure positiveCovGenerator
      uniformProd128) = 3 := by
  rw [integral_ctmcProcess isMarkovGenerator_positiveCovGenerator isProbDist_uniformProd128
    vecMul_positiveCovGenerator_uniform]
  rw [Fintype.sum_prod_type]
  have hdecomp : ∀ j : ZMod 64, ∀ z : ZMod 2,
      uniformProd128 (j, z) * positiveCovObservable (j, z) =
        3 * (1 / 128 : ℝ) + ((1 / 128 : ℝ) * (cyclicObservable 64 j - 2) +
          (1 / 128 : ℝ) * zmodTwoSpin z) := fun j z ↦ by
    simp only [uniformProd128, positiveCovObservable]; ring
  simp_rw [hdecomp, Finset.sum_add_distrib]
  have hs1 : ∑ _ : ZMod 64, ∑ _ : ZMod 2, (3 * (1 / 128 : ℝ)) = 3 := by
    simp [ZMod.card]; norm_num
  have hs2 : ∑ j : ZMod 64, ∑ _ : ZMod 2, (1 / 128 : ℝ) * (cyclicObservable 64 j - 2) = 0 := by
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, sum_cyclicObservable_sub_two (m := 64) (by norm_num)]
  have hs3 : ∑ _ : ZMod 64, ∑ z : ZMod 2, (1 / 128 : ℝ) * zmodTwoSpin z = 0 := by
    simp [← Finset.mul_sum, sum_zmodTwoSpin]
  rw [hs1, hs2, hs3, add_zero, add_zero]

/-- Exact autocovariance (`\eqref{eq:positivecov}`, `\label{lem:positivecov}`) of the 128-state
process for all `t ∈ ℝ`:
`Cov(F_+(0), F_+(t)) = exp (-11|t|/100000) + (1/2) exp (-(d_* + 1/100000) |t|) cos t`. -/
public theorem covariance_positiveCovObservable (t : ℝ) :
    cov[fun ω ↦ positiveCovObservable (ctmcProcess 0 ω),
        fun ω ↦ positiveCovObservable (ctmcProcess t ω);
        ctmcPathMeasure positiveCovGenerator uniformProd128] =
      Real.exp (-(1 / 10000 + 1 / 100000 : ℝ) * |t|) +
        (1 / 2 : ℝ) * Real.exp (-(cyclicDamping 64 (1 / 2048) + 1 / 100000) * |t|) *
          Real.cos t := by
  have hQ := isMarkovGenerator_positiveCovGenerator
  have hπ_prob := isProbDist_uniformProd128
  have hπ := vecMul_positiveCovGenerator_uniform
  have hnonneg (s : ℝ) (hs : 0 ≤ s) :
      cov[fun ω ↦ positiveCovObservable (ctmcProcess 0 ω),
          fun ω ↦ positiveCovObservable (ctmcProcess s ω);
          ctmcPathMeasure positiveCovGenerator uniformProd128] =
        Real.exp (-(1 / 10000 + 1 / 100000 : ℝ) * s) +
          (1 / 2 : ℝ) * Real.exp (-(cyclicDamping 64 (1 / 2048) + 1 / 100000) * s) *
            Real.cos s := by
    rw [covariance_ctmcProcess hQ hπ_prob hπ _ _ hs]
    have hmean : ∑ p : ZMod 64 × ZMod 2, uniformProd128 p * positiveCovObservable p = 3 := by
      have h := integral_positiveCovObservable 0
      rwa [integral_ctmcProcess hQ hπ_prob hπ] at h
    rw [hmean]
    have hspin_exp := congrFun (mulVec_exp_smul_real_eigenvector
      (fun p : ZMod 64 × ZMod 2 ↦ zmodTwoSpin p.2) (-(1 / 10000 + 1 / 100000 : ℝ))
      positiveCovGenerator_mulVec_spin s)
    have hchar_exp := congrFun (mulVec_exp_smul_re_eigenvector
      (fun p : ZMod 64 × ZMod 2 ↦ cyclicChar 64 p.1)
      (((-(cyclicDamping 64 (1 / 2048) + 1 / 100000) : ℝ) : ℂ) + Complex.I)
      positiveCovGenerator_mulVec_cyclicChar s)
    have hrow (p : ZMod 64 × ZMod 2) :
        ∑ q : ZMod 64 × ZMod 2,
            NormedSpace.exp (s • positiveCovGenerator) p q * positiveCovObservable q =
          3 + Real.exp (-(1 / 10000 + 1 / 100000 : ℝ) * s) * zmodTwoSpin p.2 +
            dampedChar64 s p.1 := by
      have hsto := Matrix.isStochasticMatrix_exp_smul hQ hs
      have hsplit : ∀ q : ZMod 64 × ZMod 2,
          NormedSpace.exp (s • positiveCovGenerator) p q * positiveCovObservable q =
            3 * NormedSpace.exp (s • positiveCovGenerator) p q +
              NormedSpace.exp (s • positiveCovGenerator) p q * zmodTwoSpin q.2 +
              NormedSpace.exp (s • positiveCovGenerator) p q * (cyclicObservable 64 q.1 - 2) :=
        fun q ↦ by simp only [positiveCovObservable]; ring
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsto.row_sum p, mul_one]
      have hs_sp : ∑ q : ZMod 64 × ZMod 2,
          NormedSpace.exp (s • positiveCovGenerator) p q * zmodTwoSpin q.2 =
          Real.exp (-(1 / 10000 + 1 / 100000 : ℝ) * s) * zmodTwoSpin p.2 := by
        have hsp := hspin_exp p
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
          mul_comm s (-(1 / 10000 + 1 / 100000 : ℝ))] at hsp
        linarith
      have hs_ch : ∑ q : ZMod 64 × ZMod 2,
          NormedSpace.exp (s • positiveCovGenerator) p q * (cyclicObservable 64 q.1 - 2) =
          dampedChar64 s p.1 := by
        simpa [Matrix.mulVec, dotProduct, cyclicChar_re, dampedChar64] using hchar_exp p
      rw [hs_sp, hs_ch]
    have hdbl : ∑ p : ZMod 64 × ZMod 2, ∑ q : ZMod 64 × ZMod 2,
        uniformProd128 p * positiveCovObservable p *
          NormedSpace.exp (s • positiveCovGenerator) p q * positiveCovObservable q =
        ∑ p : ZMod 64 × ZMod 2, uniformProd128 p * positiveCovObservable p *
          (∑ q : ZMod 64 × ZMod 2,
            NormedSpace.exp (s • positiveCovGenerator) p q * positiveCovObservable q) := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ by ring
    rw [hdbl]
    simp_rw [hrow]
    let E₁ := Real.exp (-(1 / 10000 + 1 / 100000 : ℝ) * s)
    have hsplit_p : ∀ p : ZMod 64 × ZMod 2,
        uniformProd128 p * positiveCovObservable p *
            (3 + E₁ * zmodTwoSpin p.2 + dampedChar64 s p.1) =
          3 * (uniformProd128 p * positiveCovObservable p) +
          (1 / 128 : ℝ) * (3 * E₁ * zmodTwoSpin p.2 + 3 * dampedChar64 s p.1 +
            E₁ * (zmodTwoSpin p.2 * (cyclicObservable 64 p.1 - 2)) +
            zmodTwoSpin p.2 * dampedChar64 s p.1) +
          (1 / 128 : ℝ) * E₁ * (zmodTwoSpin p.2) ^ 2 +
          (1 / 128 : ℝ) * ((cyclicObservable 64 p.1 - 2) * dampedChar64 s p.1) := fun p ↦ by
      simp only [uniformProd128, positiveCovObservable]; ring
    have hsum_p : ∑ p : ZMod 64 × ZMod 2,
        uniformProd128 p * positiveCovObservable p *
          (3 + E₁ * zmodTwoSpin p.2 + dampedChar64 s p.1) =
        ∑ p : ZMod 64 × ZMod 2,
          (3 * (uniformProd128 p * positiveCovObservable p) +
          (1 / 128 : ℝ) * (3 * E₁ * zmodTwoSpin p.2 + 3 * dampedChar64 s p.1 +
            E₁ * (zmodTwoSpin p.2 * (cyclicObservable 64 p.1 - 2)) +
            zmodTwoSpin p.2 * dampedChar64 s p.1) +
          (1 / 128 : ℝ) * E₁ * (zmodTwoSpin p.2) ^ 2 +
          (1 / 128 : ℝ) * ((cyclicObservable 64 p.1 - 2) * dampedChar64 s p.1)) :=
      Finset.sum_congr rfl fun p _ ↦ hsplit_p p
    rw [hsum_p]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, hmean, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    have hφ_sum : ∑ j : ZMod 64, dampedChar64 s j = 0 := by
      have hs0 : ∑ j : ZMod 64, Complex.exp ((s : ℂ) *
          (((-(cyclicDamping 64 (1 / 2048) + 1 / 100000) : ℝ) : ℂ) + Complex.I)) *
          cyclicChar 64 j = 0 := by
        rw [← Finset.mul_sum, sum_cyclicChar_eq_zero (m := 64) (by norm_num), mul_zero]
      have hre0 := congrArg Complex.re hs0
      rwa [Complex.re_sum, Complex.zero_re] at hre0
    have hzero_cross : ∑ p : ZMod 64 × ZMod 2,
        (3 * E₁ * zmodTwoSpin p.2 + 3 * dampedChar64 s p.1 +
          E₁ * (zmodTwoSpin p.2 * (cyclicObservable 64 p.1 - 2)) +
          zmodTwoSpin p.2 * dampedChar64 s p.1) = 0 := by
      rw [Fintype.sum_prod_type]
      simp_rw [Finset.sum_add_distrib]
      have ha : ∑ _ : ZMod 64, ∑ z : ZMod 2, 3 * E₁ * zmodTwoSpin z = 0 := by
        simp [← Finset.mul_sum, sum_zmodTwoSpin]
      have hb : ∑ j : ZMod 64, ∑ _ : ZMod 2, 3 * dampedChar64 s j = 0 := by
        rw [Finset.sum_comm]; simp [← Finset.mul_sum, hφ_sum]
      have hc : ∑ j : ZMod 64, ∑ z : ZMod 2,
          E₁ * (zmodTwoSpin z * (cyclicObservable 64 j - 2)) = 0 := by
        have hrew : ∀ j : ZMod 64, ∀ z : ZMod 2,
            E₁ * (zmodTwoSpin z * (cyclicObservable 64 j - 2)) =
              E₁ * (cyclicObservable 64 j - 2) * zmodTwoSpin z := fun j z ↦ by ring
        simp_rw [hrew]
        simp [← Finset.mul_sum, sum_zmodTwoSpin]
      have hd : ∑ j : ZMod 64, ∑ z : ZMod 2, zmodTwoSpin z * dampedChar64 s j = 0 := by
        simp [← Finset.sum_mul, sum_zmodTwoSpin]
      rw [ha, hb, hc, hd, add_zero, add_zero, add_zero]
    have hsq_spin : ∑ p : ZMod 64 × ZMod 2, (zmodTwoSpin p.2) ^ 2 = 128 := by
      rw [Fintype.sum_prod_type]
      simp [sum_zmodTwoSpin_sq, ZMod.card]; norm_num
    have hquad_φ : ∑ p : ZMod 64 × ZMod 2, (cyclicObservable 64 p.1 - 2) * dampedChar64 s p.1 =
        64 * Real.exp (-(cyclicDamping 64 (1 / 2048) + 1 / 100000) * s) * Real.cos s := by
      rw [Fintype.sum_prod_type]
      have hdamp : cyclicDamping 64 (1 / 2048) = (1 / 2048 : ℝ) + cyclicDamping 64 0 := by
        simp only [cyclicDamping_apply, add_zero]; ring
      set d₀ : ℝ := cyclicDamping 64 0
      have hfactor (j : ZMod 64) : dampedChar64 s j =
          Real.exp (-(1 / 2048 + 1 / 100000 : ℝ) * s) *
            (Complex.exp ((s : ℂ) * (((-d₀ : ℝ) : ℂ) + Complex.I)) *
              cyclicChar 64 j).re := by
        have hce : Complex.exp ((s : ℂ) *
            (((-(cyclicDamping 64 (1 / 2048) + 1 / 100000) : ℝ) : ℂ) + Complex.I)) =
            ((Real.exp (-(1 / 2048 + 1 / 100000 : ℝ) * s) : ℝ) : ℂ) *
              Complex.exp ((s : ℂ) * (((-d₀ : ℝ) : ℂ) + Complex.I)) := by
          rw [hdamp, Complex.ofReal_exp, ← Complex.exp_add]
          exact congrArg Complex.exp (by push_cast; ring)
        dsimp only [dampedChar64]
        rw [hce, mul_assoc, Complex.re_ofReal_mul]
      simp_rw [hfactor]
      have hinner (j : ZMod 64) : ∑ _ : ZMod 2,
          (cyclicObservable 64 j - 2) * (Real.exp (-(1 / 2048 + 1 / 100000 : ℝ) * s) *
            (Complex.exp ((s : ℂ) * (((-d₀ : ℝ) : ℂ) + Complex.I)) *
              cyclicChar 64 j).re) =
          2 * Real.exp (-(1 / 2048 + 1 / 100000 : ℝ) * s) *
            ((cyclicObservable 64 j - 2) *
              (Complex.exp ((s : ℂ) * (((-d₀ : ℝ) : ℂ) + Complex.I)) *
                cyclicChar 64 j).re) := by
        simp [ZMod.card]; ring
      have hsum_in : ∑ j : ZMod 64, ∑ _ : ZMod 2,
          (cyclicObservable 64 j - 2) * (Real.exp (-(1 / 2048 + 1 / 100000 : ℝ) * s) *
            (Complex.exp ((s : ℂ) * (((-d₀ : ℝ) : ℂ) + Complex.I)) *
              cyclicChar 64 j).re) =
          ∑ j : ZMod 64, 2 * Real.exp (-(1 / 2048 + 1 / 100000 : ℝ) * s) *
            ((cyclicObservable 64 j - 2) *
              (Complex.exp ((s : ℂ) * (((-d₀ : ℝ) : ℂ) + Complex.I)) *
                cyclicChar 64 j).re) :=
        Finset.sum_congr rfl fun j _ ↦ hinner j
      have hm64 : 3 ≤ (64 : ℕ) := by norm_num
      have : NeZero (64 : ℕ) := ⟨by decide⟩
      have h64_half : ((64 : ℕ) : ℝ) / 2 = 32 := by norm_num
      have hsum64 : ∑ j : ZMod 64, (cyclicObservable 64 j - 2) *
          (Complex.exp ((s : ℂ) * (((-d₀ : ℝ) : ℂ) + Complex.I)) * cyclicChar 64 j).re =
          32 * Real.exp (-d₀ * s) * Real.cos s := by
        simpa only [d₀, h64_half] using sum_cyclicObservable_mul_exp_re hm64 s
      rw [hsum_in, ← Finset.mul_sum, hsum64]
      have hexp_comb : Real.exp (-d₀ * s) *
          Real.exp (-(1 / 2048 + 1 / 100000 : ℝ) * s) =
          Real.exp (-(cyclicDamping 64 (1 / 2048) + 1 / 100000) * s) := by
        rw [hdamp, ← Real.exp_add]
        exact congrArg Real.exp (by ring)
      calc 2 * Real.exp (-(1 / 2048 + 1 / 100000 : ℝ) * s) *
            (32 * Real.exp (-d₀ * s) * Real.cos s)
          = 64 * (Real.exp (-d₀ * s) *
              Real.exp (-(1 / 2048 + 1 / 100000 : ℝ) * s)) * Real.cos s := by ring
        _ = 64 * Real.exp (-(cyclicDamping 64 (1 / 2048) + 1 / 100000) * s) * Real.cos s := by
            rw [hexp_comb]
    rw [hzero_cross, mul_zero, add_zero, hsq_spin, hquad_φ]
    dsimp only [E₁]; ring
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]; exact hnonneg t ht
  · have _ := isProbabilityMeasure_ctmcPathMeasure hQ hπ_prob hπ
    have hstat := isStationaryProcess_ctmcProcess hQ hπ_prob hπ positiveCovObservable
    have hmem (s : ℝ) :
        MemLp (fun ω ↦ positiveCovObservable (ctmcProcess s ω)) 2
          (ctmcPathMeasure positiveCovGenerator uniformProd128) := by
      refine MemLp.of_bound ((hstat.measurable_eval s).aestronglyMeasurable) 5
        (Eventually.of_forall fun ω ↦ ?_)
      have hb := positiveCovObservable_mem_Ioo (ctmcProcess s ω)
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hb.1, hb.2]
    rw [ProbabilityTheory.covariance_comm, hstat.covariance_eq t 0, zero_sub,
      abs_of_nonpos ht, ← Real.cos_neg t]
    exact hnonneg (-t) (neg_nonneg.mpr ht)

/-- Two-sided autocovariance bounds `\eqref{eq:positivecovbound}` (`\label{lem:positivecov}`):
`(1/2) exp (-(1/10000 + 1/100000) |t|) ≤ Cov(F_+(0), F_+(t)) ≤ 3 / 2` for all `t ∈ ℝ`. -/
public theorem positiveCovObservable_cov_bounds (t : ℝ) :
    cov[fun ω ↦ positiveCovObservable (ctmcProcess 0 ω),
        fun ω ↦ positiveCovObservable (ctmcProcess t ω);
        ctmcPathMeasure positiveCovGenerator uniformProd128] ∈
      Set.Icc ((1 / 2 : ℝ) * Real.exp (-(1 / 10000 + 1 / 100000 : ℝ) * |t|)) (3 / 2) := by
  rw [covariance_positiveCovObservable t, Set.mem_Icc]
  have hd_gt : (1 / 10000 : ℝ) < cyclicDamping 64 (1 / 2048) := by
    linarith [three_div_64_lt_cyclicDamping_64]
  have hexp_le : Real.exp (-(cyclicDamping 64 (1 / 2048) + 1 / 100000) * |t|) ≤
      Real.exp (-(1 / 10000 + 1 / 100000 : ℝ) * |t|) := by
    refine Real.exp_le_exp.mpr ?_
    nlinarith [abs_nonneg t]
  have hexp_le1 : Real.exp (-(1 / 10000 + 1 / 100000 : ℝ) * |t|) ≤ 1 := by
    refine Real.exp_le_one_iff.mpr ?_
    nlinarith [abs_nonneg t]
  have hexp_pos : 0 < Real.exp (-(cyclicDamping 64 (1 / 2048) + 1 / 100000) * |t|) :=
    Real.exp_pos _
  refine ⟨?_, ?_⟩
  · nlinarith [Real.neg_one_le_cos t]
  · nlinarith [Real.cos_le_one t]

/-- Strict positivity of autocovariance `Cov(F_+(0), F_+(t)) > 0` (`\eqref{eq:poscovintro}`) at
every lag `t ∈ ℝ`. -/
public theorem positiveCovObservable_cov_pos (t : ℝ) :
    0 < cov[fun ω ↦ positiveCovObservable (ctmcProcess 0 ω),
            fun ω ↦ positiveCovObservable (ctmcProcess t ω);
            ctmcPathMeasure positiveCovGenerator uniformProd128] := by
  have hb := (positiveCovObservable_cov_bounds t).1
  have hp : (0 : ℝ) < (1 / 2 : ℝ) * Real.exp (-(1 / 10000 + 1 / 100000 : ℝ) * |t|) := by
    positivity
  linarith

end PositiveAutocovariance

/-! ### 4. Spectral covariance representation for reversible CTMCs (`\eqref{eq:revcov}`) -/

section ReversibleSpectral

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Spectral covariance expansion `\eqref{eq:revcov}` (`\label{cor:reversible}`): for any
stationary finite-state continuous-time Markov chain with generator `Q` reversible with respect
to a strictly positive probability distribution `π`, any observable `f : S → ℝ` satisfies
`Cov(f(X₀), f(X_t)) = ∑ k, α k ^ 2 * exp (-γ k * |t|)` for all `t ∈ ℝ`, with `γ k ≥ 0`
(and `γ k > 0` whenever `α k ≠ 0` if `Q.offDiagPart` is irreducible). -/
public theorem exists_spectral_covariance_of_isReversibleMeasure
    [MeasurableSpace S] [DiscreteMeasurableSpace S] {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) {π : S → ℝ} (hπ_prob : IsProbDist π)
    (hrev : IsReversibleMeasure Q π) (hπ_pos : ∀ x : S, 0 < π x) (f : S → ℝ) :
    ∃ (n : ℕ) (α γ : Fin n → ℝ),
      (∀ k, 0 ≤ γ k) ∧
      (Q.offDiagPart.IsIrreducible → ∀ k, α k ≠ 0 → 0 < γ k) ∧
      (∀ t : ℝ,
        cov[fun ω ↦ f (ctmcProcess 0 ω), fun ω ↦ f (ctmcProcess t ω);
            ctmcPathMeasure Q π] =
          ∑ k : Fin n, α k ^ 2 * Real.exp (-γ k * |t|)) := by
  classical
  have hπ_stat : π ᵥ* Q = 0 := hrev.vecMul_eq_zero hQ
  have _ := isProbabilityMeasure_ctmcPathMeasure hQ hπ_prob hπ_stat
  let e : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
  let n := Fintype.card S
  let H : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j ↦ -Real.sqrt (π (e.symm i)) * Q (e.symm i) (e.symm j) *
      (Real.sqrt (π (e.symm j)))⁻¹
  have hH_symm : H.IsSymm := by
    ext i j
    simp only [H, Matrix.transpose_apply, Matrix.of_apply]
    have hsi : 0 < Real.sqrt (π (e.symm i)) := Real.sqrt_pos.mpr (hπ_pos _)
    have hsj : 0 < Real.sqrt (π (e.symm j)) := Real.sqrt_pos.mpr (hπ_pos _)
    have hrev_ij := hrev (e.symm j) (e.symm i)
    field_simp [hsi.ne', hsj.ne']
    have hsqi : Real.sqrt (π (e.symm i)) ^ 2 = π (e.symm i) :=
      Real.sq_sqrt (hπ_pos _).le
    have hsqj : Real.sqrt (π (e.symm j)) ^ 2 = π (e.symm j) :=
      Real.sq_sqrt (hπ_pos _).le
    calc -(Real.sqrt (π (e.symm j)) ^ 2 * Q (e.symm j) (e.symm i))
        = -(π (e.symm j) * Q (e.symm j) (e.symm i)) := by rw [hsqj]
      _ = -(π (e.symm i) * Q (e.symm i) (e.symm j)) := by rw [hrev_ij]
      _ = -(Real.sqrt (π (e.symm i)) ^ 2 * Q (e.symm i) (e.symm j)) := by rw [hsqi]
  have hH_herm : H.IsHermitian := by
    ext i j
    exact congrFun (congrFun hH_symm i) j
  let B := hH_herm.eigenvectorBasis
  let γ : Fin n → ℝ := hH_herm.eigenvalues
  have hdirichlet (v : Fin n → ℝ) :
      dotProduct v (H *ᵥ v) =
        (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
          π (e.symm i) * Q (e.symm i) (e.symm j) *
            (v i / Real.sqrt (π (e.symm i)) - v j / Real.sqrt (π (e.symm j))) ^ 2 := by
    have hs_pos (x : S) : 0 < Real.sqrt (π x) := Real.sqrt_pos.mpr (hπ_pos x)
    have hexpand : ∀ i j : Fin n,
        π (e.symm i) * Q (e.symm i) (e.symm j) *
            (v i / Real.sqrt (π (e.symm i)) - v j / Real.sqrt (π (e.symm j))) ^ 2 =
          Q (e.symm i) (e.symm j) * v i ^ 2 +
            (π (e.symm i) * Q (e.symm i) (e.symm j) / π (e.symm j)) * v j ^ 2 -
            2 * v i * (Real.sqrt (π (e.symm i)) * Q (e.symm i) (e.symm j) *
              (Real.sqrt (π (e.symm j)))⁻¹) * v j := fun i j ↦ by
      let si := Real.sqrt (π (e.symm i))
      let sj := Real.sqrt (π (e.symm j))
      have hsi : si ≠ 0 := (hs_pos (e.symm i)).ne'
      have hsj : sj ≠ 0 := (hs_pos (e.symm j)).ne'
      have hpi : π (e.symm i) = si ^ 2 := (Real.sq_sqrt (hπ_pos _).le).symm
      have hpj : π (e.symm j) = sj ^ 2 := (Real.sq_sqrt (hπ_pos _).le).symm
      change π (e.symm i) * Q (e.symm i) (e.symm j) * (v i / si - v j / sj) ^ 2 =
        Q (e.symm i) (e.symm j) * v i ^ 2 +
          (π (e.symm i) * Q (e.symm i) (e.symm j) / π (e.symm j)) * v j ^ 2 -
          2 * v i * (si * Q (e.symm i) (e.symm j) * sj⁻¹) * v j
      rw [hpi, hpj]
      field_simp [hsi, hsj]
      ring
    simp_rw [hexpand, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have ha : ∑ i : Fin n, ∑ j : Fin n, Q (e.symm i) (e.symm j) * v i ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [← Finset.sum_mul, e.symm.sum_comp fun x ↦ Q (e.symm i) x, hQ.row_sum (e.symm i), zero_mul]
    have hb : ∑ i : Fin n, ∑ j : Fin n,
        (π (e.symm i) * Q (e.symm i) (e.symm j) / π (e.symm j)) * v j ^ 2 = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hterm : ∀ i : Fin n,
          (π (e.symm i) * Q (e.symm i) (e.symm j) / π (e.symm j)) * v j ^ 2 =
            Q (e.symm j) (e.symm i) * v j ^ 2 := fun i ↦ by
        rw [hrev (e.symm i) (e.symm j)]
        field_simp [(hπ_pos (e.symm j)).ne']
      simp_rw [hterm]
      rw [← Finset.sum_mul, e.symm.sum_comp (fun x ↦ Q (e.symm j) x),
        hQ.row_sum (e.symm j), zero_mul]
    rw [ha, hb, zero_add, zero_sub, ← Finset.sum_neg_distrib]
    simp only [dotProduct, Matrix.mulVec, H, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hγ_nonneg (k : Fin n) : 0 ≤ γ k := by
    have heig := hH_herm.eigenvalues_eq k
    simp only [γ, heig, star_trivial, RCLike.re_to_real]
    rw [hdirichlet]
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
    by_cases hij : i = j
    · subst hij; simp
    · exact mul_nonneg (mul_nonneg (hπ_pos _).le (hQ.offDiag (e.symm.injective.ne hij)))
        (sq_nonneg _)
  let mean_f : ℝ := ∑ x : S, π x * f x
  let w : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 fun i : Fin n ↦ Real.sqrt (π (e.symm i)) * (f (e.symm i) - mean_f)
  let α : Fin n → ℝ := fun k ↦ inner ℝ (B k) w
  refine ⟨n, α, γ, hγ_nonneg, ?_, ?_⟩
  · intro hIrr k hα
    refine lt_of_le_of_ne (hγ_nonneg k) (Ne.symm fun hγ0 ↦ ?_)
    have hdir0 := hdirichlet (⇑(B k))
    have hmul0 : H *ᵥ ⇑(B k) = 0 := by
      rw [hH_herm.mulVec_eigenvectorBasis k, show hH_herm.eigenvalues k = γ k from rfl, hγ0,
        zero_smul]
    rw [hmul0, dotProduct_zero] at hdir0
    have hsum0 : ∑ i : Fin n, ∑ j : Fin n,
        π (e.symm i) * Q (e.symm i) (e.symm j) *
          ((B k) i / Real.sqrt (π (e.symm i)) - (B k) j / Real.sqrt (π (e.symm j))) ^ 2 = 0 := by
      linarith
    have hedge : ∀ x y : S, x ≠ y → 0 < Q x y →
        (B k) (e x) / Real.sqrt (π x) = (B k) (e y) / Real.sqrt (π y) := by
      intro x y hxy hQxy
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        Finset.sum_nonneg fun j _ ↦ ?_).mp hsum0 (e x) (Finset.mem_univ _)
      · have hterm_ij := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ ?_).mp hterm0 (e y)
          (Finset.mem_univ _)
        · simp only [Equiv.symm_apply_apply, mul_eq_zero, sq_eq_zero_iff] at hterm_ij
          rcases hterm_ij with (h0 | h0) | h0
          · exact absurd h0 (hπ_pos x).ne'
          · exact absurd h0 hQxy.ne'
          · exact sub_eq_zero.mp h0
        · by_cases hxj : e x = j
          · subst hxj; simp
          · exact mul_nonneg (mul_nonneg (hπ_pos _).le (hQ.offDiag (e.symm.injective.ne hxj)))
              (sq_nonneg _)
      · by_cases hij : i = j
        · subst hij; simp
        · exact mul_nonneg (mul_nonneg (hπ_pos _).le (hQ.offDiag (e.symm.injective.ne hij)))
            (sq_nonneg _)
    have hconst : ∀ x y : S, (B k) (e x) / Real.sqrt (π x) = (B k) (e y) / Real.sqrt (π y) := by
      intro x y
      have hoff_nn : ∀ a b : S, 0 ≤ Q.offDiagPart a b := by
        intro a b
        by_cases hab : a = b
        · subst hab; simp
        · rw [Matrix.offDiagPart_apply_of_ne Q hab]; exact hQ.isMetzler a b hab
      rw [Matrix.isIrreducible_iff_exists_pow_pos hoff_nn] at hIrr
      obtain ⟨m, hm_pos, hm_entry⟩ := hIrr x y
      induction m generalizing x y with
      | zero => omega
      | succ m ih =>
        rw [pow_succ, Matrix.mul_apply] at hm_entry
        obtain ⟨z, _, hz_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm_entry.ne'
        have hp_nn : 0 ≤ (Q.offDiagPart ^ m) x z := Matrix.pow_apply_nonneg hoff_nn m x z
        have hq_nn : 0 ≤ Q.offDiagPart z y := hoff_nn z y
        have h1 : 0 < (Q.offDiagPart ^ m) x z ∧ 0 < Q.offDiagPart z y :=
          ⟨lt_of_le_of_ne hp_nn (left_ne_zero_of_mul hz_ne).symm,
           lt_of_le_of_ne hq_nn (right_ne_zero_of_mul hz_ne).symm⟩
        have hzy : z ≠ y := fun h ↦ by subst h; simp at h1
        have hQzy : 0 < Q z y := by simpa [Matrix.offDiagPart_apply_of_ne Q hzy] using h1.2
        have hstep := hedge z y hzy hQzy
        by_cases hm0 : m = 0
        · subst hm0
          have hxz : x = z := by
            by_contra hne
            simp [hne] at h1
          subst hxz
          exact hstep
        · exact (ih x z (Nat.pos_of_ne_zero hm0) h1.1).trans hstep
    have horth : inner ℝ (B k) w = 0 := by
      have hSne : Nonempty S := hπ_prob.nonempty
      obtain ⟨x₀⟩ := hSne
      set c := (B k) (e x₀) / Real.sqrt (π x₀)
      have hBk (i : Fin n) : (B k) i = c * Real.sqrt (π (e.symm i)) := by
        have hc := hconst (e.symm i) x₀
        rw [Equiv.apply_symm_apply] at hc
        exact (div_eq_iff (Real.sqrt_pos.mpr (hπ_pos _)).ne').mp hc
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
      have hterm (i : Fin n) :
          w.ofLp i * (B k).ofLp i = c * (π (e.symm i) * (f (e.symm i) - mean_f)) := by
        dsimp only [w, WithLp.ofLp_toLp]
        rw [hBk i]
        have hsq : Real.sqrt (π (e.symm i)) ^ 2 = π (e.symm i) := Real.sq_sqrt (hπ_pos _).le
        calc Real.sqrt (π (e.symm i)) * (f (e.symm i) - mean_f) * (c * Real.sqrt (π (e.symm i)))
            = c * (Real.sqrt (π (e.symm i)) ^ 2 * (f (e.symm i) - mean_f)) := by ring
          _ = c * (π (e.symm i) * (f (e.symm i) - mean_f)) := by rw [hsq]
      have hsum_bw : ∑ i : Fin n, w.ofLp i * (B k).ofLp i =
          ∑ i : Fin n, c * (π (e.symm i) * (f (e.symm i) - mean_f)) :=
        Finset.sum_congr rfl fun i _ ↦ hterm i
      rw [hsum_bw, ← Finset.mul_sum, e.symm.sum_comp (fun x ↦ π x * (f x - mean_f))]
      have hzero_mean : ∑ x : S, π x * (f x - mean_f) = 0 := by
        simp_rw [mul_sub]
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hπ_prob.sum_eq_one, one_mul]
        dsimp only [mean_f]; ring
      rw [hzero_mean, mul_zero]
    exact hα horth
  · have hnonneg (t : ℝ) (ht : 0 ≤ t) :
        cov[fun ω ↦ f (ctmcProcess 0 ω), fun ω ↦ f (ctmcProcess t ω); ctmcPathMeasure Q π] =
          ∑ k : Fin n, α k ^ 2 * Real.exp (-γ k * t) := by
      rw [covariance_ctmcProcess hQ hπ_prob hπ_stat f f ht]
      have hsim_pow (m : ℕ) (i j : Fin n) :
          ((-t • H) ^ m) i j =
            Real.sqrt (π (e.symm i)) * ((t • Q) ^ m) (e.symm i) (e.symm j) *
              (Real.sqrt (π (e.symm j)))⁻¹ := by
        induction m generalizing i j with
        | zero =>
          by_cases hij : i = j
          · subst hij; simp [(Real.sqrt_pos.mpr (hπ_pos _)).ne']
          · simp [hij, e.symm.injective.ne hij]
        | succ m ih =>
          rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply]
          have hidx : ∑ x : S, (t • Q) (e.symm i) x * ((t • Q) ^ m) x (e.symm j) =
              ∑ r : Fin n, (t • Q) (e.symm i) (e.symm r) * ((t • Q) ^ m) (e.symm r) (e.symm j) :=
            Fintype.sum_equiv e _ _ (fun x ↦ by simp)
          rw [hidx, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          have h1 : (-t • H) i r =
              Real.sqrt (π (e.symm i)) * (t • Q) (e.symm i) (e.symm r) *
                (Real.sqrt (π (e.symm r)))⁻¹ := by
            simp only [H, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]; ring
          rw [h1, ih r j]
          have hsr := (Real.sqrt_pos.mpr (hπ_pos (e.symm r))).ne'
          field_simp [hsr]
      have hsim_exp (i j : Fin n) :
          NormedSpace.exp (-t • H) i j =
            Real.sqrt (π (e.symm i)) * NormedSpace.exp (t • Q) (e.symm i) (e.symm j) *
              (Real.sqrt (π (e.symm j)))⁻¹ := by
        open scoped Matrix.Norms.Operator in
        have hL : HasSum (fun m : ℕ ↦ (m.factorial : ℝ)⁻¹ * ((-t • H) ^ m) i j)
            (NormedSpace.exp (-t • H) i j) := by
          let ev : Matrix (Fin n) (Fin n) ℝ →+ ℝ := ⟨⟨fun A ↦ A i j, rfl⟩, fun _ _ ↦ rfl⟩
          exact ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (-t • H)).map ev
            (continuous_apply_apply i j)).congr_fun fun _ ↦ rfl
        have hR : HasSum (fun m : ℕ ↦ (m.factorial : ℝ)⁻¹ * ((t • Q) ^ m) (e.symm i) (e.symm j))
            (NormedSpace.exp (t • Q) (e.symm i) (e.symm j)) := by
          let ev : Matrix S S ℝ →+ ℝ :=
            ⟨⟨fun A ↦ A (e.symm i) (e.symm j), rfl⟩, fun _ _ ↦ rfl⟩
          exact ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • Q)).map ev
            (continuous_apply_apply _ _)).congr_fun fun _ ↦ rfl
        have hR' := (hR.mul_left (Real.sqrt (π (e.symm i)))).mul_right
          ((Real.sqrt (π (e.symm j)))⁻¹)
        refine hL.unique (hR'.congr_fun fun m ↦ ?_)
        rw [hsim_pow m i j]; ring
      have hbasis_exp (k : Fin n) :
          NormedSpace.exp (-t • H) *ᵥ (B k).ofLp = Real.exp (-γ k * t) • (B k).ofLp := by
        refine (mulVec_exp_smul_real_eigenvector (B k).ofLp (γ k)
          (hH_herm.mulVec_eigenvectorBasis k) (-t)).trans ?_
        exact congrArg (· • (B k).ofLp) (congrArg Real.exp (by ring))
      have hw_decomp : w.ofLp = ∑ k : Fin n, α k • (B k).ofLp := by
        have hb := B.sum_repr w
        ext i
        have hbi := congrFun (congrArg WithLp.ofLp hb) i
        simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
          B.repr_apply_apply] at hbi
        simpa [α, Finset.sum_apply] using hbi.symm
      have hexp_symm (i j : Fin n) :
          NormedSpace.exp (-t • H) j i = NormedSpace.exp (-t • H) i j := by
        have hpow_symm (m : ℕ) : ((-t • H) ^ m) j i = ((-t • H) ^ m) i j := by
          have htp : ((-t • H) ^ m)ᵀ = (-t • H) ^ m := by
            rw [Matrix.transpose_pow, Matrix.transpose_smul, hH_symm]
          exact congrFun (congrFun htp i) j
        open scoped Matrix.Norms.Operator in
        have hL : HasSum (fun m : ℕ ↦ (m.factorial : ℝ)⁻¹ * ((-t • H) ^ m) j i)
            (NormedSpace.exp (-t • H) j i) := by
          let ev : Matrix (Fin n) (Fin n) ℝ →+ ℝ := ⟨⟨fun A ↦ A j i, rfl⟩, fun _ _ ↦ rfl⟩
          exact ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (-t • H)).map ev
            (continuous_apply_apply j i)).congr_fun fun _ ↦ rfl
        have hR : HasSum (fun m : ℕ ↦ (m.factorial : ℝ)⁻¹ * ((-t • H) ^ m) i j)
            (NormedSpace.exp (-t • H) i j) := by
          let ev : Matrix (Fin n) (Fin n) ℝ →+ ℝ := ⟨⟨fun A ↦ A i j, rfl⟩, fun _ _ ↦ rfl⟩
          exact ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (-t • H)).map ev
            (continuous_apply_apply i j)).congr_fun fun _ ↦ rfl
        exact hL.unique (hR.congr_fun fun m ↦ by rw [hpow_symm m])
      have hquad_H : dotProduct w.ofLp (NormedSpace.exp (-t • H) *ᵥ w.ofLp) =
          ∑ k : Fin n, α k ^ 2 * Real.exp (-γ k * t) := by
        conv_lhs =>
          arg 1
          rw [hw_decomp]
        simp_rw [sum_dotProduct, smul_dotProduct, smul_eq_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have horth_k : dotProduct (B k).ofLp w.ofLp = α k := by
          dsimp only [α]
          rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
        have hself : dotProduct (B k).ofLp (NormedSpace.exp (-t • H) *ᵥ w.ofLp) =
            dotProduct (NormedSpace.exp (-t • H) *ᵥ (B k).ofLp) w.ofLp := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hexp_symm i j]; ring
        rw [hself, hbasis_exp k, smul_dotProduct, smul_eq_mul, horth_k]; ring
      have hquad_Q :
          (∑ x : S, ∑ y : S, π x * f x * NormedSpace.exp (t • Q) x y * f y) -
            (∑ x : S, π x * f x) * (∑ y : S, π y * f y) =
          dotProduct w.ofLp (NormedSpace.exp (-t • H) *ᵥ w.ofLp) := by
        have hcent :
            (∑ x : S, ∑ y : S, π x * f x * NormedSpace.exp (t • Q) x y * f y) -
              (∑ x : S, π x * f x) * (∑ y : S, π y * f y) =
            ∑ x : S, ∑ y : S,
              π x * (f x - mean_f) * NormedSpace.exp (t • Q) x y * (f y - mean_f) := by
          have hsto := Matrix.isStochasticMatrix_exp_smul hQ ht
          have hstat_exp : π ᵥ* NormedSpace.exp (t • Q) = π := by
            ext y
            let δ : S → ℝ := fun z ↦ if z = y then 1 else 0
            have h1 := integral_mul_ctmcProcess hQ hπ_prob hπ_stat (fun _ ↦ 1) δ ht
            have h2 := integral_ctmcProcess hQ hπ_prob hπ_stat δ t
            simp only [one_mul, h2] at h1
            have hsum_l : ∑ x : S, π x * δ x = π y := by
              rw [Finset.sum_eq_single y]
              · simp [δ]
              · intro x _ hx; simp [δ, hx]
              · intro h; exact absurd (Finset.mem_univ _) h
            have hsum_r : ∑ x : S, ∑ z : S, π x * 1 * NormedSpace.exp (t • Q) x z * δ z =
                (π ᵥ* NormedSpace.exp (t • Q)) y := by
              simp only [Matrix.vecMul, dotProduct]
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [Finset.sum_eq_single y]
              · simp [δ]
              · intro z _ hz; simp [δ, hz]
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [hsum_l, hsum_r] at h1
            exact h1.symm
          have h1 : ∑ x : S, ∑ y : S, π x * f x * NormedSpace.exp (t • Q) x y * mean_f =
              mean_f * mean_f := by
            have hinner (x : S) : ∑ y : S, π x * f x * NormedSpace.exp (t • Q) x y * mean_f =
                (π x * f x) * mean_f := by
              calc ∑ y : S, π x * f x * NormedSpace.exp (t • Q) x y * mean_f
                  = π x * f x * mean_f * ∑ y : S, NormedSpace.exp (t • Q) x y := by
                      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ by ring
                _ = (π x * f x) * mean_f := by rw [hsto.row_sum x]; ring
            simp_rw [hinner, ← Finset.sum_mul]
            rfl
          have h2 : ∑ x : S, ∑ y : S, π x * mean_f * NormedSpace.exp (t • Q) x y * f y =
              mean_f * mean_f := by
            rw [Finset.sum_comm]
            have hinner (y : S) : ∑ x : S, π x * mean_f * NormedSpace.exp (t • Q) x y * f y =
                mean_f * (π y * f y) := by
              have hc := congrFun hstat_exp y
              simp only [Matrix.vecMul, dotProduct] at hc
              calc ∑ x : S, π x * mean_f * NormedSpace.exp (t • Q) x y * f y
                  = mean_f * f y * ∑ x : S, π x * NormedSpace.exp (t • Q) x y := by
                      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ by ring
                _ = mean_f * (π y * f y) := by rw [hc]; ring
            simp_rw [hinner, ← Finset.mul_sum]
            rfl
          have h3 : ∑ x : S, ∑ y : S, π x * mean_f * NormedSpace.exp (t • Q) x y * mean_f =
              mean_f * mean_f := by
            have hterm_y : ∀ x y : S, π x * mean_f * NormedSpace.exp (t • Q) x y * mean_f =
                π x * (mean_f * mean_f) * NormedSpace.exp (t • Q) x y := fun x y ↦ by
              rw [mul_right_comm (π x * mean_f) _ mean_f, mul_assoc (π x) mean_f mean_f]
            simp_rw [hterm_y, ← Finset.mul_sum, hsto.row_sum, mul_one, ← Finset.sum_mul,
              hπ_prob.sum_eq_one, one_mul]
          have hexp : ∀ x y : S,
              π x * (f x - mean_f) * NormedSpace.exp (t • Q) x y * (f y - mean_f) =
                π x * f x * NormedSpace.exp (t • Q) x y * f y -
                π x * f x * NormedSpace.exp (t • Q) x y * mean_f -
                π x * mean_f * NormedSpace.exp (t • Q) x y * f y +
                π x * mean_f * NormedSpace.exp (t • Q) x y * mean_f := fun x y ↦ by ring
          simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
          rw [h1, h2, h3]
          dsimp only [mean_f]; ring
        rw [hcent]
        have hidx1 : ∑ x : S, ∑ y : S,
              π x * (f x - mean_f) * NormedSpace.exp (t • Q) x y * (f y - mean_f) =
            ∑ i : Fin n, ∑ j : Fin n,
              π (e.symm i) * (f (e.symm i) - mean_f) *
                NormedSpace.exp (t • Q) (e.symm i) (e.symm j) * (f (e.symm j) - mean_f) :=
          Fintype.sum_equiv e _ _ fun x ↦ by
            simp only [Equiv.symm_apply_apply]
            exact Fintype.sum_equiv e _ _ fun y ↦ by simp
        rw [hidx1]
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hsim_exp i j]
        dsimp only [w, WithLp.ofLp_toLp]
        have hsqi : Real.sqrt (π (e.symm i)) ^ 2 = π (e.symm i) := Real.sq_sqrt (hπ_pos _).le
        have hsj := (Real.sqrt_pos.mpr (hπ_pos (e.symm j))).ne'
        field_simp [hsj]
        rw [hsqi]
        ring
      rw [hquad_Q, hquad_H]
    intro t
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]; exact hnonneg t ht
    · have hstat := isStationaryProcess_ctmcProcess hQ hπ_prob hπ_stat f
      have hmem (s : ℝ) : MemLp (fun ω ↦ f (ctmcProcess s ω)) 2 (ctmcPathMeasure Q π) := by
        have hSne : Nonempty S := hπ_prob.nonempty
        set M := Finset.univ.sup' Finset.univ_nonempty (fun x : S ↦ |f x|)
        exact MemLp.of_bound ((hstat.measurable_eval s).aestronglyMeasurable) M
          (Eventually.of_forall fun ω ↦ by
            simpa [Real.norm_eq_abs] using Finset.le_sup' (fun x : S ↦ |f x|) (Finset.mem_univ _))
      rw [ProbabilityTheory.covariance_comm, hstat.covariance_eq t 0, zero_sub,
        abs_of_nonpos ht]
      exact hnonneg (-t) (neg_nonneg.mpr ht)

end ReversibleSpectral

end Papers.arxiv_2609_25084
