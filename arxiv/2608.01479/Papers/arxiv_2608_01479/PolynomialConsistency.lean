module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola F. Zaugg, Lech A. Grzelak, "The
   VIX-Derived Volatility Model: A VIX-first Joint SPX-VIX Framework", arXiv:2608.01479 (v1),
   https://arxiv.org/abs/2608.01479v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_01479.Defs
public import Papers.arxiv_2608_01479.PolynomialMoments
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Polynomial.Basic
public import TauCeti.Probability.BrownianMotion.Geometric.Basic

import PaperLib.Probability.FunctionalLimit.Donsker
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Polynomial Consistency Theorem, Rank Remark, and GBM Degree-3 Counterexample

Formalizes the polynomial consistency theorem (repaired from exact degree `m` to exact degree
`2` in `Polynomial.degreeLE ℝ m`), both for polynomial Itô diffusions (connected to `lem_tech`)
and for abstract `IsPolynomialSemigroup` Markov processes, the accompanying rank characterization,
and the compiling driftless-GBM exact-degree-`3` counterexample (`arXiv:2608.01479v1`) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2608_01479.momentMatrix`,
  `Papers.arxiv_2608_01479.polyRhsVec`,
  `Papers.arxiv_2608_01479.polyCoeffVec`
* `Papers.arxiv_2608_01479.polyLinearSystem_exists`,
  `Papers.arxiv_2608_01479.polyLinearSystem_condExp`,
  `Papers.arxiv_2608_01479.thm_polynomial`,
  `Papers.arxiv_2608_01479.thm_polynomial_semigroup`,
  `Papers.arxiv_2608_01479.exists_thm_polynomial_ito_witness`,
  `Papers.arxiv_2608_01479.exists_polynomialSemigroup_consistency_witness`,
  `Papers.arxiv_2608_01479.thm_polynomial_remark_rank_iff`,
  `Papers.arxiv_2608_01479.erratum_thm_polynomial_exact_deg_three`

## Source correspondence

* `main_after_refactor.tex` (`arXiv:2608.01479v1`), Section 2.4
  (`thm:polynomial` and remark, lines 457–489).

## Formalization Notes

* `thm:polynomial` (`L459`): claims existence of a polynomial `p \in \mathcal{P}_m` of *exact*
  degree `m` solving the terminal consistency equation; disproved for `m = 3` on driftless GBM by
  `erratum_thm_polynomial_exact_deg_three` and repaired in `thm_polynomial`,
  `thm_polynomial_semigroup`, and `polyLinearSystem_exists`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal Topology Matrix

namespace Papers.arxiv_2608_01479

private lemma natDegree_quadratic_eq_two {c₀ c₁ c₂ : ℝ} (hc₂ : c₂ ≠ 0) :
    (Polynomial.C c₀ + Polynomial.C c₁ * Polynomial.X +
      Polynomial.C c₂ * Polynomial.X ^ 2).natDegree = 2 := by
  have hlt : (Polynomial.C c₀ + Polynomial.C c₁ * Polynomial.X).natDegree < 2 :=
    (Polynomial.natDegree_add_le _ _).trans_lt
      (max_lt (by simp) (Polynomial.natDegree_mul_le.trans_lt (by simp)))
  have h2 : (Polynomial.C c₂ * Polynomial.X ^ 2).natDegree = 2 :=
    Polynomial.natDegree_C_mul_X_pow 2 c₂ hc₂
  rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt (h2.symm ▸ hlt), h2]


/-! ### 2. Repaired `thm:polynomial`, Remark, and GBM `m = 3` Counterexample -/

section PolynomialTheoremAndErratum

/-- Integrated `(m + 1) × (m + 1)` upper-triangular moment matrix
`A_{l, k} = \int_{T_F}^{T_F+\Theta} b(u; l, k)\,du` (`0` for `l > k`). -/
def momentMatrix (b : ℝ → ℕ → ℕ → ℝ) (TF Θ : ℝ) (m : ℕ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun l k ↦ if (l : ℕ) ≤ (k : ℕ) then ∫ u in TF..(TF + Θ), b u l k else 0

/-- Function-level unfolding of `momentMatrix`. -/
lemma momentMatrix_def (b : ℝ → ℕ → ℕ → ℝ) (TF Θ : ℝ) (m : ℕ) :
    momentMatrix b TF Θ m = Matrix.of fun l k : Fin (m + 1) ↦
      if (l : ℕ) ≤ (k : ℕ) then ∫ u in TF..(TF + Θ), b u l k else 0 := by rfl

/-- Entrywise evaluation of `momentMatrix`. -/
@[simp, grind =]
lemma momentMatrix_apply (b : ℝ → ℕ → ℕ → ℝ) (TF Θ : ℝ) (m : ℕ) (l k : Fin (m + 1)) :
    momentMatrix b TF Θ m l k =
      if (l : ℕ) ≤ (k : ℕ) then ∫ u in TF..(TF + Θ), b u l k else 0 := by rfl

/-- `momentMatrix` is upper triangular. -/
lemma momentMatrix_isUpperTriangular (b : ℝ → ℕ → ℕ → ℝ) (TF Θ : ℝ) (m : ℕ) :
    (momentMatrix b TF Θ m).IsUpperTriangular := fun _ _ hij ↦ by
  rw [momentMatrix_apply, ite_eq_right_iff]; intro hle; exact absurd hle (Nat.not_le.mpr hij)

/-- Target right-hand side vector `b = (0, 0, \Theta, 0, \dots, 0)` of length `m + 1`. -/
def polyRhsVec (Θ : ℝ) (m : ℕ) : Fin (m + 1) → ℝ := fun l ↦ if (l : ℕ) = 2 then Θ else 0

/-- Function-level unfolding of `polyRhsVec`. -/
lemma polyRhsVec_def (Θ : ℝ) (m : ℕ) :
    polyRhsVec Θ m = fun l : Fin (m + 1) ↦ if (l : ℕ) = 2 then Θ else 0 := by rfl

/-- Entrywise evaluation of `polyRhsVec`. -/
@[simp, grind =]
lemma polyRhsVec_apply (Θ : ℝ) (m : ℕ) (l : Fin (m + 1)) :
    polyRhsVec Θ m l = if (l : ℕ) = 2 then Θ else 0 := by rfl

/-- Coefficient vector `(a_0, \dots, a_m)` of a polynomial `p : Polynomial ℝ`. -/
def polyCoeffVec (m : ℕ) (p : Polynomial ℝ) : Fin (m + 1) → ℝ := fun k ↦ p.coeff k

/-- Function-level unfolding of `polyCoeffVec`. -/
lemma polyCoeffVec_def (m : ℕ) (p : Polynomial ℝ) :
    polyCoeffVec m p = fun k : Fin (m + 1) ↦ p.coeff k := by rfl

/-- Entrywise evaluation of `polyCoeffVec`. -/
@[simp, grind =]
lemma polyCoeffVec_apply (m : ℕ) (p : Polynomial ℝ) (k : Fin (m + 1)) :
    polyCoeffVec m p k = p.coeff k := by rfl

private lemma polyLinearSystem_core {m : ℕ} (hm : 2 ≤ m) {b : ℝ → ℕ → ℕ → ℝ} {TF Θ : ℝ} (hΘ : 0 < Θ)
    (hb_cont : ∀ l k : ℕ, l ≤ k → k ≤ 2 → ContinuousOn (fun u ↦ b u l k) (Icc TF (TF + Θ)))
    (hb00 : ∀ u ∈ Icc TF (TF + Θ), b u 0 0 = 1)
    (hb11 : ∀ u ∈ Icc TF (TF + Θ), 0 < b u 1 1) (hb22 : ∀ u ∈ Icc TF (TF + Θ), 0 < b u 2 2) :
    let A := momentMatrix b TF Θ m
    let a₂ : ℝ := Θ / A ⟨2, by omega⟩ ⟨2, by omega⟩
    let a₁ : ℝ := -(A ⟨1, by omega⟩ ⟨2, by omega⟩ * a₂) / A ⟨1, by omega⟩ ⟨1, by omega⟩
    let a₀ : ℝ := -(A ⟨0, Nat.succ_pos m⟩ ⟨2, by omega⟩ * a₂ +
      A ⟨0, Nat.succ_pos m⟩ ⟨1, by omega⟩ * a₁) / Θ
    let p : Polynomial ℝ :=
      Polynomial.C a₀ + Polynomial.C a₁ * Polynomial.X + Polynomial.C a₂ * Polynomial.X ^ 2
    0 < A ⟨1, by omega⟩ ⟨1, by omega⟩ ∧ 0 < A ⟨2, by omega⟩ ⟨2, by omega⟩ ∧
    p.natDegree = 2 ∧ p ∈ Polynomial.degreeLE ℝ (m : WithBot ℕ) ∧
    A *ᵥ polyCoeffVec m p = polyRhsVec Θ m ∧
    ((∫ u in TF..(TF + Θ), b u 0 0) * a₀ + (∫ u in TF..(TF + Θ), b u 0 1) * a₁ +
      (∫ u in TF..(TF + Θ), b u 0 2) * a₂ = 0) ∧
    ((∫ u in TF..(TF + Θ), b u 1 1) * a₁ + (∫ u in TF..(TF + Θ), b u 1 2) * a₂ = 0) ∧
    ((∫ u in TF..(TF + Θ), b u 2 2) * a₂ = Θ) := by
  intro A a₂ a₁ a₀ p
  let i0 : Fin (m + 1) := ⟨0, Nat.succ_pos m⟩
  let i1 : Fin (m + 1) := ⟨1, by omega⟩
  let i2 : Fin (m + 1) := ⟨2, by omega⟩
  have hle : TF ≤ TF + Θ := le_add_of_nonneg_right hΘ.le
  have hA00 : A i0 i0 = Θ := by
    simp only [A, momentMatrix_apply, i0, le_refl, ↓reduceIte]
    rw [intervalIntegral.integral_congr (fun u hu ↦ hb00 u (uIcc_of_le hle ▸ hu)),
      intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, mul_one]
  have hA11_pos : 0 < A i1 i1 := by
    simpa [A, i1] using intervalIntegral.intervalIntegral_pos_of_pos_on
      ((hb_cont 1 1 le_rfl (by omega)).intervalIntegrable_of_Icc hle)
      (fun u hu ↦ hb11 u ⟨hu.1.le, hu.2.le⟩) (by linarith)
  have hA22_pos : 0 < A i2 i2 := by
    simpa [A, i2] using intervalIntegral.intervalIntegral_pos_of_pos_on
      ((hb_cont 2 2 le_rfl le_rfl).intervalIntegrable_of_Icc hle)
      (fun u hu ↦ hb22 u ⟨hu.1.le, hu.2.le⟩) (by linarith)
  have hp_deg : p.natDegree = 2 := natDegree_quadratic_eq_two (div_ne_zero hΘ.ne' hA22_pos.ne')
  have hp0 : p.coeff 0 = a₀ := by simp [p]
  have hp1 : p.coeff 1 = a₁ := by simp [p]
  have hp2 : p.coeff 2 = a₂ := by simp [p]
  have hrow_eq : ∀ r : Fin (m + 1),
      (A *ᵥ polyCoeffVec m p) r = A r i0 * a₀ + A r i1 * a₁ + A r i2 * a₂ := fun r ↦ by
    rw [Matrix.mulVec, dotProduct, ← Finset.sum_subset (Finset.subset_univ {i0, i1, i2})
      fun k _ hk ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        have hgt : p.natDegree < (k : ℕ) := by
          have h0 : (k : ℕ) ≠ 0 := fun h ↦ hk.1 (Fin.ext h)
          have h1 : (k : ℕ) ≠ 1 := fun h ↦ hk.2.1 (Fin.ext h)
          have h2 : (k : ℕ) ≠ 2 := fun h ↦ hk.2.2 (Fin.ext h)
          rw [hp_deg]; omega
        simp [polyCoeffVec_apply, Polynomial.coeff_eq_zero_of_natDegree_lt hgt]]
    rw [Finset.sum_insert (by simp [i0, i1, i2, Fin.ext_iff]),
      Finset.sum_insert (by simp [i1, i2, Fin.ext_iff]), Finset.sum_singleton]
    simp only [polyCoeffVec_apply, i0, i1, i2, hp0, hp1, hp2]; ring
  have hsys : A *ᵥ polyCoeffVec m p = polyRhsVec Θ m := by
    have hi0_ne : (i0 : ℕ) ≠ 2 := by simp [i0]
    have hi1_ne : (i1 : ℕ) ≠ 2 := by simp [i1]
    have hi2_eq : (i2 : ℕ) = 2 := by simp [i2]
    ext l; rw [hrow_eq l, polyRhsVec_apply]
    rcases Nat.lt_trichotomy (l : ℕ) 2 with hl2 | hl2 | hl2
    · rcases show (l : ℕ) = 0 ∨ (l : ℕ) = 1 by omega with h | h
      · rw [show l = i0 from Fin.ext h,
          show a₀ = -(A i0 i2 * a₂ + A i0 i1 * a₁) / Θ from rfl, hA00,
          ite_eq_right_iff.mpr fun h ↦ absurd h hi0_ne]
        field_simp [hΘ.ne']; ring
      · rw [show l = i1 from Fin.ext h]
        have hA10 : A i1 i0 = 0 :=
          momentMatrix_isUpperTriangular b TF Θ m (Fin.mk_lt_mk.mpr (by decide))
        rw [hA10, zero_mul, zero_add, ite_eq_right_iff.mpr fun h ↦ absurd h hi1_ne,
          show a₁ = -(A i1 i2 * a₂) / A i1 i1 from rfl]
        field_simp [hA11_pos.ne']; ring
    · rw [show l = i2 from Fin.ext hl2]
      have hA20 : A i2 i0 = 0 :=
        momentMatrix_isUpperTriangular b TF Θ m (Fin.mk_lt_mk.mpr (by decide))
      have hA21 : A i2 i1 = 0 :=
        momentMatrix_isUpperTriangular b TF Θ m (Fin.mk_lt_mk.mpr (by decide))
      rw [hA20, hA21, zero_mul, zero_mul, zero_add, zero_add,
        ite_eq_left_iff.mpr fun h ↦ absurd hi2_eq h, show a₂ = Θ / A i2 i2 from rfl]
      field_simp [hA22_pos.ne']
    · have hAl0 : A l i0 = 0 :=
        momentMatrix_isUpperTriangular b TF Θ m (Fin.mk_lt_mk.mpr (by omega))
      have hAl1 : A l i1 = 0 :=
        momentMatrix_isUpperTriangular b TF Θ m (Fin.mk_lt_mk.mpr (by omega))
      have hAl2 : A l i2 = 0 :=
        momentMatrix_isUpperTriangular b TF Θ m (Fin.mk_lt_mk.mpr (by omega))
      rw [hAl0, hAl1, hAl2]; simp [hl2.ne']
  have hA_eq : ∀ l k : ℕ, l ≤ k → (hl : l < m + 1) → (hk : k < m + 1) →
      A ⟨l, hl⟩ ⟨k, hk⟩ = ∫ u in TF..(TF + Θ), b u l k := fun l k hlk _ _ ↦ by
    simp [A, momentMatrix_apply, hlk]
  have hr0 : (∫ u in TF..(TF + Θ), b u 0 0) * a₀ + (∫ u in TF..(TF + Θ), b u 0 1) * a₁ +
      (∫ u in TF..(TF + Θ), b u 0 2) * a₂ = 0 := by
    have h := congrFun hsys i0
    rw [hrow_eq i0, polyRhsVec_apply, hA_eq 0 0 le_rfl _ _, hA_eq 0 1 (by decide) _ _,
      hA_eq 0 2 (by decide) _ _] at h
    simpa [i0] using h
  have hr1 : (∫ u in TF..(TF + Θ), b u 1 1) * a₁ + (∫ u in TF..(TF + Θ), b u 1 2) * a₂ = 0 := by
    have h := congrFun hsys i1
    have h10 : A i1 i0 = 0 :=
      momentMatrix_isUpperTriangular b TF Θ m (Fin.mk_lt_mk.mpr (by decide))
    rw [hrow_eq i1, polyRhsVec_apply, h10, zero_mul, zero_add,
      hA_eq 1 1 le_rfl _ _, hA_eq 1 2 (by decide) _ _] at h
    simpa [i1] using h
  have hr2 : (∫ u in TF..(TF + Θ), b u 2 2) * a₂ = Θ := by
    have h := congrFun hsys i2
    have h20 : A i2 i0 = 0 :=
      momentMatrix_isUpperTriangular b TF Θ m (Fin.mk_lt_mk.mpr (by decide))
    have h21 : A i2 i1 = 0 :=
      momentMatrix_isUpperTriangular b TF Θ m (Fin.mk_lt_mk.mpr (by decide))
    rw [hrow_eq i2, polyRhsVec_apply, h20, h21, zero_mul, zero_mul, zero_add, zero_add,
      hA_eq 2 2 le_rfl _ _] at h
    simpa [i2] using h
  have hp_mem : p ∈ Polynomial.degreeLE ℝ (m : WithBot ℕ) :=
    Polynomial.mem_degreeLE.mpr
      (Polynomial.degree_le_natDegree.trans (WithBot.coe_le_coe.mpr (hp_deg.le.trans hm)))
  exact ⟨hA11_pos, hA22_pos, hp_deg, hp_mem, hsys, hr0, hr1, hr2⟩

/-- Upper-triangular back-substitution lemma (`thm:polynomial`, lines 477–484): for `m ≥ 2` and
positive moment coefficients `b(u; 0, 0) = 1`, `b(u; 1, 1) > 0`, `b(u; 2, 2) > 0`, solving the
`(m + 1) × (m + 1)` system yields an exact degree-`2` polynomial `p ∈ Polynomial.degreeLE ℝ m`
satisfying the Markov-semigroup rolling-variance consistency identity. -/
theorem polyLinearSystem_exists {m : ℕ} (hm : 2 ≤ m) {b : ℝ → ℕ → ℕ → ℝ} {TF Θ : ℝ} (hΘ : 0 < Θ)
    (hb_cont : ∀ l k : ℕ, l ≤ k → k ≤ 2 → ContinuousOn (fun u ↦ b u l k) (Icc TF (TF + Θ)))
    (hb00 : ∀ u ∈ Icc TF (TF + Θ), b u 0 0 = 1)
    (hb11 : ∀ u ∈ Icc TF (TF + Θ), 0 < b u 1 1) (hb22 : ∀ u ∈ Icc TF (TF + Θ), 0 < b u 2 2) :
    let A := momentMatrix b TF Θ m
    let i0 : Fin (m + 1) := ⟨0, Nat.succ_pos m⟩
    let i1 : Fin (m + 1) := ⟨1, by omega⟩
    let i2 : Fin (m + 1) := ⟨2, by omega⟩
    let a₂ : ℝ := Θ / A i2 i2
    let a₁ : ℝ := -(A i1 i2 * a₂) / A i1 i1
    let a₀ : ℝ := -(A i0 i2 * a₂ + A i0 i1 * a₁) / Θ
    let p : Polynomial ℝ :=
      Polynomial.C a₀ + Polynomial.C a₁ * Polynomial.X + Polynomial.C a₂ * Polynomial.X ^ 2
    0 < A i1 i1 ∧ 0 < A i2 i2 ∧ p.natDegree = 2 ∧ p ∈ Polynomial.degreeLE ℝ (m : WithBot ℕ) ∧
    A *ᵥ polyCoeffVec m p = polyRhsVec Θ m ∧
    (∀ (Q : ℝ → ℝ → Kernel ℝ ℝ), (∀ u ∈ Icc TF (TF + Θ), ∀ k ≤ 2, ∀ x : ℝ,
      twoParamSemigroupOp Q TF u (fun y ↦ y ^ k) x =
        ∑ l ∈ Finset.range (k + 1), b u l k * x ^ l) →
      (∀ u ∈ Icc TF (TF + Θ), ∀ k ≤ 2, ∀ x : ℝ, Integrable (fun y : ℝ ↦ y ^ k) (Q TF u x)) →
      ∀ x : ℝ, rollingVarianceIntegral Q (fun _ y ↦ p.eval y) Θ TF x = Θ * x ^ 2) := by
  intro A i0 i1 i2 a₂ a₁ a₀ p
  obtain ⟨hA11_pos, hA22_pos, hp_deg, hp_mem, hsys, hr0, hr1, hr2⟩ :=
    polyLinearSystem_core hm hΘ hb_cont hb00 hb11 hb22
  have hle : TF ≤ TF + Θ := le_add_of_nonneg_right hΘ.le
  refine ⟨hA11_pos, hA22_pos, hp_deg, hp_mem, hsys, fun Q hQ_mom hQ_int x ↦ ?_⟩
  have hker : ∀ u ∈ Icc TF (TF + Θ), twoParamSemigroupOp Q TF u (fun y ↦ p.eval y) x =
      a₀ * b u 0 0 + a₁ * (b u 0 1 + b u 1 1 * x) +
        a₂ * (b u 0 2 + b u 1 2 * x + b u 2 2 * x ^ 2) := fun u hu ↦ by
    rw [twoParamSemigroupOp_apply]
    simp_rw [show ∀ y : ℝ, p.eval y = a₀ * y ^ 0 + a₁ * y ^ 1 + a₂ * y ^ 2 from
      fun y ↦ by simp [p]]
    have hi01 : Integrable (fun y : ℝ ↦ a₀ * y ^ 0 + a₁ * y ^ 1) (Q TF u x) :=
      ((hQ_int u hu 0 (by omega) x).const_mul a₀).add
        ((hQ_int u hu 1 (by omega) x).const_mul a₁)
    rw [integral_add hi01 ((hQ_int u hu 2 le_rfl x).const_mul a₂),
      integral_add ((hQ_int u hu 0 (by omega) x).const_mul a₀)
        ((hQ_int u hu 1 (by omega) x).const_mul a₁),
      integral_const_mul, integral_const_mul, integral_const_mul]
    have h0 := hQ_mom u hu 0 (by omega) x; have h1 := hQ_mom u hu 1 (by omega) x
    have h2 := hQ_mom u hu 2 le_rfl x
    simp only [twoParamSemigroupOp_apply, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add, pow_zero, pow_one, mul_one] at h0 h1 h2
    simp_rw [pow_zero, pow_one]; rw [h0, h1, h2]
  rw [rollingVarianceIntegral_apply,
    intervalIntegral.integral_congr (fun u hu ↦ hker u (uIcc_of_le hle ▸ hu))]
  have hi : ∀ l k, l ≤ k → k ≤ 2 → IntervalIntegrable (fun u ↦ b u l k) volume TF (TF + Θ) :=
    fun l k hlk hk ↦ (hb_cont l k hlk hk).intervalIntegrable_of_Icc hle
  rw [intervalIntegral.integral_add
      (((hi 0 0 le_rfl (by omega)).const_mul _).add
        (((hi 0 1 (by omega) (by omega)).add ((hi 1 1 le_rfl (by omega)).mul_const _)).const_mul
          _))
      ((((hi 0 2 (by omega) le_rfl).add ((hi 1 2 (by omega) le_rfl).mul_const _)).add
        ((hi 2 2 le_rfl le_rfl).mul_const _)).const_mul _),
    intervalIntegral.integral_add ((hi 0 0 le_rfl (by omega)).const_mul _)
      (((hi 0 1 (by omega) (by omega)).add ((hi 1 1 le_rfl (by omega)).mul_const _)).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hi 0 1 (by omega) (by omega))
      ((hi 1 1 le_rfl (by omega)).mul_const _),
    intervalIntegral.integral_add ((hi 0 2 (by omega) le_rfl).add
      ((hi 1 2 (by omega) le_rfl).mul_const _)) ((hi 2 2 le_rfl le_rfl).mul_const _),
    intervalIntegral.integral_add (hi 0 2 (by omega) le_rfl)
      ((hi 1 2 (by omega) le_rfl).mul_const _),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const]
  linear_combination hr0 + x * hr1 + x ^ 2 * hr2

/-- Conditional-expectation terminal consistency corollary of `polyLinearSystem_exists`
(`thm:polynomial`, lines 477–484): for any adapted process `X` whose conditional moments
satisfy `P[X_u^k \mid ℱ_{T_F}] = \sum_{l \le k} b(u; l, k) X_{T_F}^l`, the back-substitution
polynomial `p` solves `\mathbb{E}[\int_{T_F}^{T_F+\Theta} p(X_u)\,du \mid ℱ_{T_F}] =
\Theta X_{T_F}^2` almost surely. -/
theorem polyLinearSystem_condExp {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) {m : ℕ} (hm : 2 ≤ m)
    {b : ℝ → ℕ → ℕ → ℝ} {TFnn : ℝ≥0} {TF Θ : ℝ} (hTF : (TFnn : ℝ) = TF) (hΘ : 0 < Θ)
    (hb_cont : ∀ l k : ℕ, l ≤ k → k ≤ 2 → ContinuousOn (fun u ↦ b u l k) (Icc TF (TF + Θ)))
    (hb00 : ∀ u ∈ Icc TF (TF + Θ), b u 0 0 = 1)
    (hb11 : ∀ u ∈ Icc TF (TF + Θ), 0 < b u 1 1) (hb22 : ∀ u ∈ Icc TF (TF + Θ), 0 < b u 2 2)
    (hX_sm : StronglyMeasurable[ℱ TFnn] (X TFnn))
    (hX_int : ∀ k ≤ 2, Integrable (fun ω ↦ X TFnn ω ^ k) P)
    (hX_prod : ∀ k ≤ 2, Integrable (fun q : ℝ × Ω ↦ X q.1.toNNReal q.2 ^ k)
      ((volume.restrict (Ioc (TFnn : ℝ) ((TFnn : ℝ) + Θ))).prod P))
    (hce : ∀ u ∈ Ioc (TFnn : ℝ) ((TFnn : ℝ) + Θ), ∀ k ≤ 2,
      P[fun ω ↦ X u.toNNReal ω ^ k | ℱ TFnn] =ᵐ[P]
        fun ω ↦ ∑ l ∈ Finset.range (k + 1), b u l k * X TFnn ω ^ l) :
    let A := momentMatrix b TF Θ m
    let i0 : Fin (m + 1) := ⟨0, Nat.succ_pos m⟩
    let i1 : Fin (m + 1) := ⟨1, by omega⟩
    let i2 : Fin (m + 1) := ⟨2, by omega⟩
    let a₂ : ℝ := Θ / A i2 i2
    let a₁ : ℝ := -(A i1 i2 * a₂) / A i1 i1
    let a₀ : ℝ := -(A i0 i2 * a₂ + A i0 i1 * a₁) / Θ
    let p : Polynomial ℝ :=
      Polynomial.C a₀ + Polynomial.C a₁ * Polynomial.X + Polynomial.C a₂ * Polynomial.X ^ 2
    (fun ω ↦ Θ * X TFnn ω ^ 2) =ᵐ[P]
      P[fun ω' ↦ ∫ u in (TFnn : ℝ)..((TFnn : ℝ) + Θ), p.eval (X u.toNNReal ω') | ℱ TFnn] := by
  intro A i0 i1 i2 a₂ a₁ a₀ p
  obtain ⟨_, _, hp_deg, _, _, hr0, hr1, hr2⟩ :=
    polyLinearSystem_core hm hΘ hb_cont hb00 hb11 hb22
  have hp0 : p.coeff 0 = a₀ := by simp [p]
  have hp1 : p.coeff 1 = a₁ := by simp [p]
  have hp2 : p.coeff 2 = a₂ := by simp [p]
  rw [hTF] at hX_prod hce ⊢
  filter_upwards [condExp_intervalIntegral_poly (ℱ := ℱ) (P := P) hΘ TFnn X 2 p
    (hp_deg ▸ le_rfl) b hb_cont hX_sm hX_int hX_prod hce] with ω hω
  rw [hω]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.zero_le, ↓reduceIte,
    Nat.one_le_ofNat, le_refl, pow_zero, pow_one, mul_one, hp0, hp1, hp2,
    Nat.not_le_of_lt (by decide : 0 < 1), Nat.not_le_of_lt (by decide : 0 < 2),
    Nat.not_le_of_lt (by decide : 1 < 2), add_zero]
  linear_combination -(hr0 + X TFnn ω * hr1 + X TFnn ω ^ 2 * hr2)

/-- **Polynomial consistency theorem (`thm:polynomial`, lines 457–484) for polynomial Itô
diffusions**: deriving `b(u; 0, 0) = 1`, `b(u; 1, 1) > 0`, and `b(u; 2, 2) > 0` via
`polyDiffusionMomentCoeff_props`, `isItoProcess_condExp_moment`, and `lem_tech` yields an exact
degree-`2` polynomial `p ∈ Polynomial.degreeLE ℝ m` solving the terminal consistency equation at
`T_F`. -/
theorem thm_polynomial {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    {m₀ m₁ a₀ a₁ a₂ : ℝ → ℝ} {μ σ : ℝ → ℝ → ℝ} {m : ℕ} (hm : 2 ≤ m)
    {TF : ℝ≥0} {Θ : ℝ} (hΘ : 0 < Θ)
    (hX : IsItoProcess ℱ W P X (fun s ω ↦ μ (s : ℝ) (X s ω)) (fun s ω ↦ σ (s : ℝ) (X s ω)))
    (hcoeff : IsPolynomialDiffusionCoeffs m₀ m₁ a₀ a₁ a₂ μ σ)
    (hm₀ : ContinuousOn m₀ (Icc (TF : ℝ) ((TF : ℝ) + Θ)))
    (hm₁ : ContinuousOn m₁ (Icc (TF : ℝ) ((TF : ℝ) + Θ)))
    (ha₀ : ContinuousOn a₀ (Icc (TF : ℝ) ((TF : ℝ) + Θ)))
    (ha₁ : ContinuousOn a₁ (Icc (TF : ℝ) ((TF : ℝ) + Θ)))
    (ha₂ : ContinuousOn a₂ (Icc (TF : ℝ) ((TF : ℝ) + Θ)))
    (hB1 : BrownianIntegrable ℱ P (fun s ω ↦ σ (s : ℝ) (X s ω)))
    (hB2 : BrownianIntegrable ℱ P (fun s ω ↦ 2 * X s ω * σ (s : ℝ) (X s ω)))
    (hX_int : ∀ s ∈ Icc TF ((TF : ℝ) + Θ).toNNReal, Integrable (X s) P)
    (hX2_int : ∀ s ∈ Icc TF ((TF : ℝ) + Θ).toNNReal, Integrable (fun ω ↦ X s ω ^ 2) P)
    (hX_prod : Integrable (fun q : ℝ × Ω ↦ X q.1.toNNReal q.2)
      ((volume.restrict (Ioc (TF : ℝ) ((TF : ℝ) + Θ))).prod P))
    (hX2_prod : Integrable (fun q : ℝ × Ω ↦ X q.1.toNNReal q.2 ^ 2)
      ((volume.restrict (Ioc (TF : ℝ) ((TF : ℝ) + Θ))).prod P)) :
    let b : ℝ → ℕ → ℕ → ℝ := polyDiffusionMomentCoeff m₀ m₁ a₀ a₁ a₂ (TF : ℝ)
    let A := momentMatrix b (TF : ℝ) Θ m
    let i1 : Fin (m + 1) := ⟨1, by omega⟩
    let i2 : Fin (m + 1) := ⟨2, by omega⟩
    ∃ p ∈ Polynomial.degreeLE ℝ (m : WithBot ℕ),
      p.natDegree = 2 ∧ 0 < A i1 i1 ∧ 0 < A i2 i2 ∧
      A *ᵥ polyCoeffVec m p = polyRhsVec Θ m ∧
      (fun ω ↦ Θ * X TF ω ^ 2) =ᵐ[P]
        P[fun ω' ↦ ∫ u in (TF : ℝ)..((TF : ℝ) + Θ), p.eval (X u.toNNReal ω') | ℱ TF] := by
  intro b A i1 i2
  have := (hX.isFilteredPreBrownian.hasLaw_eval 0).isProbabilityMeasure
  let T : ℝ≥0 := ((TF : ℝ) + Θ).toNNReal
  have hnonneg : 0 ≤ (TF : ℝ) + Θ := by linarith [TF.coe_nonneg, hΘ.le]
  have hT_coe : (T : ℝ) = (TF : ℝ) + Θ := Real.coe_toNNReal _ hnonneg
  have htT : TF ≤ T := (Real.le_toNNReal_iff_coe_le hnonneg).mpr (by linarith [hΘ.le])
  have hm₀' : ContinuousOn m₀ (Icc (TF : ℝ) (T : ℝ)) := hT_coe.symm ▸ hm₀
  have hm₁' : ContinuousOn m₁ (Icc (TF : ℝ) (T : ℝ)) := hT_coe.symm ▸ hm₁
  have ha₀' : ContinuousOn a₀ (Icc (TF : ℝ) (T : ℝ)) := hT_coe.symm ▸ ha₀
  have ha₁' : ContinuousOn a₁ (Icc (TF : ℝ) (T : ℝ)) := hT_coe.symm ▸ ha₁
  have ha₂' : ContinuousOn a₂ (Icc (TF : ℝ) (T : ℝ)) := hT_coe.symm ▸ ha₂
  have hXp' : Integrable (fun q : ℝ × Ω ↦ X q.1.toNNReal q.2)
      ((volume.restrict (Ioc (TF : ℝ) (T : ℝ))).prod P) := hT_coe.symm ▸ hX_prod
  have hX2p' : Integrable (fun q : ℝ × Ω ↦ X q.1.toNNReal q.2 ^ 2)
      ((volume.restrict (Ioc (TF : ℝ) (T : ℝ))).prod P) := hT_coe.symm ▸ hX2_prod
  obtain ⟨hb_cont, hb00, hb11, _⟩ :=
    polyDiffusionMomentCoeff_props (by linarith [hΘ.le]) hm₀ hm₁ ha₀ ha₁ ha₂
  have hb22 : ∀ u ∈ Icc (TF : ℝ) ((TF : ℝ) + Θ), 0 < b u 2 2 := fun u hu ↦ by
    rcases eq_or_lt_of_le hu.1 with rfl | htu
    · have hinit := polyTransitionMatrix_init m₀ m₁ a₀ a₁ a₂ (TF : ℝ)
      have h22 : b (TF : ℝ) 2 2 = 1 := by
        simp only [b, polyDiffusionMomentCoeff_apply, hinit, Matrix.one_apply_eq]
      rw [h22]; exact zero_lt_one
    · have hts : TF ≤ u.toNNReal :=
        (Real.le_toNNReal_iff_coe_le (TF.coe_nonneg.trans hu.1)).mpr hu.1
      have hsT : u.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr (hT_coe ▸ hu.2)
      have hcoe : (u.toNNReal : ℝ) = u := Real.coe_toNNReal u (TF.coe_nonneg.trans hu.1)
      have ⟨hq_deg, hq_pos, _⟩ := lem_tech hX hcoeff htT hm₀' hm₁' ha₀' ha₁' ha₂' hB1 hB2
        hX_int hX2_int hXp' hX2p' hts hsT
      rw [Polynomial.leadingCoeff, hq_deg] at hq_pos
      simpa only [b, polyDiffusionMomentCoeff_apply, hcoe, Polynomial.coeff_add,
        Polynomial.coeff_C, OfNat.ofNat_ne_zero, ↓reduceIte, zero_add,
        Polynomial.coeff_C_mul_X, show (2 : ℕ) ≠ 1 by decide, Polynomial.coeff_C_mul_X_pow]
        using hq_pos
  have hlin := polyLinearSystem_exists hm hΘ hb_cont hb00 hb11 hb22
  have hTF_int : ∀ k ≤ 2, Integrable (fun ω ↦ X TF ω ^ k) P := fun k hk ↦ by
    interval_cases k
    · simp
    · simpa using hX_int TF ⟨le_rfl, htT⟩
    · exact hX2_int TF ⟨le_rfl, htT⟩
  have hTF_prod : ∀ k ≤ 2, Integrable (fun q : ℝ × Ω ↦ X q.1.toNNReal q.2 ^ k)
      ((volume.restrict (Ioc (TF : ℝ) ((TF : ℝ) + Θ))).prod P) := fun k hk ↦ by
    interval_cases k
    · simp
    · simpa using hX_prod
    · exact hX2_prod
  have hce : ∀ u ∈ Ioc (TF : ℝ) ((TF : ℝ) + Θ), ∀ k ≤ 2,
      P[fun ω ↦ X u.toNNReal ω ^ k | ℱ TF] =ᵐ[P]
        fun ω ↦ ∑ l ∈ Finset.range (k + 1), b u l k * X TF ω ^ l := fun u hu k hk ↦ by
    have hts : TF ≤ u.toNNReal :=
      (Real.le_toNNReal_iff_coe_le (TF.coe_nonneg.trans hu.1.le)).mpr hu.1.le
    have hsT : u.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr (hT_coe ▸ hu.2)
    have hcoe : (u.toNNReal : ℝ) = u := Real.coe_toNNReal u (TF.coe_nonneg.trans hu.1.le)
    interval_cases k
    · filter_upwards [EventuallyEq.of_eq (condExp_const (ℱ.le TF) (1 : ℝ) (μ := P))] with ω h0
      simp [b, h0]
    · have h1 := (isItoProcess_condExp_moment hX hcoeff htT hm₀' hm₁' ha₀' ha₁' ha₂' hB1 hB2
        hX_int hX2_int hXp' hX2p' hts hsT).1
      filter_upwards [h1] with ω hω
      simpa only [pow_one, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
        mul_one, b, polyDiffusionMomentCoeff_apply, hcoe] using hω
    · have ⟨_, _, h2⟩ := lem_tech hX hcoeff htT hm₀' hm₁' ha₀' ha₁' ha₂' hB1 hB2
        hX_int hX2_int hXp' hX2p' hts hsT
      filter_upwards [h2] with ω hω
      rw [hω]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
        mul_one, b, polyDiffusionMomentCoeff_apply, hcoe, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
  have hce_p := polyLinearSystem_condExp X hm rfl hΘ hb_cont hb00 hb11 hb22
    (hX.isStronglyPredictable_X.stronglyAdapted TF) hTF_int hTF_prod hce
  exact ⟨_, hlin.2.2.2.1, hlin.2.2.1, hlin.1, hlin.2.1, hlin.2.2.2.2.1, hce_p⟩

/-- **Semigroup version of `thm:polynomial` (`thm:polynomial`, lines 457–484)**: for any
two-parameter Markov semigroup `Q` satisfying `IsPolynomialSemigroup Q TF m` (`m ≥ 2`),
uniquely extracting the transition moment polynomials via `Polynomial.funext` and solving the
upper-triangular system yields an exact degree-`2` polynomial `p ∈ Polynomial.degreeLE ℝ m`
satisfying `rollingVarianceIntegral Q (fun _ y ↦ p.eval y) Θ TF x = Θ * x ^ 2`. -/
theorem thm_polynomial_semigroup {Q : ℝ → ℝ → Kernel ℝ ℝ} {m : ℕ} (hm : 2 ≤ m)
    {TF Θ : ℝ} (hTF : 0 ≤ TF) (hΘ : 0 < Θ) (hQ : IsTwoParamMarkovSemigroup Q)
    (hpoly : IsPolynomialSemigroup Q TF m)
    (hQ_int : ∀ u ∈ Icc TF (TF + Θ), ∀ k ≤ 2, ∀ x : ℝ,
      Integrable (fun y : ℝ ↦ y ^ k) (Q TF u x))
    (hQ_cont : ∀ k ∈ ({1, 2} : Finset ℕ), ∀ x : ℝ,
      ContinuousOn (fun u ↦ twoParamSemigroupOp Q TF u (fun y ↦ y ^ k) x) (Icc TF (TF + Θ)))
    (h11_pos : ∀ u ∈ Icc TF (TF + Θ), ∀ q : Polynomial ℝ, q.natDegree ≤ 1 →
      (∀ x : ℝ, twoParamSemigroupOp Q TF u (fun y ↦ y) x = q.eval x) → 0 < q.coeff 1)
    (h22_pos : ∀ u ∈ Icc TF (TF + Θ), ∀ q : Polynomial ℝ, q.natDegree ≤ 2 →
      (∀ x : ℝ, twoParamSemigroupOp Q TF u (fun y ↦ y ^ 2) x = q.eval x) → 0 < q.coeff 2) :
    ∃ (b : ℝ → ℕ → ℕ → ℝ) (p : Polynomial ℝ),
      p ∈ Polynomial.degreeLE ℝ (m : WithBot ℕ) ∧ p.natDegree = 2 ∧
      (∀ u ∈ Icc TF (TF + Θ), ∀ k ≤ 2, ∀ x : ℝ,
        twoParamSemigroupOp Q TF u (fun y ↦ y ^ k) x =
          ∑ l ∈ Finset.range (k + 1), b u l k * x ^ l) ∧
      (∀ u ∈ Icc TF (TF + Θ), b u 0 0 = 1 ∧ 0 < b u 1 1 ∧ 0 < b u 2 2) ∧
      momentMatrix b TF Θ m *ᵥ polyCoeffVec m p = polyRhsVec Θ m ∧
      ∀ x : ℝ, rollingVarianceIntegral Q (fun _ y ↦ p.eval y) Θ TF x = Θ * x ^ 2 := by
  classical
  have hmem_poly : ∀ u ∈ Icc TF (TF + Θ), ∀ k ≤ 2,
      ∃ q : Polynomial ℝ, q.natDegree ≤ k ∧
        ∀ x : ℝ, twoParamSemigroupOp Q TF u (fun y ↦ y ^ k) x = q.eval x := fun u hu k hk ↦ by
    simpa only [Polynomial.eval_X_pow] using
      (isPolynomialSemigroup_iff.mp hpoly) TF u le_rfl hu.1 k (hk.trans hm)
        (Polynomial.X ^ k) (Polynomial.natDegree_X_pow_le k)
  let q : ℝ → ℕ → Polynomial ℝ := fun u k ↦
    if h : u ∈ Icc TF (TF + Θ) ∧ k ≤ 2 then Classical.choose (hmem_poly u h.1 k h.2) else 0
  have hq_deg : ∀ u ∈ Icc TF (TF + Θ), ∀ k ≤ 2, (q u k).natDegree ≤ k := fun u hu k hk ↦ by
    simp only [q, hu, hk, and_self, ↓reduceDIte]
    exact (Classical.choose_spec (hmem_poly u hu k hk)).1
  have hq_eq : ∀ u ∈ Icc TF (TF + Θ), ∀ k ≤ 2, ∀ x : ℝ,
      twoParamSemigroupOp Q TF u (fun y ↦ y ^ k) x = (q u k).eval x := fun u hu k hk x ↦ by
    simp only [q, hu, hk, and_self, ↓reduceDIte]
    exact (Classical.choose_spec (hmem_poly u hu k hk)).2 x
  let b : ℝ → ℕ → ℕ → ℝ := fun u l k ↦ (q u k).coeff l
  have hb00 : ∀ u ∈ Icc TF (TF + Θ), b u 0 0 = 1 := fun u hu ↦ by
    have _ : IsMarkovKernel (Q TF u) := hQ.isMarkovKernel hTF hu.1
    have h1 : q u 0 = 1 := Polynomial.funext fun x ↦ by
      rw [← hq_eq u hu 0 (by omega) x, twoParamSemigroupOp_apply]
      simp
    simp [b, h1]
  have hb11 : ∀ u ∈ Icc TF (TF + Θ), 0 < b u 1 1 := fun u hu ↦
    h11_pos u hu (q u 1) (hq_deg u hu 1 (by omega)) fun x ↦ by
      simpa only [pow_one] using hq_eq u hu 1 (by omega) x
  have hb22 : ∀ u ∈ Icc TF (TF + Θ), 0 < b u 2 2 := fun u hu ↦
    h22_pos u hu (q u 2) (hq_deg u hu 2 le_rfl) fun x ↦ hq_eq u hu 2 le_rfl x
  have hc1_0 : ∀ u ∈ Icc TF (TF + Θ),
      b u 0 1 = twoParamSemigroupOp Q TF u (fun y ↦ y ^ 1) 0 := fun u hu ↦ by
    rw [hq_eq u hu 1 (by omega) 0,
      Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hq_deg u hu 1 (by omega)))]
    simp [b, Finset.sum_range_succ]
  have hc1_1 : ∀ u ∈ Icc TF (TF + Θ), b u 1 1 =
      twoParamSemigroupOp Q TF u (fun y ↦ y ^ 1) 1 -
        twoParamSemigroupOp Q TF u (fun y ↦ y ^ 1) 0 := fun u hu ↦ by
    rw [hq_eq u hu 1 (by omega) 1, hq_eq u hu 1 (by omega) 0,
      Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hq_deg u hu 1 (by omega))),
      Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hq_deg u hu 1 (by omega)))]
    simp [b, Finset.sum_range_succ]
  have hc2_eq : ∀ u ∈ Icc TF (TF + Θ), ∀ x : ℝ,
      twoParamSemigroupOp Q TF u (fun y ↦ y ^ 2) x = b u 0 2 + b u 1 2 * x + b u 2 2 * x ^ 2 :=
    fun u hu x ↦ by
      rw [hq_eq u hu 2 le_rfl x,
        Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hq_deg u hu 2 le_rfl))]
      simp only [b, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
        mul_one, add_assoc]
  have hb_cont : ∀ l k : ℕ, l ≤ k → k ≤ 2 →
      ContinuousOn (fun u ↦ b u l k) (Icc TF (TF + Θ)) := fun l k hlk hk ↦ by
    have h1 := hQ_cont 1 (by simp)
    have h2 := hQ_cont 2 (by simp)
    interval_cases k <;> interval_cases l
    · exact continuousOn_const.congr fun u hu ↦ hb00 u hu
    · exact (h1 0).congr fun u hu ↦ hc1_0 u hu
    · exact ((h1 1).sub (h1 0)).congr fun u hu ↦ hc1_1 u hu
    · exact (h2 0).congr fun u hu ↦ by simpa using (hc2_eq u hu 0).symm
    · exact ((((continuousOn_const (c := -(3 / 2 : ℝ)).mul (h2 0)).add
        (continuousOn_const (c := (2 : ℝ)).mul (h2 1))).sub
        (continuousOn_const (c := (1 / 2 : ℝ)).mul (h2 2)))).congr fun u hu ↦ by
          have h0 := hc2_eq u hu 0; have hx1 := hc2_eq u hu 1; have hx2 := hc2_eq u hu 2
          simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply]; linarith
    · exact (((continuousOn_const (c := (1 / 2 : ℝ)).mul (h2 0)).sub (h2 1)).add
        (continuousOn_const (c := (1 / 2 : ℝ)).mul (h2 2))).congr fun u hu ↦ by
          have h0 := hc2_eq u hu 0; have hx1 := hc2_eq u hu 1; have hx2 := hc2_eq u hu 2
          simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply]; linarith
  have hmom_b : ∀ u ∈ Icc TF (TF + Θ), ∀ k ≤ 2, ∀ x : ℝ,
      twoParamSemigroupOp Q TF u (fun y ↦ y ^ k) x =
        ∑ l ∈ Finset.range (k + 1), b u l k * x ^ l := fun u hu k hk x ↦ by
    rw [hq_eq u hu k hk x,
      Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hq_deg u hu k hk))]
  have hlin := polyLinearSystem_exists hm hΘ hb_cont hb00 hb11 hb22
  exact ⟨b, _, hlin.2.2.2.1, hlin.2.2.1, hmom_b,
    fun u hu ↦ ⟨hb00 u hu, hb11 u hu, hb22 u hu⟩,
    hlin.2.2.2.2.1, hlin.2.2.2.2.2 Q hmom_b hQ_int⟩

private noncomputable def gaussianStepKernel (v : ℝ≥0) : Kernel ℝ ℝ :=
  (Kernel.id ×ₖ Kernel.const ℝ (gaussianReal 0 v)).map (fun p ↦ p.1 + p.2)

private lemma gaussianStepKernel_apply (v : ℝ≥0) (x : ℝ) :
    gaussianStepKernel v x = gaussianReal x v := by
  rw [gaussianStepKernel, Kernel.map_apply _ (by fun_prop : Measurable fun p : ℝ × ℝ ↦ p.1 + p.2),
    Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply]
  have hconv : ((Measure.dirac x).prod (gaussianReal 0 v)).map (fun p : ℝ × ℝ ↦ p.1 + p.2) =
      (gaussianReal x 0) ∗ (gaussianReal 0 v) := by
    rw [gaussianReal_zero_var]; rfl
  rw [hconv, gaussianReal_conv_gaussianReal, add_zero, zero_add]

private lemma instIsMarkovKernel_gaussianStepKernel (v : ℝ≥0) :
    IsMarkovKernel (gaussianStepKernel v) :=
  Kernel.IsMarkovKernel.map _ (by fun_prop : Measurable fun p : ℝ × ℝ ↦ p.1 + p.2)

private lemma isMarkovSemigroup_gaussianStepKernel :
    IsMarkovSemigroup (fun r : ℝ ↦ gaussianStepKernel r.toNNReal) := by
  refine isMarkovSemigroup_iff.mpr
    ⟨fun r _ ↦ instIsMarkovKernel_gaussianStepKernel r.toNNReal, ?_, fun s hs t ht ↦ ?_⟩
  · ext x s' hs'; simp [gaussianStepKernel_apply, gaussianReal_zero_var, Kernel.id_apply]
  · have _ : IsMarkovKernel (gaussianStepKernel s.toNNReal) :=
      instIsMarkovKernel_gaussianStepKernel _
    have _ : IsMarkovKernel (gaussianStepKernel t.toNNReal) :=
      instIsMarkovKernel_gaussianStepKernel _
    ext x E hE
    rw [Kernel.comp_apply' _ _ _ hE, gaussianStepKernel_apply, gaussianStepKernel_apply,
      Real.toNNReal_add hs ht]
    have hbind : (∫⁻ y, gaussianStepKernel t.toNNReal y E ∂gaussianReal x s.toNNReal) =
        ((gaussianReal x s.toNNReal).prod (gaussianReal 0 t.toNNReal)).map
          (fun p : ℝ × ℝ ↦ p.1 + p.2) E := by
      simp_rw [gaussianStepKernel_apply]
      rw [Measure.map_apply (by fun_prop : Measurable fun p : ℝ × ℝ ↦ p.1 + p.2) hE,
        Measure.prod_apply ((by fun_prop : Measurable fun p : ℝ × ℝ ↦ p.1 + p.2) hE)]
      refine lintegral_congr fun y ↦ ?_
      have hshift := gaussianReal_map_const_add (μ := 0) (v := t.toNNReal) y
      rw [zero_add] at hshift
      rw [← hshift, Measure.map_apply (measurable_const_add y) hE]; rfl
    rw [hbind]
    have hconv : ((gaussianReal x s.toNNReal).prod (gaussianReal 0 t.toNNReal)).map
        (fun p : ℝ × ℝ ↦ p.1 + p.2) =
        (gaussianReal x s.toNNReal) ∗ (gaussianReal 0 t.toNNReal) := rfl
    rw [hconv, gaussianReal_conv_gaussianReal, add_zero]

/-- **Non-vacuous realization of `IsPolynomialSemigroup` and `thm_polynomial_semigroup`**:
for any `TF ≥ 0` and `Θ > 0`, the standard Brownian transition semigroup `Q` satisfies
`IsTwoParamMarkovSemigroup Q`, `IsPolynomialSemigroup Q TF 2` (via
`isPolynomialSemigroup_two_of_polyMoments`), and yields an exact degree-`2` terminal polynomial
`p ∈ Polynomial.degreeLE ℝ 2` via `thm_polynomial_semigroup`. -/
theorem exists_polynomialSemigroup_consistency_witness {TF Θ : ℝ} (hTF : 0 ≤ TF) (hΘ : 0 < Θ) :
    ∃ (Q : ℝ → ℝ → Kernel ℝ ℝ) (p : Polynomial ℝ),
      IsTwoParamMarkovSemigroup Q ∧ IsPolynomialSemigroup Q TF 2 ∧
      p ∈ Polynomial.degreeLE ℝ (2 : WithBot ℕ) ∧ p.natDegree = 2 ∧
      ∀ x : ℝ, rollingVarianceIntegral Q (fun _ y ↦ p.eval y) Θ TF x = Θ * x ^ 2 := by
  let Q : ℝ → ℝ → Kernel ℝ ℝ :=
    twoParamSemigroupOfSemigroup (fun r ↦ gaussianStepKernel r.toNNReal)
  have hQ : IsTwoParamMarkovSemigroup Q :=
    isTwoParamMarkovSemigroup_twoParamSemigroupOfSemigroup isMarkovSemigroup_gaussianStepKernel
  let b₀ : ℝ → ℝ → ℕ → ℕ → ℝ := fun t s l k ↦ match l, k with
    | 0, 0 => 1 | 1, 1 => 1 | 0, 2 => max (s - t) 0 | 2, 2 => 1 | _, _ => 0
  have hQ_int : ∀ t s : ℝ, TF ≤ t → t ≤ s → ∀ k ≤ 2, ∀ x : ℝ,
      Integrable (fun y : ℝ ↦ y ^ k) (Q t s x) := fun t s _ _ k hk x ↦ by
    rw [twoParamSemigroupOfSemigroup_apply, gaussianStepKernel_apply]
    interval_cases k
    · simp
    · simp only [pow_one]
      change Integrable id (gaussianReal x (s - t).toNNReal)
      exact (memLp_id_gaussianReal 1).integrable le_rfl
    · exact (memLp_id_gaussianReal 2).integrable_sq
  have hQ_mom : ∀ t s : ℝ, TF ≤ t → t ≤ s → ∀ k ∈ ({1, 2} : Finset ℕ), ∀ x : ℝ,
      twoParamSemigroupOp Q t s (fun y ↦ y ^ k) x =
        ∑ l ∈ Finset.range (k + 1), b₀ t s l k * x ^ l := fun t s _ _ k hk x ↦ by
    rw [twoParamSemigroupOp_apply, twoParamSemigroupOfSemigroup_apply, gaussianStepKernel_apply]
    rcases Finset.mem_insert.mp hk with rfl | hk2
    · simp only [pow_one, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
        mul_one, b₀, one_mul]
      exact integral_id_gaussianReal
    · rcases Finset.mem_singleton.mp hk2 with rfl
      have hsub := variance_eq_sub (memLp_id_gaussianReal (μ := x) (v := (s - t).toNNReal) 2)
      simp only [Pi.pow_apply, id_eq] at hsub
      rw [variance_id_gaussianReal, integral_id_gaussianReal, Real.coe_toNNReal'] at hsub
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
        mul_one, b₀, zero_mul, one_mul]
      linarith
  have hpoly : IsPolynomialSemigroup Q TF 2 :=
    isPolynomialSemigroup_two_of_polyMoments
      (fun _ _ ht hts ↦ hQ.isMarkovKernel (hTF.trans ht) hts) b₀ hQ_int hQ_mom
  have hQ_cont : ∀ k ∈ ({1, 2} : Finset ℕ), ∀ x : ℝ,
      ContinuousOn (fun u ↦ twoParamSemigroupOp Q TF u (fun y ↦ y ^ k) x) (Icc TF (TF + Θ)) :=
    fun k hk x ↦ by
      have heq : ∀ u ∈ Icc TF (TF + Θ),
          twoParamSemigroupOp Q TF u (fun y ↦ y ^ k) x =
            ∑ l ∈ Finset.range (k + 1), b₀ TF u l k * x ^ l :=
        fun u hu ↦ hQ_mom TF u le_rfl hu.1 k hk x
      refine ContinuousOn.congr ?_ (fun u hu ↦ heq u hu)
      rcases Finset.mem_insert.mp hk with rfl | hk2
      · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, b₀, zero_mul, one_mul,
          pow_one]
        exact continuousOn_const
      · rcases Finset.mem_singleton.mp hk2 with rfl
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, b₀, pow_zero, mul_one,
          pow_one, zero_mul, add_zero, one_mul]
        fun_prop
  have h11_pos : ∀ u ∈ Icc TF (TF + Θ), ∀ q : Polynomial ℝ, q.natDegree ≤ 1 →
      (∀ x : ℝ, twoParamSemigroupOp Q TF u (fun y ↦ y) x = q.eval x) → 0 < q.coeff 1 :=
    fun u hu q hq1 hqx ↦ by
      have h0 : q.eval 0 = 0 := by
        have := hQ_mom TF u le_rfl hu.1 1 (by simp) 0
        rw [← hqx 0]
        simpa [twoParamSemigroupOp_apply, b₀, Finset.sum_range_succ] using this
      have h1 : q.eval 1 = 1 := by
        have := hQ_mom TF u le_rfl hu.1 1 (by simp) 1
        rw [← hqx 1]
        simpa [twoParamSemigroupOp_apply, b₀, Finset.sum_range_succ] using this
      have hq_e : ∀ x : ℝ, q.eval x = q.coeff 0 + q.coeff 1 * x := fun x ↦ by
        have he := Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hq1) x
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
          mul_one] at he
        exact he
      have hc0 : q.coeff 0 = 0 := by
        have := h0; rw [hq_e 0] at this; linarith
      have hc1 : q.coeff 1 = 1 := by
        have := h1; rw [hq_e 1, hc0] at this; linarith
      rw [hc1]; exact zero_lt_one
  have h22_pos : ∀ u ∈ Icc TF (TF + Θ), ∀ q : Polynomial ℝ, q.natDegree ≤ 2 →
      (∀ x : ℝ, twoParamSemigroupOp Q TF u (fun y ↦ y ^ 2) x = q.eval x) → 0 < q.coeff 2 :=
    fun u hu q hq2 hqx ↦ by
      have hf : ∀ x : ℝ, q.eval x = max (u - TF) 0 + x ^ 2 := fun x ↦ by
        have := hQ_mom TF u le_rfl hu.1 2 (by simp) x
        rw [← hqx x, this]
        simp [b₀, Finset.sum_range_succ]
      have hq_e : ∀ x : ℝ, q.eval x = q.coeff 0 + q.coeff 1 * x + q.coeff 2 * x ^ 2 := fun x ↦ by
        have he := Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hq2) x
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
          mul_one] at he
        exact he
      have h0 : q.coeff 0 = max (u - TF) 0 := by
        have := hf 0; rw [hq_e 0] at this; norm_num at this; exact this
      have h1 : q.coeff 0 + q.coeff 1 + q.coeff 2 = max (u - TF) 0 + 1 := by
        have := hf 1; rw [hq_e 1] at this; norm_num at this; exact this
      have h2 : q.coeff 0 + q.coeff 1 * 2 + q.coeff 2 * 4 = max (u - TF) 0 + 4 := by
        have := hf 2; rw [hq_e 2] at this; norm_num at this; exact this
      linarith
  obtain ⟨_, p, hp_mem, hp_deg, _, _, _, hp_rv⟩ :=
    thm_polynomial_semigroup le_rfl hTF hΘ hQ hpoly (fun u hu ↦ hQ_int TF u le_rfl hu.1)
      hQ_cont h11_pos h22_pos
  exact ⟨Q, p, hQ, hpoly, hp_mem, hp_deg, hp_rv⟩

/-- **Remark (`main_after_refactor.tex`, lines 485–489)**: an upper-triangular `(m + 1) × (m + 1)`
matrix `A` (`m ≥ 2`) with nonzero `(0, 0)`, `(1, 1)`, `(2, 2)` diagonal entries and a degree-`≤ 2`
solution `A *ᵥ v₀ = polyRhsVec \Theta m` is singular iff a solution with `v k ≠ 0` (`k > 2`)
exists. -/
theorem thm_polynomial_remark_rank_iff {m : ℕ} (hm : 2 ≤ m) {Θ : ℝ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA_ut : A.IsUpperTriangular)
    (hA00 : A ⟨0, Nat.succ_pos m⟩ ⟨0, Nat.succ_pos m⟩ ≠ 0)
    (hA11 : A ⟨1, by omega⟩ ⟨1, by omega⟩ ≠ 0) (hA22 : A ⟨2, by omega⟩ ⟨2, by omega⟩ ≠ 0)
    (v₀ : Fin (m + 1) → ℝ) (hv₀_sol : A *ᵥ v₀ = polyRhsVec Θ m)
    (hv₀_deg : ∀ k : Fin (m + 1), 2 < (k : ℕ) → v₀ k = 0) :
    ¬ IsUnit A.det ↔ ∃ v : Fin (m + 1) → ℝ,
      A *ᵥ v = polyRhsVec Θ m ∧ ∃ k : Fin (m + 1), 2 < (k : ℕ) ∧ v k ≠ 0 := by
  let i0 : Fin (m + 1) := ⟨0, Nat.succ_pos m⟩
  let i1 : Fin (m + 1) := ⟨1, by omega⟩; let i2 : Fin (m + 1) := ⟨2, by omega⟩
  constructor
  · intro hnot
    obtain ⟨w, hw_ne, hw_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr
      (not_not.mp (isUnit_iff_ne_zero.not.mp hnot))
    have hex_gt : ∃ k : Fin (m + 1), 2 < (k : ℕ) ∧ w k ≠ 0 := by
      by_contra hno; push Not at hno
      have h_row : ∀ r, (A *ᵥ w) r = A r i0 * w i0 + A r i1 * w i1 + A r i2 * w i2 := fun r ↦ by
        rw [Matrix.mulVec, dotProduct, ← Finset.sum_subset (Finset.subset_univ {i0, i1, i2})
          fun k _ hk ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
            have hk2 : 2 < (k : ℕ) := by
              have h0 : (k : ℕ) ≠ 0 := fun h ↦ hk.1 (Fin.ext h)
              have h1 : (k : ℕ) ≠ 1 := fun h ↦ hk.2.1 (Fin.ext h)
              have h2 : (k : ℕ) ≠ 2 := fun h ↦ hk.2.2 (Fin.ext h); omega
            rw [hno k hk2, mul_zero]]
        rw [Finset.sum_insert (by simp [i0, i1, i2, Fin.ext_iff]),
          Finset.sum_insert (by simp [i1, i2, Fin.ext_iff]), Finset.sum_singleton]; ring
      have hw2 : w i2 = 0 := by
        have hr := congrFun hw_ker i2
        rw [h_row i2, hA_ut (Fin.mk_lt_mk.mpr (by decide) : i0 < i2),
          hA_ut (Fin.mk_lt_mk.mpr (by decide) : i1 < i2),
          zero_mul, zero_mul, zero_add, zero_add] at hr
        exact (mul_eq_zero.mp hr).resolve_left hA22
      have hw1 : w i1 = 0 := by
        have hr := congrFun hw_ker i1
        rw [h_row i1, hA_ut (Fin.mk_lt_mk.mpr (by decide) : i0 < i1), hw2, zero_mul, mul_zero,
          zero_add, add_zero] at hr
        exact (mul_eq_zero.mp hr).resolve_left hA11
      have hw0 : w i0 = 0 := by
        have hr := congrFun hw_ker i0
        rw [h_row i0, hw1, hw2, mul_zero, mul_zero, add_zero, add_zero] at hr
        exact (mul_eq_zero.mp hr).resolve_left hA00
      apply hw_ne; ext k
      rcases Nat.lt_trichotomy (k : ℕ) 2 with hk2 | hk2 | hk2
      · rcases show (k : ℕ) = 0 ∨ (k : ℕ) = 1 by omega with h | h
        · exact (Fin.ext h : k = i0) ▸ hw0
        · exact (Fin.ext h : k = i1) ▸ hw1
      · exact (Fin.ext hk2 : k = i2) ▸ hw2
      · exact hno k hk2
    obtain ⟨k, hk2, hwk⟩ := hex_gt
    exact ⟨v₀ + w, by rw [Matrix.mulVec_add, hv₀_sol, hw_ker, add_zero], k, hk2, by
      simp [hv₀_deg k hk2, hwk]⟩
  · rintro ⟨v, hv_sol, k, hk2, hvk⟩ hunit
    exact (isUnit_iff_ne_zero.mp hunit) (Matrix.exists_mulVec_eq_zero_iff.mp
      ⟨v - v₀, fun h0 ↦ hvk (sub_eq_zero.mp (congrFun h0 k) |>.trans (hv₀_deg k hk2)),
        by rw [Matrix.mulVec_sub, hv_sol, hv₀_sol, sub_self]⟩)

private lemma integrable_gbm_pow_prod {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (TF : ℝ≥0) (Θ : ℝ) (k : ℕ) :
    Integrable (fun q : ℝ × Ω ↦ geometricBrownianMotion 1 0 1 W q.1.toNNReal q.2 ^ k)
      ((volume.restrict (Ioc (TF : ℝ) ((TF : ℝ) + Θ))).prod P) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let X := geometricBrownianMotion 1 0 1 W
  let μt : Measure ℝ := volume.restrict (Ioc (TF : ℝ) ((TF : ℝ) + Θ))
  have _ : IsFiniteMeasure μt :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hX_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ X s ω) := hc.mono fun _ hcω ↦ by
    simp only [X, geometricBrownianMotion_def]; fun_prop
  obtain ⟨X', hX'_pred, hX'_ind⟩ := (hW.adapted.stronglyAdapted_geometricBrownianMotion 1 0 1)
    |>.exists_isStronglyPredictable_indist_of_ae_isLeftContinuous
      (hX_cont.mono fun _ h ↦ h.isLeftContinuous)
  have hF_asm : AEStronglyMeasurable (fun q : ℝ × Ω ↦ X q.1.toNNReal q.2 ^ k) (μt.prod P) :=
    (((hX'_pred.mono ℱ.predictable_le_prod).comp_measurable
      (continuous_real_toNNReal.measurable.prodMap measurable_id)).pow k).aestronglyMeasurable.congr
      ((Measure.quasiMeasurePreserving_snd.ae hX'_ind).mono fun ⟨u, _⟩ hω ↦ by
        simp only [Function.comp_apply, Prod.map_apply, id_eq, Function.uncurry_apply_pair,
          Pi.pow_apply]; rw [hω u.toNNReal])
  refine ⟨hF_asm, ?_⟩
  dsimp only [HasFiniteIntegral]; rw [lintegral_prod _ hF_asm.eNorm]
  refine (lintegral_mono_ae ?_).trans_lt (by
    rw [lintegral_const
      (ENNReal.ofReal (Real.exp ((k : ℝ) * ((k : ℝ) - 1) / 2 * ((TF : ℝ) + Θ))))]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top μt univ))
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  have hint_u : Integrable (fun ω ↦ X u.toNNReal ω ^ k) P := by
    simpa only [Real.rpow_natCast] using
      hW.toIsPreBrownianReal.integrable_rpow_geometricBrownianMotion 1 0 1 k u.toNNReal
  have hval : ∫ ω, X u.toNNReal ω ^ k ∂P =
      Real.exp ((k : ℝ) * ((k : ℝ) - 1) / 2 * (u.toNNReal : ℝ)) := by
    simpa only [Real.rpow_natCast, Real.one_rpow, one_mul, mul_zero, zero_add, one_pow, mul_one]
      using hW.toIsPreBrownianReal.integral_rpow_geometricBrownianMotion 1 0 1 k u.toNNReal
  have hnn : ∀ ω, 0 ≤ X u.toNNReal ω ^ k :=
    fun ω ↦ pow_nonneg (geometricBrownianMotion_pos one_pos 0 1 W u.toNNReal ω).le k
  simp_rw [Real.eNorm_eq_ofReal (hnn _)]
  rw [← ofReal_integral_eq_lintegral_ofReal hint_u (.of_forall hnn), hval]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    ((Real.coe_toNNReal u (TF.coe_nonneg.trans hu.1.le)).symm ▸ hu.2) ?_))
  rcases k with _ | k; · norm_num
  · simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]; positivity

/-- **Compiling `README.md#formalization-notes` counterexample for `thm:polynomial` (`m = 3`)**: in
driftless GBM
`X_t = geometricBrownianMotion 1 0 1 W t` (`T_F > 0`, `\Theta > 0`), no polynomial `p` of exact
degree `3` satisfies the consistency equation at `T_F`. -/
theorem erratum_thm_polynomial_exact_deg_three {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {TF : ℝ≥0} (hTF : 0 < (TF : ℝ)) {Θ : ℝ} (hΘ : 0 < Θ) {p : Polynomial ℝ}
    (hp : p.natDegree = 3) :
    let X := geometricBrownianMotion 1 0 1 W
    ¬ ((fun ω ↦ Θ * X TF ω ^ 2) =ᵐ[P]
        P[fun ω' ↦ ∫ u in (TF : ℝ)..((TF : ℝ) + Θ), p.eval (X u.toNNReal ω') | ℱ TF]) := by
  intro X heq
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let b : ℝ → ℕ → ℕ → ℝ := fun u l k ↦
    if l = k then Real.exp (((k : ℝ) * ((k : ℝ) - 1) / 2) * (u - (TF : ℝ))) else 0
  have hb_cont : ∀ l k : ℕ, l ≤ k → k ≤ 3 →
      ContinuousOn (fun u ↦ b u l k) (Icc (TF : ℝ) ((TF : ℝ) + Θ)) := fun l k _ _ ↦ by
    dsimp [b]; split_ifs <;> fun_prop
  have hX_sm : StronglyMeasurable[ℱ TF] (X TF) :=
    hW.adapted.stronglyAdapted_geometricBrownianMotion 1 0 1 TF
  have hX_int : ∀ l ≤ 3, Integrable (fun ω ↦ X TF ω ^ l) P := fun l _ ↦ by
    simpa only [Real.rpow_natCast] using
      hW.toIsPreBrownianReal.integrable_rpow_geometricBrownianMotion 1 0 1 l TF
  have hX_prod : ∀ k ≤ 3, Integrable (fun q : ℝ × Ω ↦ X q.1.toNNReal q.2 ^ k)
      ((volume.restrict (Ioc (TF : ℝ) ((TF : ℝ) + Θ))).prod P) := fun k _ ↦
    integrable_gbm_pow_prod hW hc TF Θ k
  have hce : ∀ u ∈ Ioc (TF : ℝ) ((TF : ℝ) + Θ), ∀ k ≤ 3,
      P[fun ω ↦ X u.toNNReal ω ^ k | ℱ TF] =ᵐ[P]
        fun ω ↦ ∑ l ∈ Finset.range (k + 1), b u l k * X TF ω ^ l := fun u hu k _ ↦ by
    have htu := (Real.le_toNNReal_iff_coe_le (TF.coe_nonneg.trans hu.1.le)).mpr hu.1.le
    have hcoe := Real.coe_toNNReal u (TF.coe_nonneg.trans hu.1.le)
    filter_upwards [hW.condExp_rpow_geometricBrownianMotion 1 0 1 (k : ℝ) htu] with ω hω
    rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun l hl ↦ by
      simp [b, (Finset.mem_range.mp hl).ne]), zero_add]
    simp only [↓reduceIte, b]
    simpa only [Real.rpow_natCast, hcoe, mul_zero, zero_add, one_pow, one_mul, mul_one] using hω
  let c : ℕ → ℝ := fun l ↦ ∑ k ∈ Finset.range 4,
    if l ≤ k then (∫ u in (TF : ℝ)..((TF : ℝ) + Θ), b u l k) * p.coeff k else 0
  let r : Polynomial ℝ := Polynomial.C (c 0) + Polynomial.C (c 1) * Polynomial.X +
    Polynomial.C (c 2 - Θ) * Polynomial.X ^ 2 + Polynomial.C (c 3) * Polynomial.X ^ 3
  have hr_ae : ∀ᵐ ω ∂P, r.eval (X TF ω) = 0 := by
    filter_upwards [heq, condExp_intervalIntegral_poly hΘ TF X 3 p hp.le b hb_cont hX_sm hX_int
      hX_prod hce] with ω h1 h2
    have h3 : Θ * X TF ω ^ 2 = ∑ l ∈ Finset.range 4, c l * X TF ω ^ l := h1.trans h2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h3
    simp only [r, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_pow]; linarith
  let v : ℝ≥0 := NNReal.mk (1 ^ 2) (sq_nonneg 1) * TF
  let m_ln : ℝ := Real.log 1 + (0 - 1 ^ 2 / 2) * (TF : ℝ)
  have hv_ne : v ≠ 0 := fun hv0 ↦ hTF.ne' (by
    simpa [v] using congrArg NNReal.toReal hv0)
  have hr_ln : ∀ᵐ x ∂(logNormalMeasure m_ln v), r.eval x = 0 := by
    rw [← (hW.toIsPreBrownianReal.hasLaw_geometricBrownianMotion one_pos 0 1 TF).map_eq,
      ae_map_iff (p := fun x ↦ r.eval x = 0)
        (hX_sm.mono (ℱ.le TF)).measurable.aemeasurable
        ((measurableSet_singleton 0).preimage r.continuous.measurable)]
    exact hr_ae
  have hr_vol : ∀ i : ℕ, ∃ x ∈ Ioo ((i : ℝ) + 1) ((i : ℝ) + 2), r.eval x = 0 := fun i ↦ by
    have hS_pos : 0 < logNormalMeasure m_ln v (Ioo ((i : ℝ) + 1) ((i : ℝ) + 2)) := by
      rw [logNormalMeasure_eq_withDensity m_ln hv_ne, withDensity_apply _ measurableSet_Ioo,
        setLIntegral_pos_iff (measurable_logNormalPDF m_ln v)]
      rw [inter_comm, inter_eq_left.mpr fun x hx ↦
        (logNormalPDF_pos m_ln hv_ne (by linarith [hx.1, (Nat.cast_nonneg i : (0 : ℝ) ≤ i)])).ne']
      exact Real.volume_Ioo.symm ▸ ENNReal.ofReal_pos.mpr (by linarith)
    by_contra hnone; push Not at hnone
    exact hS_pos.ne' (measure_mono_null (fun x hx ↦ hnone x hx) (ae_iff.mp hr_ln))
  choose xs hxs_mem hxs_root using hr_vol
  have hxs_inj : Function.Injective xs := fun i j hij ↦ by
    by_contra hne; rcases lt_or_gt_of_ne hne with h | h
    · have : (i : ℝ) + 2 ≤ (j : ℝ) + 1 := by exact_mod_cast (by omega : i + 2 ≤ j + 1)
      linarith [(hxs_mem i).2, (hxs_mem j).1]
    · have : (j : ℝ) + 2 ≤ (i : ℝ) + 1 := by exact_mod_cast (by omega : j + 2 ≤ i + 1)
      linarith [(hxs_mem i).1, (hxs_mem j).2]
  have hr_deg : r.natDegree ≤ 3 :=
    (Polynomial.natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_add_le _ _).trans
      (max_le ((Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
        (Polynomial.natDegree_mul_le.trans (by simp))))
        (Polynomial.natDegree_mul_le.trans (by simp))))
      (Polynomial.natDegree_mul_le.trans (by simp)))
  have hr_zero : r = 0 := by
    by_contra hr0
    have hcard : (Finset.image xs {0, 1, 2, 3}).card ≤ r.roots.toFinset.card :=
      Finset.card_le_card fun x hx ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hr0).mpr (hxs_root i))
    rw [Finset.card_image_of_injective _ hxs_inj] at hcard
    have hroots := (Multiset.toFinset_card_le r.roots).trans (Polynomial.card_roots' r)
    have hcard4 : ({0, 1, 2, 3} : Finset ℕ).card = 4 := by decide
    omega
  have hc3_zero : c 3 = 0 := by
    have h := congrArg (fun q : Polynomial ℝ ↦ q.coeff 3) hr_zero
    simpa only [r, Polynomial.coeff_add, Polynomial.coeff_C, OfNat.ofNat_ne_zero, ↓reduceIte,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero, zero_add,
      add_zero, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide] using h
  have hc3_val : c 3 = (∫ u in (TF : ℝ)..((TF : ℝ) + Θ), Real.exp (3 * (u - (TF : ℝ)))) *
      p.coeff 3 := by
    dsimp only [c, b]
    rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun k hk ↦ by
      simp [Nat.not_le.mpr (Finset.mem_range.mp hk)])]
    simp only [zero_add, le_refl, ↓reduceIte]; norm_num
  have hint_pos : 0 < ∫ u in (TF : ℝ)..((TF : ℝ) + Θ), Real.exp (3 * (u - (TF : ℝ))) :=
    intervalIntegral.intervalIntegral_pos_of_pos_on
      ((Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const)))
        |>.intervalIntegrable _ _) (fun _ _ ↦ Real.exp_pos _) (by linarith)
  have hp3_zero := (mul_eq_zero.mp (hc3_val.symm.trans hc3_zero)).resolve_left hint_pos.ne'
  have hp_ne : p ≠ 0 := fun hp0 ↦ by simp [hp0] at hp
  exact (by rw [← hp]; exact Polynomial.leadingCoeff_ne_zero.mpr hp_ne : p.coeff 3 ≠ 0) hp3_zero

private lemma isItoProcess_gbm_unit {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ ω, Continuous (fun t ↦ W t ω)) :
    IsItoProcess ℱ W P (geometricBrownianMotion 1 0 1 W) (fun _ _ ↦ 0)
      (fun t ω ↦ geometricBrownianMotion 1 0 1 W t ω) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hWp : IsStronglyPredictable ℱ W :=
    (show StronglyAdapted ℱ W from fun t ↦ (hW.adapted t).stronglyMeasurable)
      |>.isStronglyPredictable_of_continuous hcW
  let Y : ℝ≥0 → Ω → ℝ := fun t ω ↦ (0 - (1 : ℝ) ^ 2 / 2) * (t : ℝ) + 1 * W t ω
  have hY_ito : IsItoProcess ℱ W P Y (fun _ _ ↦ -((1 : ℝ) ^ 2 / 2)) (fun _ _ ↦ 1) := by
    refine ⟨hW, .of_forall hcW, (((NNReal.continuous_coe.measurable.const_mul
        (0 - (1 : ℝ) ^ 2 / 2)).comp ℱ.measurable_fst_predictable).stronglyMeasurable).add
        (hWp.const_mul 1),
      .of_forall fun ω ↦
        (continuous_const.mul NNReal.continuous_coe).add (continuous_const.mul (hcW ω)),
      stronglyMeasurable_const, .of_forall fun _ _ ↦ integrableOn_const
        (hs := by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top),
      (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const, ?_⟩
    filter_upwards [hW.eval_zero_ae_eq_zero,
      hW.localItoIntegral_const_indist (.of_forall hcW) (ξ := fun _ ↦ 1)
        stronglyMeasurable_const] with ω hW0 hl t
    rw [show Y 0 ω = 0 by simp [Y, hW0], zero_add, setIntegral_const, smul_eq_mul,
      Measure.real_def, nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal, hl t, hW0, sub_zero]
    simp only [Y]; ring
  have hcomp := hY_ito.comp_contDiff (F := Real.exp) Real.contDiff_exp
  rwa [show (fun t ω ↦ Real.exp (Y t ω)) = geometricBrownianMotion 1 0 1 W by
      ext t ω; simp [Y, geometricBrownianMotion_def],
    show (fun t ω ↦ deriv Real.exp (Y t ω) * (-((1 : ℝ) ^ 2 / 2)) +
      (1 / 2 : ℝ) * deriv (deriv Real.exp) (Y t ω) * (1 : ℝ) ^ 2) = fun _ _ ↦ 0 by
      ext t ω; simp only [Real.deriv_exp]; ring,
    show (fun t ω ↦ deriv Real.exp (Y t ω) * (1 : ℝ)) =
      fun t ω ↦ geometricBrownianMotion 1 0 1 W t ω by
      ext t ω; simp [Y, geometricBrownianMotion_def, Real.deriv_exp]] at hcomp

/-- **Non-vacuous realization of `thm_polynomial` (Itô diffusion version)**: driftless GBM
`X_t = geometricBrownianMotion 1 0 1 gluedWienerProcess` on canonical Wiener space
`stdWienerInfinitePi` satisfies every hypothesis of `thm_polynomial` (`m = 2`, `T_F = 0`,
`\Theta = vixHorizon`) and yields an exact degree-`2` consistent terminal polynomial. -/
theorem exists_thm_polynomial_ito_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (W X : ℝ≥0 → Ω → ℝ) (p : Polynomial ℝ),
      Nontrivial Ω ∧
      IsItoProcess ℱ W P X (fun _ _ ↦ 0) (fun s ω ↦ X s ω) ∧
      (∀ t ω, 0 < X t ω) ∧
      p ∈ Polynomial.degreeLE ℝ (2 : WithBot ℕ) ∧ p.natDegree = 2 ∧
      (fun ω ↦ vixHorizon * X 0 ω ^ 2) =ᵐ[P]
        P[fun ω' ↦ ∫ u in (0 : ℝ)..vixHorizon, p.eval (X u.toNNReal ω') | ℱ 0] := by
  have hm : ∀ t : ℝ≥0, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  let ℱ := Filtration.natural gluedWienerProcess hm
  have hW := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm
  let X := geometricBrownianMotion 1 0 1 gluedWienerProcess
  have hX_cont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ X t ω) := fun ω ↦ by
    simp only [X, geometricBrownianMotion_def]
    exact continuous_const.mul (Real.continuous_exp.comp ((continuous_const.mul
      NNReal.continuous_coe).add (continuous_const.mul (continuous_gluedWienerProcess ω))))
  have hX_pred : IsStronglyPredictable ℱ X :=
    (hW.adapted.stronglyAdapted_geometricBrownianMotion 1 0 1).isStronglyPredictable_of_continuous
      hX_cont
  have hX_ito : IsItoProcess ℱ gluedWienerProcess stdWienerInfinitePi X (fun _ _ ↦ 0)
      (fun s ω ↦ X s ω) := isItoProcess_gbm_unit hW continuous_gluedWienerProcess
  have hcoeff : IsPolynomialDiffusionCoeffs (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ ↦ 1) (fun _ _ ↦ 0) (fun _ x ↦ x) :=
    isPolynomialDiffusionCoeffs_iff.mpr ⟨fun _ _ ↦ by ring, fun _ _ ↦ by ring⟩
  have hmem_pow : ∀ (k : ℕ) (T : ℝ≥0),
      Integrable (fun q : ℝ≥0 × (ℕ → C(unitInterval, ℝ)) ↦ X q.1 q.2 ^ k)
        ((Measure.comap NNReal.toReal (volume.restrict (Ioc 0 (T : ℝ)))).prod
          stdWienerInfinitePi) := fun k T ↦ by
    have hprod := integrable_gbm_pow_prod hW (.of_forall continuous_gluedWienerProcess) 0 (T : ℝ) k
    rw [NNReal.coe_zero, zero_add] at hprod
    have hmp : MeasurePreserving (Prod.map NNReal.toReal id)
        ((Measure.comap NNReal.toReal (volume.restrict (Ioc 0 (T : ℝ)))).prod
          stdWienerInfinitePi) ((volume.restrict (Ioc 0 (T : ℝ))).prod stdWienerInfinitePi) := by
      have hfst : MeasurePreserving NNReal.toReal
          (Measure.comap NNReal.toReal (volume.restrict (Ioc 0 (T : ℝ))))
          (volume.restrict (Ioc 0 (T : ℝ))) := by
        refine ⟨NNReal.continuous_coe.measurable, ?_⟩
        ext s hs
        rw [Measure.map_apply NNReal.continuous_coe.measurable hs,
          Measure.comap_apply NNReal.toReal NNReal.coe_injective
            (fun t ht ↦ NNReal.isClosedEmbedding_coe.measurableEmbedding.measurableSet_image.mpr ht)
            _ (NNReal.continuous_coe.measurable hs),
          Measure.restrict_apply
            (NNReal.isClosedEmbedding_coe.measurableEmbedding.measurableSet_image.mpr
              (NNReal.continuous_coe.measurable hs)),
          Measure.restrict_apply hs]
        congr 1; ext x; constructor
        · rintro ⟨⟨y, hy, rfl⟩, hx⟩; exact ⟨hy, hx⟩
        · intro ⟨hxs, hx⟩; exact ⟨⟨x.toNNReal, by rwa [Set.mem_preimage, Real.coe_toNNReal x
            hx.1.le], Real.coe_toNNReal x hx.1.le⟩, hx⟩
      exact hfst.prod (MeasurePreserving.id stdWienerInfinitePi)
    exact (hmp.integrable_comp_of_integrable hprod).congr (.of_forall fun ⟨t, ω⟩ ↦ by
      simp [X, Real.toNNReal_coe])
  have hB1 : BrownianIntegrable ℱ stdWienerInfinitePi (fun s ω ↦ X s ω) :=
    ⟨hX_pred, fun T ↦ (memLp_two_iff_integrable_sq
      (hX_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable).mpr (hmem_pow 2 T)⟩
  have hB2 : BrownianIntegrable ℱ stdWienerInfinitePi (fun s ω ↦ 2 * X s ω * X s ω) :=
    ⟨(hX_pred.const_mul 2).mul hX_pred, fun T ↦ (memLp_two_iff_integrable_sq
      (((hX_pred.const_mul 2).mul hX_pred).mono ℱ.predictable_le_prod).aestronglyMeasurable).mpr
      (((hmem_pow 4 T).const_mul 4).congr (.of_forall fun q ↦ by
        dsimp only [Function.uncurry, Pi.mul_apply]; ring))⟩
  obtain ⟨p, hp_mem, hp_deg, _, _, _, hp_ce⟩ := thm_polynomial (m := 2) le_rfl (TF := 0)
    vixHorizon_pos hX_ito hcoeff continuousOn_const continuousOn_const continuousOn_const
    continuousOn_const continuousOn_const hB1 hB2
    (fun s _ ↦ by simpa only [Real.rpow_one] using
      hW.toIsPreBrownianReal.integrable_rpow_geometricBrownianMotion 1 0 1 1 s)
    (fun s _ ↦ by simpa only [Real.rpow_two] using
      hW.toIsPreBrownianReal.integrable_rpow_geometricBrownianMotion 1 0 1 2 s)
    (by simpa only [pow_one] using
      integrable_gbm_pow_prod hW (.of_forall continuous_gluedWienerProcess) 0 vixHorizon 1)
    (integrable_gbm_pow_prod hW (.of_forall continuous_gluedWienerProcess) 0 vixHorizon 2)
  exact ⟨ℕ → C(unitInterval, ℝ), inferInstance, ℱ, stdWienerInfinitePi, inferInstance,
    gluedWienerProcess, X, p,
    ⟨0, fun _ ↦ ContinuousMap.const unitInterval 1,
      fun h ↦ zero_ne_one (congrArg (fun f : ℕ → C(unitInterval, ℝ) ↦ f 0 0) h)⟩,
    hX_ito, fun t ω ↦ geometricBrownianMotion_pos one_pos 0 1 _ t ω, hp_mem, hp_deg,
    by simpa only [NNReal.coe_zero, zero_add] using hp_ce⟩

end PolynomialTheoremAndErratum


end Papers.arxiv_2608_01479

end
