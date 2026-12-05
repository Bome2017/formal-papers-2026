module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iván Area, "Bernstein-type bases on
   $q$-quadratic lattices and Askey--Wilson\slash $q$-Racah connection coefficients",
   arXiv:2608.04802, https://arxiv.org/abs/2608.04802. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_04802.LatticeCalculus
public import Papers.arxiv_2608_04802.SpectralBernstein
public import Mathlib.Analysis.Complex.Polynomial.Basic

import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Coprime.Basic

/-!
# Spectral Bernstein First-Order Ladder and $q \uparrow 1$ Limit

This module formalizes the first-order ladder classification (Theorem `prop:ladder`) and $q
\uparrow 1$ operator convergence from
Section 4.2 of `arXiv:2608.04802v2` under standard Lean axioms.

## Main declarations

* `spectralBernsteinPoly`: the spectral Bernstein polynomial on $[-1, 1]$ over $\mathbb{C}$.
* `isCoprime_qQuadDivDiff_qQuadAvg_spectralBernstein`: coprimality of $D_x \mathcal{B}^n_k$ and
  $S_x \mathcal{B}^n_k$ in $\mathbb{C}[X]$.
* `spectralBernstein_ladder_iff`, `ladderSolutionSubmodule`, `finrank_ladderSolutionSubmodule`:
  complete classification of first-order ladder pairs $(\sigma, \tau)$ and exact solution-space
  dimension $\max(3 - n, 0)$.
* `classical_bernstein_ladder`, `classical_spectralBernstein_ladder`, `tendsto_qQuadDivDiff_one`,
  `tendsto_qQuadAvg_one`: classical first-order differential ladders and $q \uparrow 1$ limits.

## Source correspondence

`Bernstein_qquadratic_v2.tex`:
* Section 4.2

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_04802

open Polynomial
open scoped Topology

section FirstOrderLadder

private lemma finrank_degreeLE {K : Type*} [Field K] (n : ℕ) :
    Module.finrank K (Polynomial.degreeLE K n) = n + 1 := by
  have h1 := LinearEquiv.finrank_eq (Polynomial.degreeLTEquiv K (n + 1))
  rw [Module.finrank_fin_fun, Polynomial.degreeLT_succ_eq_degreeLE] at h1
  exact h1

private lemma qQuadAvg_def_aux (r : ℂ) (P : ℂ[X]) :
    qQuadAvg r P = P.sum fun n a ↦ C a * qQuadMonoAvg r n := by
  rw [qQuadAvg_def]
  simp_rw [qQuadAvg_X_pow]

private lemma qQuadDivDiff_def_aux (r : ℂ) (P : ℂ[X]) :
    qQuadDivDiff r P = P.sum fun n a ↦ C a * qQuadMonoDivDiff r n := by
  rw [qQuadDivDiff_def]
  simp_rw [qQuadDivDiff_X_pow]

/-- Spectral Bernstein polynomial on `[-1, 1]` over `ℂ`:
$\mathcal{B}^n_k(x) = 2^{-n} \binom{n}{k} (1 + x)^k (1 - x)^{n - k}$. -/
noncomputable def spectralBernsteinPoly (n k : ℕ) : ℂ[X] :=
  affineBernsteinPoly (-1 : ℂ) 1 n k

theorem spectralBernsteinPoly_def (n k : ℕ) :
    spectralBernsteinPoly n k = affineBernsteinPoly (-1 : ℂ) 1 n k := by
  rw [spectralBernsteinPoly]

theorem spectralBernsteinPoly_eq {n k : ℕ} (hk : k ≤ n) :
    spectralBernsteinPoly n k =
      C ((2⁻¹ : ℂ) ^ n * (n.choose k : ℂ)) * (1 + X) ^ k * (1 - X) ^ (n - k) := by
  have hne : (-1 : ℂ) ≠ 1 := by norm_num
  rw [spectralBernsteinPoly_def, affineBernsteinPoly_apply hne hk]
  have h2 : (1 : ℂ) - (-1 : ℂ) = 2 := by norm_num
  have h1p : (X : ℂ[X]) - C (-1 : ℂ) = 1 + X := by
    rw [map_neg, map_one, sub_neg_eq_add, add_comm]
  rw [h2, h1p, map_one, div_eq_mul_inv, inv_pow, mul_comm (n.choose k : ℂ) ((2 ^ n)⁻¹)]

theorem spectralBernsteinPoly_ne_zero {n k : ℕ} (hk : k ≤ n) :
    spectralBernsteinPoly n k ≠ 0 := by
  rw [spectralBernsteinPoly_eq hk]
  have hc : (2⁻¹ : ℂ) ^ n * (n.choose k : ℂ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero n (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne')
  refine mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hc) (pow_ne_zero k ?_)) (pow_ne_zero (n - k) ?_)
  · intro h; exact absurd (congrArg (eval 0) h) (by simp)
  · intro h; exact absurd (congrArg (eval 0) h) (by simp)

theorem natDegree_spectralBernsteinPoly {n k : ℕ} (hk : k ≤ n) :
    (spectralBernsteinPoly n k).natDegree = n := by
  rw [spectralBernsteinPoly_eq hk]
  have hc : (2⁻¹ : ℂ) ^ n * (n.choose k : ℂ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero n (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne')
  have h1p_deg : ((1 + X : ℂ[X]) ^ k).natDegree = k := by
    have hd : (1 + X : ℂ[X]).natDegree = 1 := by rw [add_comm]; exact natDegree_X_add_C 1
    rw [natDegree_pow, hd, mul_one]
  have h1m_deg : ((1 - X : ℂ[X]) ^ (n - k)).natDegree = n - k := by
    have hd : (1 - X : ℂ[X]).natDegree = 1 := by
      have : (1 - X : ℂ[X]) = -(X - C 1) := by rw [map_one]; ring
      rw [this, natDegree_neg, natDegree_X_sub_C]
    rw [natDegree_pow, hd, mul_one]
  have hp1_ne : C ((2⁻¹ : ℂ) ^ n * (n.choose k : ℂ)) * (1 + X) ^ k ≠ 0 :=
    mul_ne_zero (C_ne_zero.mpr hc) (pow_ne_zero k fun h ↦ absurd (congrArg (eval 0) h) (by simp))
  have hp2_ne : (1 - X : ℂ[X]) ^ (n - k) ≠ 0 :=
    pow_ne_zero (n - k) fun h ↦ absurd (congrArg (eval 0) h) (by simp)
  rw [natDegree_mul hp1_ne hp2_ne, natDegree_C_mul hc, h1p_deg, h1m_deg, Nat.add_sub_of_le hk]

theorem eval_spectralBernsteinPoly_eq_zero_iff {n k : ℕ} (hk : k ≤ n) (x : ℂ) :
    (spectralBernsteinPoly n k).eval x = 0 ↔
      (k ≠ 0 ∧ x = -1) ∨ (k ≠ n ∧ x = 1) := by
  rw [spectralBernsteinPoly_eq hk]
  simp only [eval_mul, eval_C, eval_pow, eval_add, eval_sub, eval_one, eval_X]
  have hc : (2⁻¹ : ℂ) ^ n * (n.choose k : ℂ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero n (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne')
  simp only [mul_eq_zero, hc, false_or, pow_eq_zero_iff']
  constructor
  · rintro ((⟨h1, hk0⟩ | ⟨h2, hkn⟩))
    · left; exact ⟨hk0, eq_neg_of_add_eq_zero_right h1⟩
    · right; exact ⟨by omega, (sub_eq_zero.mp h2).symm⟩
  · rintro (⟨hk0, rfl⟩ | ⟨hkn, rfl⟩)
    · left; exact ⟨by ring, hk0⟩
    · right; exact ⟨by ring, by omega⟩

theorem eval_spectralBernsteinPoly_ne_zero_of_ne_pm_one {n k : ℕ} (hk : k ≤ n) {x : ℂ}
    (hxm1 : x ≠ -1) (hx1 : x ≠ 1) :
    (spectralBernsteinPoly n k).eval x ≠ 0 := by
  intro h0
  rw [eval_spectralBernsteinPoly_eq_zero_iff hk] at h0
  rcases h0 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> [exact hxm1 rfl; exact hx1 rfl]

/-- Coprimality `\label{eq:coprime-DS-B}` of `qQuadDivDiff (Real.sqrt q) B` and
`qQuadAvg (Real.sqrt q) B` in `ℂ[X]` for `B = spectralBernsteinPoly n k` when `0 < q < 1`,
`1 ≤ n`, and `k ≤ n`. -/
theorem isCoprime_qQuadDivDiff_qQuadAvg_spectralBernstein {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {n k : ℕ} (_hn : 1 ≤ n) (hk : k ≤ n) :
    IsCoprime (qQuadDivDiff (Real.sqrt q : ℂ) (spectralBernsteinPoly n k))
      (qQuadAvg (Real.sqrt q : ℂ) (spectralBernsteinPoly n k)) := by
  let r : ℂ := (Real.sqrt q : ℂ)
  have hr_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hr_lt1 : Real.sqrt q < 1 := by nlinarith [Real.sq_sqrt hq0.le]
  have hr0 : r ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ]
  intro x0
  simp only [Polynomial.coe_aeval_eq_eval]
  change (qQuadDivDiff r (spectralBernsteinPoly n k)).eval x0 ≠ 0 ∨
    (qQuadAvg r (spectralBernsteinPoly n k)).eval x0 ≠ 0
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨hD0, hS0⟩
  by_cases hbranch : x0 = 1 ∨ x0 = -1
  · have hmu_gt : 1 < (Real.sqrt q + (Real.sqrt q)⁻¹) / 2 := by
      have hpos : 0 < (Real.sqrt q - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hr_lt1.ne)
      have hsq : 2 < Real.sqrt q + (Real.sqrt q)⁻¹ := by
        have hmul : Real.sqrt q * (Real.sqrt q)⁻¹ = 1 := mul_inv_cancel₀ hr_pos.ne'
        have hlin : (Real.sqrt q - 1) ^ 2 * (Real.sqrt q)⁻¹ > 0 :=
          mul_pos hpos (inv_pos.mpr hr_pos)
        nlinarith [mul_inv_cancel₀ hr_pos.ne']
      linarith
    let muhat : ℂ := (r + r⁻¹) / 2
    have hmu_re : muhat.re = (Real.sqrt q + (Real.sqrt q)⁻¹) / 2 := by
      simp [muhat, r]
    have hmu_ne1 : muhat ≠ 1 := fun h ↦ by
      have hre := congrArg Complex.re h
      rw [hmu_re, Complex.one_re] at hre; linarith
    have hmu_nem1 : muhat ≠ -1 := fun h ↦ by
      have hre := congrArg Complex.re h
      rw [hmu_re, Complex.neg_re, Complex.one_re] at hre; linarith
    rcases hbranch with rfl | rfl
    · have hSval : (qQuadAvg r (spectralBernsteinPoly n k)).eval 1 =
          (spectralBernsteinPoly n k).eval muhat := by
        rw [← joukowsky_one (K := ℂ), eval_qQuadAvg_joukowsky hr0 _ one_ne_zero, mul_one, one_div,
          joukowsky_inv, ← two_mul, mul_div_cancel_left₀ _ two_ne_zero, joukowsky_def]
      rw [hSval] at hS0
      exact eval_spectralBernsteinPoly_ne_zero_of_ne_pm_one hk hmu_nem1 hmu_ne1 hS0
    · have hSval : (qQuadAvg r (spectralBernsteinPoly n k)).eval (-1) =
          (spectralBernsteinPoly n k).eval (-muhat) := by
        rw [← joukowsky_neg_one (K := ℂ), eval_qQuadAvg_joukowsky hr0 _ (by norm_num),
          mul_neg_one, neg_div, joukowsky_neg, joukowsky_neg, one_div, joukowsky_inv, ← two_mul,
          mul_div_cancel_left₀ _ two_ne_zero, joukowsky_def]
      rw [hSval] at hS0
      exact eval_spectralBernsteinPoly_ne_zero_of_ne_pm_one hk
        (fun h ↦ hmu_ne1 (neg_inj.mp h)) (fun h ↦ hmu_nem1 (neg_eq_iff_eq_neg.mp h)) hS0
  · obtain ⟨z, hz0, rfl⟩ := exists_joukowsky_eq x0
    have hD_eval := eval_qQuadDivDiff_joukowsky hr0 (spectralBernsteinPoly n k) hz0
    rw [hD0, zero_mul] at hD_eval
    have hS_eval := eval_qQuadAvg_joukowsky hr0 (spectralBernsteinPoly n k) hz0
    rw [hS0] at hS_eval
    have hBm : (spectralBernsteinPoly n k).eval (joukowsky (r * z)) = 0 ∧
        (spectralBernsteinPoly n k).eval (joukowsky (z / r)) = 0 := by
      have h1 : (spectralBernsteinPoly n k).eval (joukowsky (r * z)) -
          (spectralBernsteinPoly n k).eval (joukowsky (z / r)) = 0 := hD_eval.symm
      have h2 : (spectralBernsteinPoly n k).eval (joukowsky (r * z)) +
          (spectralBernsteinPoly n k).eval (joukowsky (z / r)) = 0 := by
        have := congrArg (· * 2) hS_eval.symm
        rw [div_mul_cancel₀ _ two_ne_zero, zero_mul] at this; exact this
      exact ⟨by linear_combination (h1 + h2) / 2, by linear_combination (h2 - h1) / 2⟩
    have hB_pm : ∀ w : ℂ, w ≠ 0 → (spectralBernsteinPoly n k).eval (joukowsky w) = 0 →
        w = 1 ∨ w = -1 := by
      intro w hw0 hw
      rw [eval_spectralBernsteinPoly_eq_zero_iff hk] at hw
      rcases hw with ⟨_, hj⟩ | ⟨_, hj⟩
      · right; exact (joukowsky_eq_neg_one_iff hw0).mp hj
      · left; exact (joukowsky_eq_one_iff hw0).mp hj
    have h1 := hB_pm (r * z) (mul_ne_zero hr0 hz0) hBm.1
    have h2 := hB_pm (z / r) (div_ne_zero hz0 hr0) hBm.2
    have hq_pm : (q : ℂ) = 1 ∨ (q : ℂ) = -1 := by
      have hqeq : (q : ℂ) = (r * z) / (z / r) := by
        have hsq : r ^ 2 = (q : ℂ) := by
          have : (Real.sqrt q : ℂ) ^ 2 = ((Real.sqrt q ^ 2 : ℝ) : ℂ) := by push_cast; rfl
          rw [show r = (Real.sqrt q : ℂ) from rfl, this, Real.sq_sqrt hq0.le]
        rw [← hsq]; field_simp [hr0, hz0]
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
        [left; right; right; left] <;> (rw [hqeq, h1, h2]; norm_num)
    rcases hq_pm with h | h
    · have : q = 1 := by exact_mod_cast h
      linarith
    · have : q = -1 := by exact_mod_cast h
      linarith

/-- Complete solution classification in Theorem `prop:ladder`:
for `0 < q < 1`, `1 ≤ n`, `k ≤ n`, a pair `(σ, τ) ∈ ℂ[X] × ℂ[X]` with `deg σ ≤ 2`, `deg τ ≤ 1`
satisfies `σ * D_x B = τ * S_x B` iff `(σ, τ) = (h * S_x B, h * D_x B)` for some `h ∈ ℂ[X]` with
`h = 0 ∨ h.natDegree + n ≤ 2`. -/
theorem spectralBernstein_ladder_iff {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) (σ τ : ℂ[X]) :
    (σ.degree ≤ 2 ∧ τ.degree ≤ 1 ∧
        σ * qQuadDivDiff (Real.sqrt q : ℂ) (spectralBernsteinPoly n k) =
          τ * qQuadAvg (Real.sqrt q : ℂ) (spectralBernsteinPoly n k)) ↔
      ∃ h : ℂ[X], (h = 0 ∨ h.natDegree + n ≤ 2) ∧
        σ = h * qQuadAvg (Real.sqrt q : ℂ) (spectralBernsteinPoly n k) ∧
        τ = h * qQuadDivDiff (Real.sqrt q : ℂ) (spectralBernsteinPoly n k) := by
  set B := spectralBernsteinPoly n k
  set r : ℂ := (Real.sqrt q : ℂ)
  have hr_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hr_ne1 : Real.sqrt q ≠ 1 := by nlinarith [Real.sq_sqrt hq0.le]
  have hB_deg : B.natDegree = n := natDegree_spectralBernsteinPoly hk
  have hS_deg : (qQuadAvg r B).degree = (n : WithBot ℕ) := by
    rw [degree_qQuadAvg hr_pos hr_ne1 B, degree_eq_natDegree (spectralBernsteinPoly_ne_zero hk),
      hB_deg]
  have hD_deg : (qQuadDivDiff r B).degree = ((n - 1 : ℕ) : WithBot ℕ) := by
    rw [degree_qQuadDivDiff hr_pos hr_ne1 (by omega), hB_deg]
  have hS_ne : qQuadAvg r B ≠ 0 := fun h0 ↦ by
    rw [h0, degree_zero] at hS_deg; exact absurd hS_deg (by simp)
  have hcop : IsCoprime (qQuadDivDiff r B) (qQuadAvg r B) :=
    isCoprime_qQuadDivDiff_qQuadAvg_spectralBernstein hq0 hq1 hn hk
  constructor
  · rintro ⟨hσ_deg, _, heq⟩
    rcases hcop.symm.dvd_of_dvd_mul_right ⟨τ, by rw [heq, mul_comm]⟩ with ⟨h, rfl⟩
    have hτ_eq : τ = h * qQuadDivDiff r B := by
      have hmul : qQuadAvg r B * (h * qQuadDivDiff r B) = qQuadAvg r B * τ := by
        calc
          qQuadAvg r B * (h * qQuadDivDiff r B) = (qQuadAvg r B * h) * qQuadDivDiff r B := by
            ring
          _ = τ * qQuadAvg r B := heq
          _ = qQuadAvg r B * τ := mul_comm _ _
      exact (mul_left_cancel₀ hS_ne hmul).symm
    refine ⟨h, ?_, mul_comm _ _, hτ_eq⟩
    by_cases hh0 : h = 0
    · exact Or.inl hh0
    · right
      have hdeg_mul : (qQuadAvg r B * h).degree = (n : WithBot ℕ) + (h.natDegree : WithBot ℕ) := by
        rw [degree_mul, hS_deg, degree_eq_natDegree hh0]
      rw [hdeg_mul] at hσ_deg
      norm_cast at hσ_deg; omega
  · rintro ⟨h, hh_bound, rfl, rfl⟩
    refine ⟨?_, ?_, by ring⟩
    · rcases hh_bound with rfl | hh_nat
      · simp
      · refine (degree_mul_le _ _).trans ?_
        rw [hS_deg]
        exact (add_le_add degree_le_natDegree le_rfl).trans (by norm_cast)
    · rcases hh_bound with rfl | hh_nat
      · simp
      · refine (degree_mul_le _ _).trans ?_
        rw [hD_deg]
        exact (add_le_add degree_le_natDegree le_rfl).trans (by norm_cast; omega)

/-- Submodule of first-order ladder solutions
`{(σ, τ) ∈ degreeLE ℂ 2 × degreeLE ℂ 1 | σ * D_x B = τ * S_x B}`. -/
noncomputable def ladderSolutionSubmodule (q : ℝ) (n k : ℕ) :
    Submodule ℂ (Polynomial.degreeLE ℂ 2 × Polynomial.degreeLE ℂ 1) where
  carrier := {p | (p.1 : ℂ[X]) * qQuadDivDiff (Real.sqrt q : ℂ) (spectralBernsteinPoly n k) =
    (p.2 : ℂ[X]) * qQuadAvg (Real.sqrt q : ℂ) (spectralBernsteinPoly n k)}
  add_mem' {p₁ p₂} hp₁ hp₂ := by
    change ((p₁.1 : ℂ[X]) + (p₂.1 : ℂ[X])) * _ = ((p₁.2 : ℂ[X]) + (p₂.2 : ℂ[X])) * _
    rw [add_mul, add_mul, hp₁, hp₂]
  zero_mem' := by change (0 : ℂ[X]) * _ = (0 : ℂ[X]) * _; rw [zero_mul, zero_mul]
  smul_mem' c {p} hp := by
    change (c • (p.1 : ℂ[X])) * _ = (c • (p.2 : ℂ[X])) * _
    have hs1 : c • (p.1 : ℂ[X]) = C c * (p.1 : ℂ[X]) := Algebra.smul_def c _
    have hs2 : c • (p.2 : ℂ[X]) = C c * (p.2 : ℂ[X]) := Algebra.smul_def c _
    rw [hs1, hs2, mul_assoc, mul_assoc, hp]

theorem mem_ladderSolutionSubmodule {q : ℝ} {n k : ℕ}
    {p : Polynomial.degreeLE ℂ 2 × Polynomial.degreeLE ℂ 1} :
    p ∈ ladderSolutionSubmodule q n k ↔
      (p.1 : ℂ[X]) * qQuadDivDiff (Real.sqrt q : ℂ) (spectralBernsteinPoly n k) =
        (p.2 : ℂ[X]) * qQuadAvg (Real.sqrt q : ℂ) (spectralBernsteinPoly n k) := by
  rfl

/-- Dimension formula of Theorem `prop:ladder`:
`finrank ℂ (ladderSolutionSubmodule q n k) = max (3 - n) 0`. -/
theorem finrank_ladderSolutionSubmodule {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    Module.finrank ℂ (ladderSolutionSubmodule q n k) = Int.toNat (max (3 - (n : ℤ)) 0) := by
  set B := spectralBernsteinPoly n k
  set r : ℂ := (Real.sqrt q : ℂ)
  have hr_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hr_ne1 : Real.sqrt q ≠ 1 := by nlinarith [Real.sq_sqrt hq0.le]
  have hS_ne : qQuadAvg r B ≠ 0 := fun h0 ↦ by
    have hdeg := degree_qQuadAvg hr_pos hr_ne1 B
    rw [h0, degree_zero, degree_eq_natDegree (spectralBernsteinPoly_ne_zero hk)] at hdeg
    exact absurd hdeg (by simp)
  by_cases hn3 : 3 ≤ n
  · have hbot : ladderSolutionSubmodule q n k = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro p hp
      obtain ⟨h, hh_bound, hσ, hτ⟩ :=
        (spectralBernstein_ladder_iff hq0 hq1 hn hk (p.1 : ℂ[X]) (p.2 : ℂ[X])).mp
          ⟨mem_degreeLE.mp p.1.2, mem_degreeLE.mp p.2.2, mem_ladderSolutionSubmodule.mp hp⟩
      rcases hh_bound with rfl | hh_nat
      · ext <;> simp [hσ, hτ]
      · omega
    rw [hbot, finrank_bot, max_eq_right (by omega)]; rfl
  · have hn_le2 : n ≤ 2 := by omega
    let m : ℕ := 2 - n
    let φ : Polynomial.degreeLE ℂ m →ₗ[ℂ]
        (Polynomial.degreeLE ℂ 2 × Polynomial.degreeLE ℂ 1) :=
      { toFun := fun h ↦
          (⟨(h : ℂ[X]) * qQuadAvg r B, mem_degreeLE.mpr (by
              have hS_deg : (qQuadAvg r B).degree = (n : WithBot ℕ) := by
                rw [degree_qQuadAvg hr_pos hr_ne1 B,
                  degree_eq_natDegree (spectralBernsteinPoly_ne_zero hk),
                  natDegree_spectralBernsteinPoly hk]
              refine (degree_mul_le _ _).trans ?_
              rw [hS_deg]
              exact (add_le_add (mem_degreeLE.mp h.2) le_rfl).trans (by norm_cast; omega))⟩,
           ⟨(h : ℂ[X]) * qQuadDivDiff r B, mem_degreeLE.mpr (by
              have hD_deg : (qQuadDivDiff r B).degree = ((n - 1 : ℕ) : WithBot ℕ) := by
                rw [degree_qQuadDivDiff hr_pos hr_ne1
                    (by rw [natDegree_spectralBernsteinPoly hk]; omega),
                  natDegree_spectralBernsteinPoly hk]
              refine (degree_mul_le _ _).trans ?_
              rw [hD_deg]
              exact (add_le_add (mem_degreeLE.mp h.2) le_rfl).trans (by norm_cast; omega))⟩)
        map_add' := fun h₁ h₂ ↦ by ext <;> simp [add_mul]
        map_smul' := fun c h ↦ by ext <;> simp }
    have hinj : Function.Injective φ := fun h₁ h₂ heq ↦ by
      have h1 := congrArg (fun p : Polynomial.degreeLE ℂ 2 × Polynomial.degreeLE ℂ 1 ↦
        (p.1 : ℂ[X])) heq
      dsimp [φ] at h1
      exact Subtype.ext (mul_right_cancel₀ hS_ne h1)
    have hrange : LinearMap.range φ = ladderSolutionSubmodule q n k := by
      ext p
      simp only [LinearMap.mem_range, mem_ladderSolutionSubmodule]
      constructor
      · rintro ⟨h, rfl⟩; dsimp [φ]; ring
      · intro hp
        obtain ⟨h, hh_bound, hσ, hτ⟩ :=
          (spectralBernstein_ladder_iff hq0 hq1 hn hk (p.1 : ℂ[X]) (p.2 : ℂ[X])).mp
            ⟨mem_degreeLE.mp p.1.2, mem_degreeLE.mp p.2.2, hp⟩
        have hh_deg : h ∈ Polynomial.degreeLE ℂ m := by
          rw [mem_degreeLE]
          rcases hh_bound with rfl | hh_nat
          · simp
          · refine degree_le_natDegree.trans (WithBot.coe_le_coe.mpr ?_)
            change h.natDegree ≤ 2 - n; omega
        refine ⟨⟨h, hh_deg⟩, Prod.ext ?_ ?_⟩
        · exact Subtype.ext hσ.symm
        · exact Subtype.ext hτ.symm
    rw [← hrange, LinearMap.finrank_range_of_inj hinj, finrank_degreeLE]
    have hmax : Int.toNat (max (3 - (n : ℤ)) 0) = m + 1 := by omega
    exact hmax.symm

theorem finrank_ladderSolutionSubmodule_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {k : ℕ} (hk : k ≤ 1) :
    Module.finrank ℂ (ladderSolutionSubmodule q 1 k) = 2 := by
  simpa using finrank_ladderSolutionSubmodule hq0 hq1 le_rfl hk

theorem finrank_ladderSolutionSubmodule_two {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {k : ℕ} (hk : k ≤ 2) :
    Module.finrank ℂ (ladderSolutionSubmodule q 2 k) = 1 := by
  simpa using finrank_ladderSolutionSubmodule hq0 hq1 (by omega) hk

theorem finrank_ladderSolutionSubmodule_of_three_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {n k : ℕ} (hn : 3 ≤ n) (hk : k ≤ n) :
    Module.finrank ℂ (ladderSolutionSubmodule q n k) = 0 := by
  have h := finrank_ladderSolutionSubmodule hq0 hq1 (by omega : 1 ≤ n) hk
  have h0 : max (3 - (n : ℤ)) 0 = 0 := max_eq_right (by omega)
  simpa [h0] using h

theorem ladderSolutionSubmodule_eq_bot_of_three_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {n k : ℕ} (hn : 3 ≤ n) (hk : k ≤ n) :
    ladderSolutionSubmodule q n k = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro p hp
  obtain ⟨h, hh_bound, hσ, hτ⟩ :=
    (spectralBernstein_ladder_iff hq0 hq1 (by omega : 1 ≤ n) hk
      (p.1 : ℂ[X]) (p.2 : ℂ[X])).mp
      ⟨mem_degreeLE.mp p.1.2, mem_degreeLE.mp p.2.2, mem_ladderSolutionSubmodule.mp hp⟩
  rcases hh_bound with rfl | hh_nat
  · ext <;> simp [hσ, hτ]
  · omega

/-! #### Classical `q ↑ 1` ladder identities and operator convergence -/

/-- Classical Bernstein first-order ladder on `[0, 1]` (Theorem `prop:ladder`):
`X * (1 - X) * (bernsteinPolynomial K n k)' = (C k - C n * X) * bernsteinPolynomial K n k`. -/
theorem classical_bernstein_ladder {K : Type*} [Field K] (n : ℕ) {k : ℕ} (hk : k ≤ n) :
    X * (1 - X) * (bernsteinPolynomial K n k).derivative =
      (C (k : K) - C (n : K) * X) * bernsteinPolynomial K n k := by
  rw [bernsteinPolynomial]
  have hd : ((n.choose k : K[X]) * X ^ k * (1 - X) ^ (n - k)).derivative =
      (n.choose k : K[X]) *
        ((k : K[X]) * X ^ (k - 1) * (1 - X) ^ (n - k) -
          X ^ k * ((n - k : ℕ) : K[X]) * (1 - X) ^ (n - k - 1)) := by
    simp only [derivative_mul, derivative_natCast, zero_mul, zero_add, derivative_pow,
      derivative_X, mul_one, derivative_sub, derivative_one, zero_sub, mul_neg]
    simp only [map_natCast]; ring
  rw [hd]
  rcases k with _ | k
  · rcases n with _ | n
    · simp
    · simp only [Nat.cast_zero, C_0, zero_sub, zero_mul, pow_zero, mul_one, Nat.sub_zero,
        Nat.add_sub_cancel]
      rw [show (1 - X : K[X]) ^ (n + 1) = (1 - X) * (1 - X) ^ n by ring,
        ← map_natCast C (n + 1)]
      push_cast; ring
  · by_cases hkn : k + 1 = n
    · subst hkn
      simp only [Nat.sub_self, pow_zero, mul_one, Nat.add_sub_cancel, Nat.cast_zero, mul_zero,
        map_natCast]
      ring
    · have hlt : k + 1 < n := lt_of_le_of_ne hk hkn
      have hk1 : k + 1 - 1 = k := Nat.add_sub_cancel k 1
      have hnk : n - (k + 1) = (n - (k + 1) - 1) + 1 := by omega
      have hpowX : (X : K[X]) * X ^ k = X ^ (k + 1) := by ring
      have hpow1X : (1 - X : K[X]) * (1 - X) ^ (n - (k + 1) - 1) =
          (1 - X) ^ (n - (k + 1)) := by
        conv_rhs => rw [hnk]
        ring
      have hcast : ((n - (k + 1) : ℕ) : K[X]) = (n : K[X]) - ((k + 1 : ℕ) : K[X]) := by
        rw [Nat.cast_sub hk]
      rw [hk1]
      calc
        X * (1 - X) * ((n.choose (k + 1) : K[X]) *
            (((k + 1 : ℕ) : K[X]) * X ^ k * (1 - X) ^ (n - (k + 1)) -
              X ^ (k + 1) * ((n - (k + 1) : ℕ) : K[X]) * (1 - X) ^ (n - (k + 1) - 1)))
            = (n.choose (k + 1) : K[X]) *
                (((k + 1 : ℕ) : K[X]) * (X * X ^ k) * (1 - X) * (1 - X) ^ (n - (k + 1)) -
                  X * X ^ (k + 1) * ((n - (k + 1) : ℕ) : K[X]) *
                    ((1 - X) * (1 - X) ^ (n - (k + 1) - 1))) := by ring
        _ = (((k + 1 : ℕ) : K[X]) * (1 - X) - ((n - (k + 1) : ℕ) : K[X]) * X) *
              ((n.choose (k + 1) : K[X]) * X ^ (k + 1) * (1 - X) ^ (n - (k + 1))) := by
            rw [hpowX, hpow1X]; ring
        _ = (C ((k + 1 : ℕ) : K) - C (n : K) * X) *
              ((n.choose (k + 1) : K[X]) * X ^ (k + 1) * (1 - X) ^ (n - (k + 1))) := by
            rw [hcast, map_natCast C, map_natCast C]; ring
        _ = _ := by push_cast; rfl

/-- Classical spectral Bernstein first-order ladder on `[-1, 1]` (Theorem `prop:ladder`):
`(1 - X ^ 2) * (spectralBernsteinPoly n k)'` equals
`(C (2 * k - n) - C n * X) * spectralBernsteinPoly n k`. -/
theorem classical_spectralBernstein_ladder (n : ℕ) {k : ℕ} (hk : k ≤ n) :
    (1 - X ^ 2) * (spectralBernsteinPoly n k).derivative =
      (C (2 * (k : ℂ) - (n : ℂ)) - C (n : ℂ) * X) * spectralBernsteinPoly n k := by
  have hcomp : spectralBernsteinPoly n k =
      (bernsteinPolynomial ℂ n k).comp (C (2⁻¹ : ℂ) * (X + 1)) := by
    have harg : (C ((1 : ℂ) - (-1 : ℂ))⁻¹ * (X - C (-1 : ℂ)) : ℂ[X]) =
        C (2⁻¹ : ℂ) * (X + 1) := by
      rw [show (1 : ℂ) - (-1 : ℂ) = 2 by norm_num, map_neg, map_one, sub_neg_eq_add,
        add_comm (X : ℂ[X]) 1]
    rw [spectralBernsteinPoly_def, affineBernsteinPoly_def, harg]
  have hderiv : (spectralBernsteinPoly n k).derivative =
      C (2⁻¹ : ℂ) * ((bernsteinPolynomial ℂ n k).derivative).comp (C (2⁻¹ : ℂ) * (X + 1)) := by
    rw [hcomp, derivative_comp]
    have hd : (C (2⁻¹ : ℂ) * (X + 1)).derivative = C (2⁻¹ : ℂ) := by simp
    rw [hd, mul_comm]
  have hid := congrArg (fun p : ℂ[X] ↦ p.comp (C (2⁻¹ : ℂ) * (X + 1)))
    (classical_bernstein_ladder (K := ℂ) n hk)
  simp only [mul_comp, sub_comp, one_comp, X_comp, C_comp] at hid
  rw [← hcomp] at hid
  have hquad : (1 - X ^ 2 : ℂ[X]) =
      C (4 : ℂ) * (C (2⁻¹ : ℂ) * (X + 1) * (1 - C (2⁻¹ : ℂ) * (X + 1))) := by
    have hs : C (2⁻¹ : ℂ) * (X + 1) * (1 - C (2⁻¹ : ℂ) * (X + 1)) =
        C (4⁻¹ : ℂ) * (1 - X ^ 2) := by
      have h2inv : C (2⁻¹ : ℂ) * C (2⁻¹ : ℂ) = C (4⁻¹ : ℂ) := by
        rw [← C_mul]; norm_num
      calc
        C (2⁻¹ : ℂ) * (X + 1) * (1 - C (2⁻¹ : ℂ) * (X + 1))
            = C (2⁻¹ : ℂ) * (X + 1) - (C (2⁻¹ : ℂ) * C (2⁻¹ : ℂ)) * (X + 1) ^ 2 := by ring
        _ = C (2⁻¹ : ℂ) * (X + 1) - C (4⁻¹ : ℂ) * (X + 1) ^ 2 := by rw [h2inv]
        _ = (C (2⁻¹ : ℂ) - C (4⁻¹ : ℂ) - C (4⁻¹ : ℂ) * X) * (X + 1) := by ring
        _ = (C (4⁻¹ : ℂ) - C (4⁻¹ : ℂ) * X) * (X + 1) := by
              rw [← C_sub, show (2⁻¹ : ℂ) - 4⁻¹ = 4⁻¹ by norm_num]
        _ = C (4⁻¹ : ℂ) * (1 - X ^ 2) := by ring
    rw [hs, ← mul_assoc, ← C_mul, show (4 : ℂ) * 4⁻¹ = 1 by norm_num, C_1, one_mul]
  have hlin : (C (2 * (k : ℂ) - (n : ℂ)) - C (n : ℂ) * X) =
      C (2 : ℂ) * (C (k : ℂ) - C (n : ℂ) * (C (2⁻¹ : ℂ) * (X + 1))) := by
    have h2inv : C (2 : ℂ) * C (2⁻¹ : ℂ) = 1 := by rw [← C_mul]; norm_num
    calc
      C (2 * (k : ℂ) - (n : ℂ)) - C (n : ℂ) * X
          = C (2 * (k : ℂ)) - C (n : ℂ) * (X + 1) := by rw [C_sub]; ring
      _ = C (2 : ℂ) * C (k : ℂ) - C (n : ℂ) * (C (2 : ℂ) * C (2⁻¹ : ℂ)) * (X + 1) := by
            rw [h2inv, ← C_mul]; ring
      _ = C (2 : ℂ) * (C (k : ℂ) - C (n : ℂ) * (C (2⁻¹ : ℂ) * (X + 1))) := by ring
  rw [hderiv, hquad, hlin]
  calc
    C (4 : ℂ) * (C (2⁻¹ : ℂ) * (X + 1) * (1 - C (2⁻¹ : ℂ) * (X + 1))) *
        (C (2⁻¹ : ℂ) * ((bernsteinPolynomial ℂ n k).derivative).comp (C (2⁻¹ : ℂ) * (X + 1)))
        = (C (4 : ℂ) * C (2⁻¹ : ℂ)) *
            (C (2⁻¹ : ℂ) * (X + 1) * (1 - C (2⁻¹ : ℂ) * (X + 1)) *
              ((bernsteinPolynomial ℂ n k).derivative).comp (C (2⁻¹ : ℂ) * (X + 1))) := by ring
    _ = C (2 : ℂ) * ((C (k : ℂ) - C (n : ℂ) * (C (2⁻¹ : ℂ) * (X + 1))) *
          spectralBernsteinPoly n k) := by
          rw [hid, ← C_mul, show (4 : ℂ) * 2⁻¹ = 2 by norm_num]
    _ = _ := by ring

private lemma qQuadMonoPair_one (n : ℕ) :
    qQuadMonoAvg (1 : ℂ) n = X ^ n ∧
      qQuadMonoDivDiff (1 : ℂ) n = (n : ℂ[X]) * X ^ (n - 1) := by
  induction n with
  | zero => simp [qQuadMonoAvg_zero, qQuadMonoDivDiff_zero]
  | succ n ih =>
    rcases ih with ⟨ihA, ihD⟩
    have hc1 : (1 + (1 : ℂ)⁻¹) / 2 = 1 := by norm_num
    have hc2 : (1 - (1 : ℂ)⁻¹) ^ 2 / 4 = 0 := by norm_num
    constructor
    · rw [qQuadMonoAvg_succ, ihA, ihD, hc1, hc2, C_1, C_0, one_mul, zero_mul, zero_mul, add_zero,
        pow_succ]
    · rw [qQuadMonoDivDiff_succ, ihA, ihD, hc1, C_1, one_mul]
      rcases n with _ | n
      · simp
      · rw [Nat.add_sub_cancel, Nat.add_sub_cancel]
        calc
          X ^ (n + 1) + ↑(n + 1) * X ^ n * X
              = X ^ (n + 1) + (↑n + 1) * (X ^ n * X) := by push_cast; ring
          _ = (↑(n + 1 + 1) : ℂ[X]) * X ^ (n + 1) := by
                rw [← pow_succ]; push_cast; ring

private lemma continuousAt_qQuadMonoPair_coeff (n : ℕ) :
    ∀ m : ℕ, ContinuousAt (fun r : ℂ ↦ (qQuadMonoAvg r n).coeff m) 1 ∧
      ContinuousAt (fun r : ℂ ↦ (qQuadMonoDivDiff r n).coeff m) 1 := by
  induction n with
  | zero =>
    intro m; simp only [qQuadMonoAvg_zero, qQuadMonoDivDiff_zero, coeff_one, coeff_zero]
    exact ⟨continuousAt_const, continuousAt_const⟩
  | succ n ih =>
    intro m
    have hc1 : ContinuousAt (fun r : ℂ ↦ (r + r⁻¹) / 2) 1 :=
      (continuousAt_id.add (continuousAt_inv₀ one_ne_zero)).div_const 2
    have hc2 : ContinuousAt (fun r : ℂ ↦ (r - r⁻¹) ^ 2 / 4) 1 :=
      ((continuousAt_id.sub (continuousAt_inv₀ one_ne_zero)).pow 2).div_const 4
    constructor
    · have hfun : (fun r : ℂ ↦ (qQuadMonoAvg r (n + 1)).coeff m) =
          fun r ↦ (if 1 ≤ m then (qQuadMonoAvg r n).coeff (m - 1) * ((r + r⁻¹) / 2) else 0) +
            ((r - r⁻¹) ^ 2 / 4) *
              ((if 2 ≤ m then (qQuadMonoDivDiff r n).coeff (m - 2) else 0) -
                (qQuadMonoDivDiff r n).coeff m) := by
        ext r
        rw [qQuadMonoAvg_succ, coeff_add, mul_comm (C ((r + r⁻¹) / 2)) X, ← mul_assoc]
        have h1 : (qQuadMonoAvg r n * X * C ((r + r⁻¹) / 2)).coeff m =
            if 1 ≤ m then (qQuadMonoAvg r n).coeff (m - 1) * ((r + r⁻¹) / 2) else 0 := by
          rw [coeff_mul_C]
          rcases m with _ | m <;> simp [coeff_mul_X]
        have h2 : (C ((r - r⁻¹) ^ 2 / 4) * (X ^ 2 - 1) * qQuadMonoDivDiff r n).coeff m =
            ((r - r⁻¹) ^ 2 / 4) *
              ((if 2 ≤ m then (qQuadMonoDivDiff r n).coeff (m - 2) else 0) -
                (qQuadMonoDivDiff r n).coeff m) := by
          rw [mul_assoc, coeff_C_mul, sub_mul, one_mul, coeff_sub, coeff_X_pow_mul']
        rw [h1, h2]
      rw [hfun]
      apply ContinuousAt.add
      · rcases m with _ | m
        · simp [continuousAt_const]
        · simp only [le_add_iff_nonneg_left, zero_le, ↓reduceIte, Nat.add_sub_cancel]
          exact (ih m).1.mul hc1
      · apply hc2.mul (ContinuousAt.sub ?_ (ih m).2)
        by_cases hm2 : 2 ≤ m
        · simp only [hm2, ↓reduceIte]; exact (ih (m - 2)).2
        · simp only [hm2, ↓reduceIte, continuousAt_const]
    · have hfun : (fun r : ℂ ↦ (qQuadMonoDivDiff r (n + 1)).coeff m) =
          fun r ↦ (qQuadMonoAvg r n).coeff m +
            (if 1 ≤ m then (qQuadMonoDivDiff r n).coeff (m - 1) * ((r + r⁻¹) / 2) else 0) := by
        ext r
        rw [qQuadMonoDivDiff_succ, coeff_add, mul_comm (C ((r + r⁻¹) / 2)) X, ← mul_assoc,
          coeff_mul_C]
        rcases m with _ | m <;> simp [coeff_mul_X]
      rw [hfun]
      apply (ih m).1.add
      rcases m with _ | m
      · simp [continuousAt_const]
      · simp only [le_add_iff_nonneg_left, zero_le, ↓reduceIte, Nat.add_sub_cancel]
        exact (ih m).2.mul hc1

private lemma continuousAt_finset_sum {ι α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    [ContinuousAdd α] (s : Finset ι) {f : ι → ℂ → α} {x : ℂ}
    (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun z ↦ ∑ i ∈ s, f i z) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousAt_const]
  | insert a s ha ih =>
    have hsum : (fun z ↦ ∑ i ∈ insert a s, f i z) = fun z ↦ f a z + ∑ i ∈ s, f i z := by
      ext z; exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_sqrt_ofReal_one :
    Filter.Tendsto (fun q : ℝ ↦ (Real.sqrt q : ℂ)) (𝓝[<] 1) (𝓝 (1 : ℂ)) := by
  have hsqrt : Filter.Tendsto Real.sqrt (𝓝[<] (1 : ℝ)) (𝓝 1) := by
    have hcont : ContinuousAt Real.sqrt 1 := Real.continuous_sqrt.continuousAt
    have ht : Filter.Tendsto Real.sqrt (𝓝[<] (1 : ℝ)) (𝓝 (Real.sqrt 1)) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    simpa [Real.sqrt_one] using ht
  have hc : ContinuousAt Complex.ofReal 1 := Complex.continuous_ofReal.continuousAt
  exact hc.tendsto.comp hsqrt

theorem tendsto_qQuadDivDiff_one (P : ℂ[X]) (m : ℕ) :
    Filter.Tendsto (fun q : ℝ ↦ (qQuadDivDiff (Real.sqrt q : ℂ) P).coeff m)
      (𝓝[<] 1) (𝓝 (P.derivative.coeff m)) := by
  have hsum_eq : ∀ r : ℂ, (qQuadDivDiff r P).coeff m =
      ∑ n ∈ P.support, P.coeff n * (qQuadMonoDivDiff r n).coeff m := by
    intro r
    rw [qQuadDivDiff_def_aux, Polynomial.sum, finsetSum_coeff]
    exact Finset.sum_congr rfl fun n _ ↦ coeff_C_mul _
  have hD1 : qQuadDivDiff (1 : ℂ) P = P.derivative := by
    conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow P]
    rw [qQuadDivDiff_def_aux,
      Polynomial.sum_over_range' P (f := fun n a ↦ C a * qQuadMonoDivDiff (1 : ℂ) n)
        (fun n ↦ by simp) (P.natDegree + 1) (Nat.lt_succ_self _)]
    simp only [map_sum, derivative_C_mul, derivative_X_pow]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [(qQuadMonoPair_one n).2, ← map_natCast C]
  have hderiv_eq : P.derivative.coeff m =
      ∑ n ∈ P.support, P.coeff n * (qQuadMonoDivDiff (1 : ℂ) n).coeff m := by
    rw [← hsum_eq 1, hD1]
  have hcont : ContinuousAt (fun r : ℂ ↦ (qQuadDivDiff r P).coeff m) 1 := by
    have hfn : (fun r : ℂ ↦ (qQuadDivDiff r P).coeff m) =
        fun r ↦ ∑ n ∈ P.support, P.coeff n * (qQuadMonoDivDiff r n).coeff m :=
      funext hsum_eq
    rw [hfn]
    exact continuousAt_finset_sum P.support fun n _ ↦
      continuousAt_const.mul (continuousAt_qQuadMonoPair_coeff n m).2
  rw [hderiv_eq, ← hsum_eq 1]
  exact hcont.tendsto.comp tendsto_sqrt_ofReal_one

theorem tendsto_qQuadAvg_one (P : ℂ[X]) (m : ℕ) :
    Filter.Tendsto (fun q : ℝ ↦ (qQuadAvg (Real.sqrt q : ℂ) P).coeff m)
      (𝓝[<] 1) (𝓝 (P.coeff m)) := by
  have hsum_eq : ∀ r : ℂ, (qQuadAvg r P).coeff m =
      ∑ n ∈ P.support, P.coeff n * (qQuadMonoAvg r n).coeff m := by
    intro r
    rw [qQuadAvg_def_aux, Polynomial.sum, finsetSum_coeff]
    exact Finset.sum_congr rfl fun n _ ↦ coeff_C_mul _
  have hA1 : qQuadAvg (1 : ℂ) P = P := by
    rw [qQuadAvg_def_aux, Polynomial.sum]
    conv_rhs => rw [← Polynomial.sum_monomial_eq P, Polynomial.sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [(qQuadMonoPair_one n).1, C_mul_X_pow_eq_monomial]
  have hcont : ContinuousAt (fun r : ℂ ↦ (qQuadAvg r P).coeff m) 1 := by
    have hfn : (fun r : ℂ ↦ (qQuadAvg r P).coeff m) =
        fun r ↦ ∑ n ∈ P.support, P.coeff n * (qQuadMonoAvg r n).coeff m :=
      funext hsum_eq
    rw [hfn]
    exact continuousAt_finset_sum P.support fun n _ ↦
      continuousAt_const.mul (continuousAt_qQuadMonoPair_coeff n m).1
  have ht : Filter.Tendsto (fun q : ℝ ↦ (qQuadAvg (Real.sqrt q : ℂ) P).coeff m)
      (𝓝[<] 1) (𝓝 ((qQuadAvg (1 : ℂ) P).coeff m)) :=
    hcont.tendsto.comp tendsto_sqrt_ofReal_one
  simpa [hA1] using ht

end FirstOrderLadder

end Papers.arxiv_2608_04802
