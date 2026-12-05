module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitaly Tarasov, Alexander Varchenko,
   "Monodromy Eigenvectors for Difference Equations with Root-of-Unity Step", arXiv:2609.17742
   (v2), https://arxiv.org/abs/2609.17742v2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2609_17742.MonodromyAsymptotics
public import Papers.arxiv_2609_17742.MultConnection

import all Papers.arxiv_2609_17742.MultConnection
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Algebraic Cofinite Extension of the Bethe Basis and Distinct Eigenvalues

This module formalizes Appendix B.4 (proof of Theorem `\ref{thm:basis}`) and the final Remark
of Tarasov--Varchenko (`arXiv:2609.17742v2`):

1. **Cleared Bethe polynomial (`\eqref{poly:bethe}`)**: `bethePoly` and its family
   `bethePolyFamily`, exact degree `n`, leading coefficient, and automatic nonvanishing of all
   denominators and `masterDomain` membership at roots for `\kappa \ne 0` under
   `IsGenericBasisParams`.
2. **Cyclic `p`-shift covariance of `betheVecOneCoord`**: whenever `\tilde\Phi_1(u; z^0) = 1`,
   shifting `u \mapsto p^c u` rescales `I(u; z^0)` by a nonzero scalar.
3. **Symmetric-polynomial elimination**: for any symmetric
   `S \in \mathbb{C}[\kappa][y_1,\dots,y_n]`, the Fundamental Theorem of Symmetric Polynomials and
   Vieta's formulas express `L(\kappa)^M S` on the roots of `bethePoly` as a univariate polynomial
   `Q(\kappa)`.
4. **Cofinite determinant nonvanishing (Section B.4)**: clearing denominators of `betheVecOneCoord`,
   symmetrizing the squared determinant over all `p`-shifts `(p^{c_i} u_i)`, descending to
   `y_i = u_i^k`, and combining with the large-`|\kappa|` asymptotics of `MonodromyAsymptotics`
   proves that for all but finitely many `\kappa \in \mathbb{C}`, `bethePoly` has `n` distinct
   nonzero roots `y_i` and every choice of `k`-th roots `u_i^k = y_i` yields linearly independent
   Bethe vectors forming a basis of `WeightSpace q \mu 1`.
5. **Distinct-eigenvalues Remark (Appendix B.4)**: under `IsGenericBasisParams` (which implies
   `\mu_m^{2k} \ne 1`), distinct `y_i \ne y_j` give distinct eigenvalues
   `\tilde\Psi_m(u_i; z^0) \ne \tilde\Psi_m(u_j; z^0)` for every `m` and `i \ne j`.

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2609_17742

public section

open Filter Polynomial
open scoped BigOperators

/-! ### Part 1: Cleared Bethe Polynomial (`\eqref{poly:bethe}`) and Denominator Nonvanishing -/

section BethePolynomial

/-- Cleared Bethe polynomial in `y = t^k` corresponding to eq. `\eqref{poly:bethe}`:
`\kappa^k \prod_i (1 - (\mu_i^k / (z_i^0)^k) y) - \prod_i (\mu_i^k - (1 / (z_i^0)^k) y)`. -/
noncomputable def bethePoly {n : ℕ} (μ z0 : Fin n → ℂ) (k : ℕ) (κ : ℂ) : Polynomial ℂ :=
  Polynomial.C (κ ^ k) * ∏ i : Fin n, (1 - Polynomial.C (μ i ^ k / z0 i ^ k) * Polynomial.X) -
    ∏ i : Fin n, (Polynomial.C (μ i ^ k) - Polynomial.C (1 / z0 i ^ k) * Polynomial.X)

theorem bethePoly_def {n : ℕ} (μ z0 : Fin n → ℂ) (k : ℕ) (κ : ℂ) :
    bethePoly μ z0 k κ =
      Polynomial.C (κ ^ k) * ∏ i : Fin n, (1 - Polynomial.C (μ i ^ k / z0 i ^ k) * Polynomial.X) -
        ∏ i : Fin n, (Polynomial.C (μ i ^ k) - Polynomial.C (1 / z0 i ^ k) * Polynomial.X) := by
  rfl

/-- Evaluation of `bethePoly` at `y` equals `\kappa^k P_{\mathrm{LHS}}(y) - P_{\mathrm{RHS}}(y)`.
-/
theorem bethePoly_eval {n : ℕ} (μ z0 : Fin n → ℂ) (k : ℕ) (κ y : ℂ) :
    (bethePoly μ z0 k κ).eval y =
      κ ^ k * bethePolyLHS μ z0 k y - bethePolyRHS μ z0 k y := by
  rw [bethePoly_def, bethePolyLHS_def, bethePolyRHS_def]
  simp only [eval_sub, eval_mul, eval_C, eval_prod, eval_one, eval_X]
  congr 1
  · congr 1
    exact Finset.prod_congr rfl fun i _ ↦ by ring
  · exact Finset.prod_congr rfl fun i _ ↦ by ring

/-- Constant term of `bethePoly`: `(bethePoly \mu z^0 k \kappa).eval 0 = \kappa^k - \prod \mu_i^k`.
-/
theorem bethePoly_eval_zero {n : ℕ} (μ z0 : Fin n → ℂ) (k : ℕ) (κ : ℂ) :
    (bethePoly μ z0 k κ).eval 0 = κ ^ k - ∏ i : Fin n, μ i ^ k := by
  rw [bethePoly_eval, bethePolyLHS_def, bethePolyRHS_def]
  simp

/-- Bivariate Bethe polynomial family in `(\mathbb{C}[\kappa])[y]`. -/
noncomputable def bethePolyFamily {n : ℕ} (μ z0 : Fin n → ℂ) (k : ℕ) :
    Polynomial (Polynomial ℂ) :=
  Polynomial.C (Polynomial.X ^ k) *
    (∏ i : Fin n, (1 - Polynomial.C (Polynomial.C (μ i ^ k / z0 i ^ k)) * Polynomial.X)) -
  ∏ i : Fin n, (Polynomial.C (Polynomial.C (μ i ^ k)) -
    Polynomial.C (Polynomial.C (1 / z0 i ^ k)) * Polynomial.X)

theorem bethePolyFamily_map_eval {n : ℕ} (μ z0 : Fin n → ℂ) (k : ℕ) (κ : ℂ) :
    (bethePolyFamily μ z0 k).map (Polynomial.evalRingHom κ) = bethePoly μ z0 k κ := by
  rw [bethePolyFamily, bethePoly_def]
  simp [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_C]

private theorem natDegree_linear_sub_le {R : Type*} [CommRing R] (a b : R) :
    (Polynomial.C a - Polynomial.C b * Polynomial.X).natDegree ≤ 1 := by
  refine le_trans (natDegree_sub_le _ _) (max_le (by simp) ?_)
  exact le_trans (natDegree_C_mul_le _ _) natDegree_X_le

private theorem coeff_linear_sub_one {R : Type*} [CommRing R] (a b : R) :
    (Polynomial.C a - Polynomial.C b * Polynomial.X).coeff 1 = -b := by
  simp [coeff_C]

private theorem natDegree_prod_linear_le {R : Type*} [CommRing R] {ι : Type*}
    (s : Finset ι) (f : ι → Polynomial R) (hf : ∀ i ∈ s, (f i).natDegree ≤ 1) :
    (∏ i ∈ s, f i).natDegree ≤ s.card ∧
      (∏ i ∈ s, f i).coeff s.card = ∏ i ∈ s, (f i).coeff 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa : (f a).natDegree ≤ 1 := hf a (Finset.mem_insert_self a s)
    have hih := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Finset.prod_insert ha]
    refine ⟨?_, ?_⟩
    · exact le_trans natDegree_mul_le (by omega)
    · rw [coeff_mul, Finset.sum_eq_single (1, s.card)]
      · rw [hih.2]
      · rintro ⟨p, q⟩ hpq hne
        rw [Finset.mem_antidiagonal] at hpq
        by_cases hp : p ≤ 1
        · by_cases hq : q ≤ s.card
          · exfalso; apply hne; ext <;> dsimp <;> omega
          · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hih.1 (by omega)), mul_zero]
        · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hfa (by omega)), zero_mul]
      · intro hnot
        exfalso
        exact hnot (Finset.mem_antidiagonal.mpr (by omega))

theorem bethePolyFamily_coeff_eq_zero_of_gt {n : ℕ} (μ z0 : Fin n → ℂ) (k : ℕ) {j : ℕ}
    (hj : n < j) : (bethePolyFamily μ z0 k).coeff j = 0 := by
  have h1 : (∏ i : Fin n,
      (1 - Polynomial.C (Polynomial.C (μ i ^ k / z0 i ^ k)) * Polynomial.X)).natDegree ≤ n := by
    have h := (natDegree_prod_linear_le Finset.univ
      (fun i : Fin n ↦ Polynomial.C (Polynomial.C (1 : ℂ)) -
        Polynomial.C (Polynomial.C (μ i ^ k / z0 i ^ k)) * Polynomial.X)
      (fun i _ ↦ natDegree_linear_sub_le _ _)).1
    simpa using h
  have h2 : (∏ i : Fin n,
      (Polynomial.C (Polynomial.C (μ i ^ k)) -
        Polynomial.C (Polynomial.C (1 / z0 i ^ k)) * Polynomial.X)).natDegree ≤ n := by
    have h := (natDegree_prod_linear_le Finset.univ
      (fun i : Fin n ↦ Polynomial.C (Polynomial.C (μ i ^ k)) -
        Polynomial.C (Polynomial.C (1 / z0 i ^ k)) * Polynomial.X)
      (fun i _ ↦ natDegree_linear_sub_le _ _)).1
    simpa using h
  have hdeg : (bethePolyFamily μ z0 k).natDegree ≤ n := by
    rw [bethePolyFamily]
    exact le_trans (natDegree_sub_le _ _) (max_le (le_trans (natDegree_C_mul_le _ _) h1) h2)
  exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hj)

theorem bethePoly_natDegree_le {n : ℕ} (μ z0 : Fin n → ℂ) (k : ℕ) (κ : ℂ) :
    (bethePoly μ z0 k κ).natDegree ≤ n := by
  rw [← bethePolyFamily_map_eval]
  exact natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ by
    rw [coeff_map, bethePolyFamily_coeff_eq_zero_of_gt μ z0 k hj, map_zero]

/-- Leading (`n`-th) coefficient of `bethePoly \mu z^0 k \kappa`. -/
theorem bethePoly_coeff_top {n : ℕ} (μ z0 : Fin n → ℂ) (k : ℕ) (κ : ℂ) :
    (bethePoly μ z0 k κ).coeff n =
      (∏ i : Fin n, -(1 / z0 i ^ k)) * (κ ^ k * (∏ i : Fin n, μ i ^ k) - 1) := by
  rw [bethePoly_def, coeff_sub, coeff_C_mul]
  have h1 : (∏ i : Fin n, (1 - Polynomial.C (μ i ^ k / z0 i ^ k) * Polynomial.X)).coeff n =
      ∏ i : Fin n, -(μ i ^ k / z0 i ^ k) := by
    have h := (natDegree_prod_linear_le Finset.univ
      (fun i : Fin n ↦ Polynomial.C (1 : ℂ) - Polynomial.C (μ i ^ k / z0 i ^ k) * Polynomial.X)
      (fun i _ ↦ natDegree_linear_sub_le _ _)).2
    simp only [Finset.card_univ, Fintype.card_fin, coeff_linear_sub_one] at h
    simpa only [map_one] using h
  have h2 : (∏ i : Fin n,
      (Polynomial.C (μ i ^ k) - Polynomial.C (1 / z0 i ^ k) * Polynomial.X)).coeff n =
      ∏ i : Fin n, -(1 / z0 i ^ k) := by
    have h := (natDegree_prod_linear_le Finset.univ
      (fun i : Fin n ↦ Polynomial.C (μ i ^ k) - Polynomial.C (1 / z0 i ^ k) * Polynomial.X)
      (fun i _ ↦ natDegree_linear_sub_le _ _)).2
    simp only [Finset.card_univ, Fintype.card_fin, coeff_linear_sub_one] at h
    exact h
  rw [h1, h2]
  have hsplit : ∏ i : Fin n, -(μ i ^ k / z0 i ^ k) =
      (∏ i : Fin n, -(1 / z0 i ^ k)) * ∏ i : Fin n, μ i ^ k := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by ring
  rw [hsplit]
  ring

theorem bethePolyFamily_coeff_top_eval {n : ℕ} (μ z0 : Fin n → ℂ) (k : ℕ) (κ : ℂ) :
    ((bethePolyFamily μ z0 k).coeff n).eval κ = (bethePoly μ z0 k κ).coeff n := by
  rw [← bethePolyFamily_map_eval, coeff_map]
  rfl

theorem bethePolyFamily_coeff_top_ne_zero {n k : ℕ} {μ z0 : Fin n → ℂ}
    (hk : 0 < k) (hgen : IsGenericBasisParams μ z0 k) :
    (bethePolyFamily μ z0 k).coeff n ≠ 0 := by
  intro h0
  have hprod_z : (∏ i : Fin n, -(1 / z0 i ^ k)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦
      neg_ne_zero.mpr (div_ne_zero one_ne_zero (pow_ne_zero k (hgen.z0_ne_zero i)))
  have hev0 : ((bethePolyFamily μ z0 k).coeff n).eval 0 = 0 := by rw [h0, eval_zero]
  rw [bethePolyFamily_coeff_top_eval, bethePoly_coeff_top, zero_pow hk.ne', zero_mul,
    zero_sub, mul_neg_one, neg_eq_zero] at hev0
  exact hprod_z hev0

theorem bethePoly_natDegree_eq {n : ℕ} {μ z0 : Fin n → ℂ} {k : ℕ} {κ : ℂ}
    (hlead : (bethePoly μ z0 k κ).coeff n ≠ 0) :
    (bethePoly μ z0 k κ).natDegree = n :=
  le_antisymm (bethePoly_natDegree_le μ z0 k κ) (le_natDegree_of_ne_zero hlead)

theorem bethePoly_ne_zero_of_coeff_top {n : ℕ} {μ z0 : Fin n → ℂ} {k : ℕ} {κ : ℂ}
    (hlead : (bethePoly μ z0 k κ).coeff n ≠ 0) :
    bethePoly μ z0 k κ ≠ 0 := fun h0 ↦ hlead (by rw [h0, coeff_zero])

/-- Under `IsGenericBasisParams` and `\kappa \ne 0`, no root `y` of `bethePoly` can annihilate
any factor `\mu_m^k - y / (z_m^0)^k` or `1 - \mu_m^k y / (z_m^0)^k`. -/
theorem bethePoly_root_factors_ne_zero {n k : ℕ} {μ z0 : Fin n → ℂ} {κ y : ℂ}
    (hgen : IsGenericBasisParams μ z0 k) (hκ : κ ≠ 0)
    (hy : (bethePoly μ z0 k κ).IsRoot y) (m : Fin n) :
    μ m ^ k - y / z0 m ^ k ≠ 0 ∧ 1 - μ m ^ k * (y / z0 m ^ k) ≠ 0 := by
  have heq : κ ^ k * bethePolyLHS μ z0 k y = bethePolyRHS μ z0 k y := by
    have h0 := hy
    rw [IsRoot, bethePoly_eval] at h0
    exact sub_eq_zero.mp h0
  have hno_common : ¬ (bethePolyLHS μ z0 k y = 0 ∧ bethePolyRHS μ z0 k y = 0) := by
    rintro ⟨hL, hR⟩
    rw [bethePolyLHS_def, Finset.prod_eq_zero_iff] at hL
    rw [bethePolyRHS_def, Finset.prod_eq_zero_iff] at hR
    rcases hL with ⟨i, _, hi⟩
    rcases hR with ⟨l, _, hl⟩
    apply ((isGenericBasisParams_iff μ z0 k).mp hgen).2.2.1 i l
    have hzl : z0 l ^ k ≠ 0 := pow_ne_zero k (hgen.z0_ne_zero l)
    have hzi : z0 i ^ k ≠ 0 := pow_ne_zero k (hgen.z0_ne_zero i)
    have hμi : μ i ^ k ≠ 0 := pow_ne_zero k (hgen.mu_ne_zero i)
    have hy1 : y = μ l ^ k * z0 l ^ k := ((eq_div_iff hzl).mp (sub_eq_zero.mp hl)).symm
    have hy2 : y = (μ i ^ k)⁻¹ * z0 i ^ k := by
      have h1 : μ i ^ k * (y / z0 i ^ k) = 1 := (sub_eq_zero.mp hi).symm
      have h2 : y / z0 i ^ k = (μ i ^ k)⁻¹ := by
        calc y / z0 i ^ k = (μ i ^ k)⁻¹ * (μ i ^ k * (y / z0 i ^ k)) := by
              rw [inv_mul_cancel_left₀ hμi]
          _ = (μ i ^ k)⁻¹ := by rw [h1, mul_one]
      exact (div_eq_iff hzi).mp h2
    exact hy1.symm.trans hy2
  have hR_ne : bethePolyRHS μ z0 k y ≠ 0 := by
    intro hR
    have hL : bethePolyLHS μ z0 k y = 0 := by
      rw [hR] at heq
      exact (mul_eq_zero.mp heq).resolve_left (pow_ne_zero k hκ)
    exact hno_common ⟨hL, hR⟩
  have hL_ne : bethePolyLHS μ z0 k y ≠ 0 := by
    intro hL
    have hR : bethePolyRHS μ z0 k y = 0 := by rw [hL, mul_zero] at heq; exact heq.symm
    exact hno_common ⟨hL, hR⟩
  rw [bethePolyRHS_def, Finset.prod_ne_zero_iff] at hR_ne
  rw [bethePolyLHS_def, Finset.prod_ne_zero_iff] at hL_ne
  exact ⟨hR_ne m (Finset.mem_univ m), hL_ne m (Finset.mem_univ m)⟩

/-- Any `k`-th root `u` of a root `y` of `bethePoly` solves the Bethe ansatz equation
`\tilde\Phi_1(u; z^0) = 1`. -/
theorem bethePoly_root_tildePhiOne_eq_one {n k : ℕ} {μ z0 : Fin n → ℂ} {κ y u : ℂ}
    (hgen : IsGenericBasisParams μ z0 k) (hκ : κ ≠ 0)
    (hy : (bethePoly μ z0 k κ).IsRoot y) (hu : u ^ k = y) :
    tildePhiOne μ κ k u z0 = 1 := by
  have heq : κ ^ k * bethePolyLHS μ z0 k y = bethePolyRHS μ z0 k y := by
    have h0 := hy
    rw [IsRoot, bethePoly_eval] at h0
    exact sub_eq_zero.mp h0
  have hR_ne : bethePolyRHS μ z0 k y ≠ 0 := by
    rw [bethePolyRHS_def]
    exact Finset.prod_ne_zero_iff.mpr fun m _ ↦ (bethePoly_root_factors_ne_zero hgen hκ hy m).1
  rw [tildePhiOne_eq_div_bethePoly, hu, ← mul_div_assoc, heq, div_self hR_ne]

/-- Any `k`-th root `u` of a nonzero root `y` of `bethePoly` lies in `masterDomain q \mu p`. -/
theorem bethePoly_root_mem_masterDomain {q : ℂ} {n k : ℕ} {μ z0 : Fin n → ℂ} {κ p y u : ℂ}
    (hk : 0 < k) (hp : p ^ k = 1) (hgen : IsGenericBasisParams μ z0 k) (hκ : κ ≠ 0)
    (hy : (bethePoly μ z0 k κ).IsRoot y) (hy0 : y ≠ 0) (hu : u ^ k = y) :
    u ≠ 0 ∧ ((fun _ : Fin 1 ↦ u), z0) ∈ masterDomain q μ p := by
  have hu0 : u ≠ 0 := fun h ↦ hy0 (by rw [← hu, h, zero_pow hk.ne'])
  refine ⟨hu0, ⟨fun _ ↦ hu0, hgen.z0_ne_zero, fun _ m c ↦ ?_,
    fun l j hlj _ ↦ absurd (Subsingleton.elim l j) hlj⟩⟩
  have hfac := bethePoly_root_factors_ne_zero hgen hκ hy m
  have hpck : (p ^ c) ^ k = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hp, one_zpow]
  refine ⟨fun h0 ↦ hfac.2 ?_, fun h0 ↦ hfac.1 ?_⟩
  · have h1 : μ m * (p ^ c * (u / z0 m)) = 1 := (sub_eq_zero.mp h0).symm
    have hpow : (μ m * (p ^ c * (u / z0 m))) ^ k = 1 := by rw [h1, one_pow]
    rw [mul_pow, mul_pow, div_pow, hpck, one_mul, hu] at hpow
    exact sub_eq_zero.mpr hpow.symm
  · have h1 : μ m = p ^ c * (u / z0 m) := sub_eq_zero.mp h0
    have hpow : μ m ^ k = (p ^ c * (u / z0 m)) ^ k := by rw [h1]
    rw [mul_pow, div_pow, hpck, one_mul, hu] at hpow
    exact sub_eq_zero.mpr hpow

end BethePolynomial

/-! ### Part 2: Cyclic `p`-Shift Covariance of `betheVecOneCoord` -/

section CyclicShift

/-- If `\tilde\Phi_1(u; z^0) = 1`, then every shifted transition factor
`\Phi_1(p^a u; z^0)` along the `p`-orbit is nonzero. -/
theorem phiOne_shift_ne_zero_of_tildePhiOne_eq_one {n k : ℕ} {μ z0 : Fin n → ℂ} {κ p u : ℂ}
    (hp : IsPrimitiveRoot p k) (hk : 0 < k) (hBAE : tildePhiOne μ κ k u z0 = 1) (a : ℕ) :
    phiOne μ κ p (p ^ a * u) z0 ≠ 0 := by
  have hpow : (p ^ a * u) ^ k = u ^ k := by
    rw [mul_pow, ← pow_mul, mul_comm a k, pow_mul, hp.pow_eq_one, one_pow, one_mul]
  have hBAE_shift : tildePhiOne μ κ k (p ^ a * u) z0 = 1 := by
    rw [tildePhiOne_def, hpow, ← tildePhiOne_def, hBAE]
  have hprod : ∏ c ∈ Finset.range k, phiOne μ κ p (p ^ c * (p ^ a * u)) z0 = 1 := by
    rw [prod_range_phiOne_eq_tildePhiOne hp hk.ne', hBAE_shift]
  intro h0
  have hzero : ∏ c ∈ Finset.range k, phiOne μ κ p (p ^ c * (p ^ a * u)) z0 = 0 :=
    Finset.prod_eq_zero (Finset.mem_range.mpr hk) (by simpa using h0)
  exact one_ne_zero (hprod.symm.trans hzero)

/-- Cyclic reindexing of `betheVecOneCoord` under `u \mapsto p u` when `\tilde\Phi_1(u; z^0) = 1`.
-/
theorem betheVecOneCoord_mul_p {n k : ℕ} {μ z0 : Fin n → ℂ} {κ p u : ℂ}
    (hp : IsPrimitiveRoot p k) (hk : 0 < k) (hBAE : tildePhiOne μ κ k u z0 = 1) (j : Fin n) :
    betheVecOneCoord μ κ p k (p * u) z0 j =
      (phiOne μ κ p u z0)⁻¹ * betheVecOneCoord μ κ p k u z0 j := by
  have hphi0 : phiOne μ κ p u z0 ≠ 0 := by
    simpa using phiOne_shift_ne_zero_of_tildePhiOne_eq_one hp hk hBAE 0
  apply mul_left_cancel₀ hphi0
  rw [mul_inv_cancel_left₀ hphi0, betheVecOneCoord_def, Finset.mul_sum]
  have hterm : ∀ d : ℕ,
      phiOne μ κ p u z0 *
          ((∏ a ∈ Finset.range d, phiOne μ κ p (p ^ a * (p * u)) z0) *
            weightCoeffOne μ j (p ^ d * (p * u)) z0) =
        (∏ a ∈ Finset.range (d + 1), phiOne μ κ p (p ^ a * u) z0) *
          weightCoeffOne μ j (p ^ (d + 1) * u) z0 := fun d ↦ by
    rw [← mul_assoc, Finset.prod_range_succ']
    have hp1 : p ^ d * (p * u) = p ^ (d + 1) * u := by rw [pow_succ]; ring
    rw [hp1, pow_zero, one_mul, mul_comm (phiOne μ κ p u z0)]
    congr 2
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    congr 1
    rw [pow_succ]
    ring
  simp_rw [hterm]
  have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
  have hlast :
      (∏ a ∈ Finset.range k, phiOne μ κ p (p ^ a * u) z0) * weightCoeffOne μ j (p ^ k * u) z0 =
        (∏ a ∈ Finset.range 0, phiOne μ κ p (p ^ a * u) z0) * weightCoeffOne μ j (p ^ 0 * u) z0 :=
    by rw [prod_range_phiOne_eq_tildePhiOne hp hk.ne', hBAE, hp.pow_eq_one,
        Finset.prod_range_zero, pow_zero]
  conv_lhs => rw [hk_eq, Finset.sum_range_succ, ← hk_eq, hlast]
  conv_rhs => rw [betheVecOneCoord_def, hk_eq, Finset.sum_range_succ']

/-- Iterated cyclic shift of `betheVecOneCoord` under `u \mapsto p^c u`. -/
theorem betheVecOneCoord_mul_p_pow {n k : ℕ} {μ z0 : Fin n → ℂ} {κ p u : ℂ}
    (hp : IsPrimitiveRoot p k) (hk : 0 < k) (hBAE : tildePhiOne μ κ k u z0 = 1)
    (c : ℕ) (j : Fin n) :
    betheVecOneCoord μ κ p k (p ^ c * u) z0 j =
      (∏ a ∈ Finset.range c, phiOne μ κ p (p ^ a * u) z0)⁻¹ *
        betheVecOneCoord μ κ p k u z0 j := by
  induction c with
  | zero => simp
  | succ c ih =>
    have hpow : (p ^ c * u) ^ k = u ^ k := by
      rw [mul_pow, ← pow_mul, mul_comm c k, pow_mul, hp.pow_eq_one, one_pow, one_mul]
    have hBAE_c : tildePhiOne μ κ k (p ^ c * u) z0 = 1 := by
      rw [tildePhiOne_def, hpow, ← tildePhiOne_def, hBAE]
    have heq : p ^ (c + 1) * u = p * (p ^ c * u) := by rw [pow_succ']; ring
    rw [heq, betheVecOneCoord_mul_p hp hk hBAE_c j, ih, Finset.prod_range_succ, mul_inv,
      ← mul_assoc, mul_comm (phiOne μ κ p (p ^ c * u) z0)⁻¹]

/-- Rescaling the Bethe coordinate matrix determinant when each root `u_i` is shifted to
`p^{c_i} u_i`. -/
theorem det_betheCoordMatrix_mul_p_pow {n k : ℕ} {μ z0 : Fin n → ℂ} {κ p : ℂ}
    {u : Fin n → ℂ} (hp : IsPrimitiveRoot p k) (hk : 0 < k)
    (hBAE : ∀ i, tildePhiOne μ κ k (u i) z0 = 1) (c : Fin n → ℕ) :
    Matrix.det (Matrix.of fun j i : Fin n ↦
        betheVecOneCoord μ κ p k (p ^ c i * u i) z0 j) =
      (∏ i : Fin n, (∏ a ∈ Finset.range (c i), phiOne μ κ p (p ^ a * u i) z0)⁻¹) *
        Matrix.det (Matrix.of fun j i : Fin n ↦ betheVecOneCoord μ κ p k (u i) z0 j) := by
  have hmat :
      (Matrix.of fun j i : Fin n ↦ betheVecOneCoord μ κ p k (p ^ c i * u i) z0 j) =
        Matrix.of fun j i : Fin n ↦
          (∏ a ∈ Finset.range (c i), phiOne μ κ p (p ^ a * u i) z0)⁻¹ *
            (Matrix.of fun j i : Fin n ↦ betheVecOneCoord μ κ p k (u i) z0 j) j i := by
    ext j i
    exact betheVecOneCoord_mul_p_pow hp hk (hBAE i) (c i) j
  rw [hmat, Matrix.det_mul_row]

end CyclicShift

/-! ### Part 3: Symmetric Polynomials Evaluated on Roots of a Polynomial Family -/

section SymmetricEvaluation

private theorem exists_roots_enum {n : ℕ} {p : Polynomial ℂ} (hp : p ≠ 0)
    (hdeg : p.natDegree = n) :
    ∃ y : Fin n → ℂ, Finset.univ.val.map y = p.roots ∧ ∀ i, p.IsRoot (y i) := by
  have hcard : p.roots.card = n := by
    rw [← hdeg, ← splits_iff_card_roots]
    exact IsAlgClosed.splits p
  let l : List ℂ := p.roots.toList
  have hlen : l.length = n := by simp [l, hcard]
  let y : Fin n → ℂ := fun i ↦ l[i.1]'(by omega)
  have hmap : Finset.univ.val.map y = p.roots := by
    have hofFn : List.ofFn y = l := by
      refine List.ext_getElem (by simp [hlen]) fun i h1 h2 ↦ ?_
      simp [y]
    have hfin : (Finset.univ.val.map y) = (List.ofFn y : Multiset ℂ) := by
      rw [Fin.univ_def, List.ofFn_eq_map]
      rfl
    rw [hfin, hofFn, Multiset.coe_toList]
  refine ⟨y, hmap, fun i ↦ (Polynomial.mem_roots hp).mp ?_⟩
  rw [← hmap]
  exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩

private theorem roots_eq_map_of_injective {n : ℕ} {p : Polynomial ℂ} (hp : p ≠ 0)
    (hdeg : p.natDegree = n) {y : Fin n → ℂ} (hinj : Function.Injective y)
    (hroot : ∀ i, p.IsRoot (y i)) :
    Finset.univ.val.map y = p.roots := by
  have hnodup : (Finset.univ.val.map y).Nodup :=
    Finset.univ.nodup.map_on fun a _ b _ h ↦ hinj h
  have hle : Finset.univ.val.map y ≤ p.roots := by
    rw [Multiset.le_iff_count]
    intro a
    by_cases ha : a ∈ Finset.univ.val.map y
    · rw [Multiset.nodup_iff_count_le_one.mp hnodup a |>.antisymm
        (Multiset.count_pos.mpr ha)]
      rcases Multiset.mem_map.mp ha with ⟨i, _, rfl⟩
      exact Multiset.count_pos.mpr ((Polynomial.mem_roots hp).mpr (hroot i))
    · rw [Multiset.count_eq_zero.mpr ha]
      exact Nat.zero_le _
  have hcard : p.roots.card ≤ (Finset.univ.val.map y).card := by
    rw [Multiset.card_map, ← Finset.card_def, Finset.card_univ, Fintype.card_fin, ← hdeg]
    exact Polynomial.card_roots' p
  exact Multiset.eq_of_le_of_card_le hle hcard

/-- Fundamental symmetric elimination lemma: for any symmetric polynomial
`S \in \mathbb{C}[\kappa][y_1, \dots, y_n]` and polynomial family `P \in \mathbb{C}[\kappa][y]` of
degree at most `n`, there exist `M : \mathbb{N}` and `Q \in \mathbb{C}[\kappa]` such that
`Q(\kappa) = L(\kappa)^M S(\kappa, y_1, \dots, y_n)` whenever `L(\kappa) \ne 0` and
`(y_1, \dots, y_n)` enumerates the roots of `P(\kappa)`. -/
theorem exists_eval_eq_leadingCoeff_pow_mul_of_isSymmetric {n : ℕ}
    (P : Polynomial (Polynomial ℂ)) (hdeg : ∀ j, n < j → P.coeff j = 0)
    (S : MvPolynomial (Fin n) (Polynomial ℂ)) (hS : S.IsSymmetric) :
    ∃ (M : ℕ) (Q : Polynomial ℂ),
      ∀ (κ : ℂ) (y : Fin n → ℂ),
        (P.coeff n).eval κ ≠ 0 →
        Finset.univ.val.map y = (P.map (Polynomial.evalRingHom κ)).roots →
        Q.eval κ =
          ((P.coeff n).eval κ) ^ M * MvPolynomial.eval₂ (Polynomial.evalRingHom κ) y S := by
  classical
  obtain ⟨G, hG⟩ := (MvPolynomial.esymmAlgHom_fin_bijective (Polynomial ℂ) n).2 ⟨S, hS⟩
  have hGS :
      MvPolynomial.aeval (fun i : Fin n ↦ MvPolynomial.esymm (Fin n) (Polynomial ℂ) (i.1 + 1)) G =
        S := by
    have hval := congrArg Subtype.val hG
    rwa [MvPolynomial.esymmAlgHom_apply] at hval
  let L : Polynomial ℂ := P.coeff n
  let M : ℕ := G.totalDegree
  let Q : Polynomial ℂ :=
    ∑ m ∈ G.support,
      G.coeff m * L ^ (M - ∑ i : Fin n, m i) *
        ∏ i : Fin n, ((-1 : Polynomial ℂ) ^ (i.1 + 1) * P.coeff (n - (i.1 + 1))) ^ m i
  refine ⟨M, Q, fun κ y hLκ hroots ↦ ?_⟩
  let p : Polynomial ℂ := P.map (Polynomial.evalRingHom κ)
  have hp_deg : p.natDegree = n := by
    refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ ?_)
      (le_natDegree_of_ne_zero ?_)
    · rw [coeff_map, hdeg j hj, map_zero]
    · rw [coeff_map]; exact hLκ
  have hp_lead : p.leadingCoeff = L.eval κ := by
    rw [leadingCoeff, hp_deg, coeff_map]
    rfl
  have hp_splits : p.Splits := IsAlgClosed.splits p
  have hvieta : ∀ i : Fin n,
      ((-1 : Polynomial ℂ) ^ (i.1 + 1) * P.coeff (n - (i.1 + 1))).eval κ =
        L.eval κ * p.roots.esymm (i.1 + 1) := fun i ↦ by
    have hle : n - (i.1 + 1) ≤ p.natDegree := by rw [hp_deg]; exact Nat.sub_le _ _
    have hc := Polynomial.coeff_eq_esymm_roots_of_splits hp_splits hle
    have hsub : p.natDegree - (n - (i.1 + 1)) = i.1 + 1 := by
      rw [hp_deg]; omega
    rw [hsub, hp_lead] at hc
    have hpcoeff : (P.coeff (n - (i.1 + 1))).eval κ = p.coeff (n - (i.1 + 1)) := by
      simp [p, coeff_map]
    rw [eval_mul, eval_pow, eval_neg, eval_one, hpcoeff, hc]
    have hsign : (-1 : ℂ) ^ (i.1 + 1) * (-1 : ℂ) ^ (i.1 + 1) = 1 := by
      rw [← mul_pow]; norm_num
    calc (-1 : ℂ) ^ (i.1 + 1) * (L.eval κ * (-1 : ℂ) ^ (i.1 + 1) * p.roots.esymm (i.1 + 1))
        = ((-1 : ℂ) ^ (i.1 + 1) * (-1 : ℂ) ^ (i.1 + 1)) * (L.eval κ * p.roots.esymm (i.1 + 1)) := by
            ring
      _ = L.eval κ * p.roots.esymm (i.1 + 1) := by rw [hsign, one_mul]
  have hQ_eval :
      Q.eval κ =
        (L.eval κ) ^ M *
          MvPolynomial.eval₂ (Polynomial.evalRingHom κ) (fun i : Fin n ↦ p.roots.esymm (i.1 + 1))
            G := by
    rw [MvPolynomial.eval₂_eq']
    change (Polynomial.evalRingHom κ) Q = _
    rw [show Q = ∑ m ∈ G.support,
        G.coeff m * L ^ (M - ∑ i : Fin n, m i) *
          ∏ i : Fin n, ((-1 : Polynomial ℂ) ^ (i.1 + 1) * P.coeff (n - (i.1 + 1))) ^ m i from rfl,
      map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [map_mul, map_mul, map_pow, map_prod]
    simp_rw [map_pow, coe_evalRingHom, hvieta]
    have hm_le : ∑ i : Fin n, m i ≤ M := by
      have h1 : m.sum (fun _ e ↦ e) ≤ M := MvPolynomial.le_totalDegree hm
      rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at h1
    simp_rw [mul_pow]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    have hpow : (L.eval κ) ^ (M - ∑ i : Fin n, m i) * (L.eval κ) ^ (∑ i : Fin n, m i) =
        (L.eval κ) ^ M := by
      rw [← pow_add, Nat.sub_add_cancel hm_le]
    calc (G.coeff m).eval κ * (L.eval κ) ^ (M - ∑ i : Fin n, m i) *
            ((L.eval κ) ^ (∑ i : Fin n, m i) * ∏ i : Fin n, p.roots.esymm (i.1 + 1) ^ m i)
        = ((L.eval κ) ^ (M - ∑ i : Fin n, m i) * (L.eval κ) ^ (∑ i : Fin n, m i)) *
            ((G.coeff m).eval κ * ∏ i : Fin n, p.roots.esymm (i.1 + 1) ^ m i) := by ring
      _ = (L.eval κ) ^ M * ((G.coeff m).eval κ * ∏ i : Fin n, p.roots.esymm (i.1 + 1) ^ m i) := by
            rw [hpow]
  rw [hQ_eval]
  congr 1
  rw [← hGS]
  have hcomp :
      MvPolynomial.eval₂ (Polynomial.evalRingHom κ) y
        (MvPolynomial.aeval (fun i : Fin n ↦ MvPolynomial.esymm (Fin n) (Polynomial ℂ) (i.1 + 1))
          G) =
      MvPolynomial.eval₂ (Polynomial.evalRingHom κ)
        (fun i : Fin n ↦
          MvPolynomial.eval₂ (Polynomial.evalRingHom κ) y
            (MvPolynomial.esymm (Fin n) (Polynomial ℂ) (i.1 + 1))) G := by
    change (MvPolynomial.eval₂Hom (Polynomial.evalRingHom κ) y)
      (MvPolynomial.eval₂ (algebraMap (Polynomial ℂ) (MvPolynomial (Fin n) (Polynomial ℂ)))
        (fun i : Fin n ↦ MvPolynomial.esymm (Fin n) (Polynomial ℂ) (i.1 + 1)) G) = _
    rw [MvPolynomial.eval₂_comp_left]
    congr 1
    apply RingHom.ext
    intro a
    simp [MvPolynomial.algebraMap_eq]
  rw [hcomp]
  congr 1
  funext i
  symm
  change (MvPolynomial.eval₂Hom (Polynomial.evalRingHom κ) y)
    (MvPolynomial.esymm (Fin n) (Polynomial ℂ) (i.1 + 1)) = _
  rw [MvPolynomial.esymm, map_sum]
  simp only [map_prod, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
  rw [← hroots, Finset.esymm_map_val]

end SymmetricEvaluation

/-! ### Part 4: Polynomialization of `betheVecOneCoord`, `p`-Invariance, and Descent to `y = u^k` -/

section PolynomialDetAndDescent

/-- Numerator polynomial of `\Phi_1(p^a u; z^0)` in `u`. -/
noncomputable def phiNumPoly {n : ℕ} (μ z0 : Fin n → ℂ) (p : ℂ) (a : ℕ) : Polynomial ℂ :=
  ∏ m : Fin n, (1 - Polynomial.C (μ m * p ^ a / z0 m) * Polynomial.X)

/-- Denominator polynomial of `\Phi_1(p^a u; z^0)` in `u`. -/
noncomputable def phiDenPoly {n : ℕ} (μ z0 : Fin n → ℂ) (p : ℂ) (a : ℕ) : Polynomial ℂ :=
  ∏ m : Fin n, (Polynomial.C (μ m) - Polynomial.C (p * p ^ a / z0 m) * Polynomial.X)

/-- Common denominator polynomial `D(u) = \prod_{a < k} \prod_m (\mu_m - p^{a+1} u / z_m^0)`. -/
noncomputable def betheDenPoly {n : ℕ} (μ z0 : Fin n → ℂ) (p : ℂ) (k : ℕ) : Polynomial ℂ :=
  ∏ a ∈ Finset.range k, phiDenPoly μ z0 p a

/-- Weight coordinate `W_j(p^d u; z^0)` as a polynomial in `u`. -/
noncomputable def weightPoly {n : ℕ} (μ z0 : Fin n → ℂ) (p : ℂ) (j : Fin n) (d : ℕ) :
    Polynomial ℂ :=
  (Polynomial.C (p ^ d / z0 j) * Polynomial.X) *
    (∏ l ∈ Finset.univ.filter (fun l ↦ l < j),
      (1 - Polynomial.C (μ l * p ^ d / z0 l) * Polynomial.X)) *
    (∏ l ∈ Finset.univ.filter (fun l ↦ j < l),
      (Polynomial.C (μ l) - Polynomial.C (p ^ d / z0 l) * Polynomial.X))

/-- Cleared numerator `N_j(\kappa, u) \in (\mathbb{C}[\kappa])[u]` of `betheVecOneCoord`. -/
noncomputable def betheNumPoly {n : ℕ} (μ z0 : Fin n → ℂ) (p : ℂ) (k : ℕ) (j : Fin n) :
    Polynomial (Polynomial ℂ) :=
  ∑ d ∈ Finset.range k,
    Polynomial.C (Polynomial.X ^ d) *
      (∏ a ∈ Finset.range d, (phiNumPoly μ z0 p a).map Polynomial.C) *
      (∏ a ∈ Finset.Ico d k, (phiDenPoly μ z0 p a).map Polynomial.C) *
      (weightPoly μ z0 p j d).map Polynomial.C

private theorem phiNumPoly_eval {n : ℕ} (μ z0 : Fin n → ℂ) (p : ℂ) (a : ℕ) (u : ℂ) :
    (phiNumPoly μ z0 p a).eval u = ∏ m : Fin n, (1 - μ m * (p ^ a * u / z0 m)) := by
  rw [phiNumPoly]
  simp only [eval_prod, eval_sub, eval_one, eval_mul, eval_C, eval_X]
  exact Finset.prod_congr rfl fun m _ ↦ by ring

private theorem phiDenPoly_eval {n : ℕ} (μ z0 : Fin n → ℂ) (p : ℂ) (a : ℕ) (u : ℂ) :
    (phiDenPoly μ z0 p a).eval u = ∏ m : Fin n, (μ m - p * (p ^ a * u / z0 m)) := by
  rw [phiDenPoly]
  simp only [eval_prod, eval_sub, eval_mul, eval_C, eval_X]
  exact Finset.prod_congr rfl fun m _ ↦ by ring

private theorem weightPoly_eval {n : ℕ} (μ z0 : Fin n → ℂ) (p : ℂ) (j : Fin n) (d : ℕ) (u : ℂ) :
    (weightPoly μ z0 p j d).eval u = weightCoeffOne μ j (p ^ d * u) z0 := by
  rw [weightPoly, weightCoeffOne_def]
  simp only [eval_mul, eval_C, eval_X, eval_prod, eval_sub, eval_one]
  congr 1
  · congr 1
    · ring
    · exact Finset.prod_congr rfl fun l _ ↦ by ring
  · exact Finset.prod_congr rfl fun l _ ↦ by ring

theorem betheDenPoly_eval_ne_zero {n k : ℕ} {μ z0 : Fin n → ℂ} {p u y : ℂ}
    (hp : p ^ k = 1) (hu : u ^ k = y) (hR : ∀ m : Fin n, μ m ^ k - y / z0 m ^ k ≠ 0) :
    (betheDenPoly μ z0 p k).eval u ≠ 0 := by
  rw [betheDenPoly, eval_prod]
  refine Finset.prod_ne_zero_iff.mpr fun a _ ↦ ?_
  rw [phiDenPoly_eval]
  refine Finset.prod_ne_zero_iff.mpr fun m _ h0 ↦ hR m ?_
  have h1 : μ m = p ^ (a + 1) * (u / z0 m) := by
    calc μ m = p * (p ^ a * u / z0 m) := sub_eq_zero.mp h0
      _ = p ^ (a + 1) * (u / z0 m) := by rw [pow_succ']; ring
  have hpow : μ m ^ k = (p ^ (a + 1) * (u / z0 m)) ^ k := by rw [h1]
  rw [mul_pow, div_pow, ← pow_mul, mul_comm (a + 1) k, pow_mul, hp, one_pow, one_mul, hu] at hpow
  exact sub_eq_zero.mpr hpow

theorem betheDenPoly_mul_betheVecOneCoord {n k : ℕ} (μ z0 : Fin n → ℂ) (κ p u : ℂ) (j : Fin n)
    (hden : (betheDenPoly μ z0 p k).eval u ≠ 0) :
    (betheDenPoly μ z0 p k).eval u * betheVecOneCoord μ κ p k u z0 j =
      (betheNumPoly μ z0 p k j).eval₂ (Polynomial.evalRingHom κ) u := by
  change _ = (Polynomial.eval₂RingHom (Polynomial.evalRingHom κ) u) (betheNumPoly μ z0 p k j)
  rw [betheVecOneCoord_def, Finset.mul_sum, betheNumPoly, map_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdk : d ≤ k := (Finset.mem_range.mp hd).le
  have hsplit : (betheDenPoly μ z0 p k).eval u =
      (∏ a ∈ Finset.range d, (phiDenPoly μ z0 p a).eval u) *
        (∏ a ∈ Finset.Ico d k, (phiDenPoly μ z0 p a).eval u) := by
    rw [betheDenPoly, eval_prod, Finset.prod_range_mul_prod_Ico _ hdk]
  have hden_d : ∏ a ∈ Finset.range d, (phiDenPoly μ z0 p a).eval u ≠ 0 := by
    rw [hsplit] at hden
    exact left_ne_zero_of_mul hden
  have hphi_prod :
      (∏ a ∈ Finset.range d, (phiDenPoly μ z0 p a).eval u) *
          (∏ a ∈ Finset.range d, phiOne μ κ p (p ^ a * u) z0) =
        κ ^ d * ∏ a ∈ Finset.range d, (phiNumPoly μ z0 p a).eval u := by
    have hprod_phi :
        ∏ a ∈ Finset.range d, phiOne μ κ p (p ^ a * u) z0 =
          κ ^ d * ((∏ a ∈ Finset.range d, (phiNumPoly μ z0 p a).eval u) /
            ∏ a ∈ Finset.range d, (phiDenPoly μ z0 p a).eval u) := by
      simp_rw [phiOne_def, Finset.prod_div_distrib, ← phiNumPoly_eval, ← phiDenPoly_eval,
        Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, Finset.prod_div_distrib]
    rw [hprod_phi]
    field_simp [hden_d]
  have hev_map : ∀ q : Polynomial ℂ,
      (Polynomial.eval₂RingHom (Polynomial.evalRingHom κ) u) (q.map Polynomial.C) = q.eval u :=
    fun q ↦ by
      rw [coe_eval₂RingHom, eval₂_map]
      have hc : (Polynomial.evalRingHom κ).comp Polynomial.C = RingHom.id ℂ := by
        ext x; simp
      rw [hc, eval₂_id]
  simp only [map_mul, map_prod, hev_map, coe_eval₂RingHom, eval₂_C, coe_evalRingHom, eval_pow,
    eval_X, weightPoly_eval]
  rw [hsplit]
  calc
    (∏ a ∈ Finset.range d, (phiDenPoly μ z0 p a).eval u) *
        (∏ a ∈ Finset.Ico d k, (phiDenPoly μ z0 p a).eval u) *
        ((∏ a ∈ Finset.range d, phiOne μ κ p (p ^ a * u) z0) *
          weightCoeffOne μ j (p ^ d * u) z0)
      = ((∏ a ∈ Finset.range d, (phiDenPoly μ z0 p a).eval u) *
          ∏ a ∈ Finset.range d, phiOne μ κ p (p ^ a * u) z0) *
          (∏ a ∈ Finset.Ico d k, (phiDenPoly μ z0 p a).eval u) *
          weightCoeffOne μ j (p ^ d * u) z0 := by ring
    _ = κ ^ d * (∏ a ∈ Finset.range d, (phiNumPoly μ z0 p a).eval u) *
          (∏ a ∈ Finset.Ico d k, (phiDenPoly μ z0 p a).eval u) *
          weightCoeffOne μ j (p ^ d * u) z0 := by rw [hphi_prod]

/-- Multivariate polynomial determinant `F(\kappa, u_0, \dots, u_{n-1}) \in \mathbb{C}[\kappa][u]`
of the denominator-cleared Bethe coordinate matrix. -/
noncomputable def betheDetMvPoly {n : ℕ} (μ z0 : Fin n → ℂ) (p : ℂ) (k : ℕ) :
    MvPolynomial (Fin n) (Polynomial ℂ) :=
  Matrix.det (Matrix.of fun j i : Fin n ↦
    (betheNumPoly μ z0 p k j).eval₂ MvPolynomial.C (MvPolynomial.X i))

theorem eval₂_betheDetMvPoly {n k : ℕ} (μ z0 : Fin n → ℂ) (κ p : ℂ) (u : Fin n → ℂ)
    (hden : ∀ i : Fin n, (betheDenPoly μ z0 p k).eval (u i) ≠ 0) :
    MvPolynomial.eval₂ (Polynomial.evalRingHom κ) u (betheDetMvPoly μ z0 p k) =
      (∏ i : Fin n, (betheDenPoly μ z0 p k).eval (u i)) *
        Matrix.det (Matrix.of fun j i : Fin n ↦ betheVecOneCoord μ κ p k (u i) z0 j) := by
  change (MvPolynomial.eval₂Hom (Polynomial.evalRingHom κ) u) (betheDetMvPoly μ z0 p k) = _
  rw [betheDetMvPoly, RingHom.map_det]
  have hmat :
      (MvPolynomial.eval₂Hom (Polynomial.evalRingHom κ) u).mapMatrix
          (Matrix.of fun j i : Fin n ↦
            (betheNumPoly μ z0 p k j).eval₂ MvPolynomial.C (MvPolynomial.X i)) =
        Matrix.of fun j i : Fin n ↦
          (betheDenPoly μ z0 p k).eval (u i) *
            (Matrix.of fun j i : Fin n ↦ betheVecOneCoord μ κ p k (u i) z0 j) j i := by
    refine Matrix.ext fun j i ↦ ?_
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
    rw [betheDenPoly_mul_betheVecOneCoord μ z0 κ p (u i) j (hden i), Polynomial.hom_eval₂]
    congr 1
    · apply RingHom.ext; intro a; simp
    · simp
  rw [hmat, Matrix.det_mul_row]

private noncomputable def scaleEndo {n k : ℕ} (p : ℂ) (c : Fin n → Fin k) :
    MvPolynomial (Fin n) (Polynomial ℂ) →ₐ[Polynomial ℂ] MvPolynomial (Fin n) (Polynomial ℂ) :=
  MvPolynomial.aeval fun i ↦ MvPolynomial.C (Polynomial.C (p ^ (c i).1)) * MvPolynomial.X i

private noncomputable def shiftEndo {n : ℕ} (p : ℂ) (i₀ : Fin n) :
    MvPolynomial (Fin n) (Polynomial ℂ) →ₐ[Polynomial ℂ] MvPolynomial (Fin n) (Polynomial ℂ) :=
  MvPolynomial.aeval fun i ↦
    if i = i₀ then MvPolynomial.C (Polynomial.C p) * MvPolynomial.X i else MvPolynomial.X i

/-- Symmetric and `p`-shift-invariant polynomial
`H(\kappa, u) = \prod_{c : \mathrm{Fin}\,n \to \mathrm{Fin}\,k} F(\kappa, p^{c_i} u_i)^2`. -/
noncomputable def betheDetInvMvPoly {n : ℕ} (μ z0 : Fin n → ℂ) (p : ℂ) (k : ℕ) :
    MvPolynomial (Fin n) (Polynomial ℂ) :=
  ∏ c : Fin n → Fin k, (scaleEndo p c (betheDetMvPoly μ z0 p k)) ^ 2

private theorem eval₂_scaleEndo {n k : ℕ} (p κ : ℂ) (c : Fin n → Fin k) (u : Fin n → ℂ)
    (g : MvPolynomial (Fin n) (Polynomial ℂ)) :
    MvPolynomial.eval₂ (Polynomial.evalRingHom κ) u (scaleEndo p c g) =
      MvPolynomial.eval₂ (Polynomial.evalRingHom κ) (fun i ↦ p ^ (c i).1 * u i) g := by
  change (MvPolynomial.eval₂Hom (Polynomial.evalRingHom κ) u)
    (MvPolynomial.eval₂ (algebraMap (Polynomial ℂ) (MvPolynomial (Fin n) (Polynomial ℂ)))
      (fun i ↦ MvPolynomial.C (Polynomial.C (p ^ (c i).1)) * MvPolynomial.X i) g) = _
  rw [MvPolynomial.eval₂_comp_left]
  congr 1
  · apply RingHom.ext; intro a; simp [MvPolynomial.algebraMap_eq]
  · funext i; simp

private theorem rename_betheDetMvPoly {n : ℕ} (μ z0 : Fin n → ℂ) (p : ℂ) (k : ℕ)
    (σ : Equiv.Perm (Fin n)) :
    MvPolynomial.rename σ (betheDetMvPoly μ z0 p k) =
      (Equiv.Perm.sign σ : ℤ) • betheDetMvPoly μ z0 p k := by
  rw [betheDetMvPoly, AlgHom.map_det]
  have hmat :
      (MvPolynomial.rename σ).mapMatrix
          (Matrix.of fun j i : Fin n ↦
            (betheNumPoly μ z0 p k j).eval₂ MvPolynomial.C (MvPolynomial.X i)) =
        (Matrix.of fun j i : Fin n ↦
          (betheNumPoly μ z0 p k j).eval₂ MvPolynomial.C (MvPolynomial.X i)).submatrix id σ := by
    refine Matrix.ext fun j i ↦ ?_
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.submatrix_apply,
      id_eq]
    change (MvPolynomial.rename σ).toRingHom
      ((betheNumPoly μ z0 p k j).eval₂ MvPolynomial.C (MvPolynomial.X i)) = _
    rw [Polynomial.hom_eval₂]
    congr 1
    · apply RingHom.ext; intro a; simp
    · simp
  rw [hmat, Matrix.det_permute', zsmul_eq_mul]

private theorem isSymmetric_betheDetInvMvPoly {n : ℕ} (μ z0 : Fin n → ℂ) (p : ℂ) (k : ℕ) :
    (betheDetInvMvPoly μ z0 p k).IsSymmetric := by
  intro σ
  rw [betheDetInvMvPoly, map_prod]
  have hcomm : ∀ c : Fin n → Fin k,
      MvPolynomial.rename σ (scaleEndo p c (betheDetMvPoly μ z0 p k)) =
        (Equiv.Perm.sign σ : ℤ) • scaleEndo p (c ∘ σ.symm) (betheDetMvPoly μ z0 p k) := fun c ↦ by
    have hcomp :
        (MvPolynomial.rename σ).comp (scaleEndo p c) =
          (scaleEndo p (c ∘ σ.symm)).comp (MvPolynomial.rename σ) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [scaleEndo]
    have h1 := AlgHom.congr_fun hcomp (betheDetMvPoly μ z0 p k)
    change MvPolynomial.rename σ (scaleEndo p c (betheDetMvPoly μ z0 p k)) =
      scaleEndo p (c ∘ σ.symm) (MvPolynomial.rename σ (betheDetMvPoly μ z0 p k)) at h1
    rw [h1, rename_betheDetMvPoly, map_zsmul]
  have hsq : ∀ c : Fin n → Fin k,
      (MvPolynomial.rename σ (scaleEndo p c (betheDetMvPoly μ z0 p k))) ^ 2 =
        (scaleEndo p (c ∘ σ.symm) (betheDetMvPoly μ z0 p k)) ^ 2 := fun c ↦ by
    rw [hcomm c, zsmul_eq_mul, mul_pow]
    have hs : ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin n) (Polynomial ℂ)) ^ 2 = 1 := by
      have h1 : (Equiv.Perm.sign σ : ℤ) ^ 2 = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      exact_mod_cast h1
    rw [hs, one_mul]
  simp_rw [map_pow, hsq]
  let e : (Fin n → Fin k) ≃ (Fin n → Fin k) := Equiv.arrowCongr σ (Equiv.refl (Fin k))
  exact Fintype.prod_equiv e _ _ fun c ↦ rfl

private theorem shiftEndo_betheDetInvMvPoly {n k : ℕ} (μ z0 : Fin n → ℂ) {p : ℂ}
    (hk : 0 < k) (hp : p ^ k = 1) (i₀ : Fin n) :
    shiftEndo p i₀ (betheDetInvMvPoly μ z0 p k) = betheDetInvMvPoly μ z0 p k := by
  rw [betheDetInvMvPoly, map_prod]
  let step : Fin k ≃ Fin k :=
    { toFun := fun a ↦ ⟨(a.1 + 1) % k, Nat.mod_lt _ hk⟩
      invFun := fun a ↦ ⟨(a.1 + (k - 1)) % k, Nat.mod_lt _ hk⟩
      left_inv := fun a ↦ by
        ext; dsimp
        rw [Nat.mod_add_mod, show a.1 + 1 + (k - 1) = a.1 + k by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt a.2]
      right_inv := fun a ↦ by
        ext; dsimp
        rw [Nat.mod_add_mod, show a.1 + (k - 1) + 1 = a.1 + k by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt a.2] }
  let e : (Fin n → Fin k) ≃ (Fin n → Fin k) :=
    { toFun := fun c i ↦ if i = i₀ then step (c i) else c i
      invFun := fun c i ↦ if i = i₀ then step.symm (c i) else c i
      left_inv := fun c ↦ by funext i; by_cases h : i = i₀ <;> simp [h]
      right_inv := fun c ↦ by funext i; by_cases h : i = i₀ <;> simp [h] }
  have hcomp : ∀ c : Fin n → Fin k,
      (shiftEndo p i₀).comp (scaleEndo p c) = scaleEndo p (e c) := fun c ↦ by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, scaleEndo, shiftEndo, MvPolynomial.aeval_X, map_mul,
      MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    by_cases hi : i = i₀
    · subst hi
      simp only [↓reduceIte]
      rw [← mul_assoc, ← MvPolynomial.C_mul, ← Polynomial.C_mul]
      congr 2
      have hpow : p ^ ((c i).1 + 1) = p ^ (((c i).1 + 1) % k) := by
        have hdiv := Nat.div_add_mod ((c i).1 + 1) k
        calc p ^ ((c i).1 + 1) = p ^ (k * (((c i).1 + 1) / k) + ((c i).1 + 1) % k) := by
              rw [hdiv]
          _ = (p ^ k) ^ (((c i).1 + 1) / k) * p ^ (((c i).1 + 1) % k) := by
              rw [pow_add, pow_mul]
          _ = p ^ (((c i).1 + 1) % k) := by rw [hp, one_pow, one_mul]
      rw [← pow_succ, hpow]
      simp [e, step]
    · simp [hi, e]
  simp_rw [map_pow]
  have hfun : ∀ c : Fin n → Fin k,
      (shiftEndo p i₀ (scaleEndo p c (betheDetMvPoly μ z0 p k))) ^ 2 =
        (scaleEndo p (e c) (betheDetMvPoly μ z0 p k)) ^ 2 := fun c ↦ by
    congr 1
    exact AlgHom.congr_fun (hcomp c) (betheDetMvPoly μ z0 p k)
  simp_rw [hfun]
  exact Fintype.prod_equiv e _ _ fun c ↦ rfl

private theorem coeff_shiftEndo {n : ℕ} (p : ℂ) (i₀ : Fin n)
    (H : MvPolynomial (Fin n) (Polynomial ℂ)) (m : Fin n →₀ ℕ) :
    (shiftEndo p i₀ H).coeff m = Polynomial.C (p ^ m i₀) * H.coeff m := by
  induction H using MvPolynomial.induction_on' with
  | monomial d a =>
    dsimp only [shiftEndo]
    rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
    have hprod : (d.prod fun i e ↦
        (if i = i₀ then MvPolynomial.C (Polynomial.C p) * MvPolynomial.X i
          else MvPolynomial.X i) ^ e) =
        MvPolynomial.C (Polynomial.C (p ^ d i₀)) * MvPolynomial.monomial d 1 := by
      rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
      have hsplit : (∏ i : Fin n,
          (if i = i₀ then MvPolynomial.C (Polynomial.C p) * MvPolynomial.X i
            else MvPolynomial.X i) ^ d i) =
          (∏ i : Fin n, if i = i₀ then MvPolynomial.C (Polynomial.C (p ^ d i)) else 1) *
            ∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) (Polynomial ℂ)) ^ d i := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        by_cases hi : i = i₀
        · subst hi
          simp only [↓reduceIte, mul_pow, ← map_pow]
        · simp [hi]
      rw [hsplit, Finset.prod_ite_eq' Finset.univ i₀]
      simp only [Finset.mem_univ, ↓reduceIte]
      congr 1
      rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    rw [hprod, ← mul_assoc, ← map_mul, MvPolynomial.C_mul_monomial, mul_one,
      MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    by_cases h : d = m
    · subst h; simp [mul_comm]
    · simp [h]
  | add f g hf hg =>
    rw [map_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      Finsupp.add_apply, hf, hg, mul_add]

/-- Descent of a symmetric `p`-invariant polynomial `H(u)` to a symmetric polynomial `H_y(y)` in
`y_i = u_i^k`. -/
private theorem exists_symmetric_descend_pow {n k : ℕ} {p : ℂ}
    (hk : 0 < k) (hp : IsPrimitiveRoot p k)
    (H : MvPolynomial (Fin n) (Polynomial ℂ))
    (hsym : H.IsSymmetric) (hshift : ∀ i₀ : Fin n, shiftEndo p i₀ H = H) :
    ∃ Hy : MvPolynomial (Fin n) (Polynomial ℂ),
      Hy.IsSymmetric ∧
      MvPolynomial.aeval (fun i : Fin n ↦ (MvPolynomial.X i : MvPolynomial (Fin n) (Polynomial ℂ))
        ^ k) Hy = H := by
  classical
  have hdvd : ∀ m ∈ H.support, ∀ i : Fin n, k ∣ m i := by
    intro m hm i
    have hcoeff : H.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
    have heq := congrArg (fun f : MvPolynomial (Fin n) (Polynomial ℂ) ↦ f.coeff m) (hshift i)
    rw [coeff_shiftEndo] at heq
    have hsub : Polynomial.C (p ^ m i - 1) * H.coeff m = 0 := by
      rw [map_sub, map_one, sub_mul, one_mul, heq, sub_self]
    have hc0 : Polynomial.C (p ^ m i - 1) = 0 := (mul_eq_zero.mp hsub).resolve_right hcoeff
    have hp1 : p ^ m i = 1 := sub_eq_zero.mp (Polynomial.C_eq_zero.mp hc0)
    exact hp.dvd_of_pow_eq_one (m i) hp1
  let divK : (Fin n →₀ ℕ) → (Fin n →₀ ℕ) := fun m ↦ m.mapRange (· / k) (Nat.zero_div k)
  let Hy : MvPolynomial (Fin n) (Polynomial ℂ) :=
    ∑ m ∈ H.support, MvPolynomial.monomial (divK m) (H.coeff m)
  let powEndo :
      MvPolynomial (Fin n) (Polynomial ℂ) →ₐ[Polynomial ℂ] MvPolynomial (Fin n) (Polynomial ℂ) :=
    MvPolynomial.aeval fun i ↦ (MvPolynomial.X i) ^ k
  have hpow_mon : ∀ (d : Fin n →₀ ℕ) (a : Polynomial ℂ),
      powEndo (MvPolynomial.monomial d a) = MvPolynomial.monomial (k • d) a := fun d a ↦ by
    dsimp only [powEndo]
    rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
      MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← pow_mul, Finsupp.smul_apply, smul_eq_mul]
  have hHy_eq : powEndo Hy = H := by
    rw [map_sum]
    have hterm : ∀ m ∈ H.support,
        powEndo (MvPolynomial.monomial (divK m) (H.coeff m)) =
          MvPolynomial.monomial m (H.coeff m) := fun m hm ↦ by
      rw [hpow_mon]
      refine congrArg (fun d ↦ MvPolynomial.monomial d (H.coeff m)) ?_
      ext i
      simp only [Finsupp.smul_apply, smul_eq_mul, divK, Finsupp.mapRange_apply]
      exact Nat.mul_div_cancel' (hdvd m hm i)
    rw [Finset.sum_congr rfl hterm]
    exact (MvPolynomial.as_sum H).symm
  have hpow_inj : Function.Injective powEndo := by
    intro f g hfg
    ext d
    have hcoeff : ∀ h : MvPolynomial (Fin n) (Polynomial ℂ),
        (powEndo h).coeff (k • d) = h.coeff d := fun h ↦ by
      induction h using MvPolynomial.induction_on' with
      | monomial e a =>
        rw [hpow_mon, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
        have hiff : k • e = k • d ↔ e = d := by
          constructor
          · intro he
            ext i
            have hi := DFunLike.congr_fun he i
            simp only [Finsupp.smul_apply, smul_eq_mul] at hi
            exact Nat.eq_of_mul_eq_mul_left hk hi
          · rintro rfl; rfl
        simp [hiff]
      | add f₁ f₂ hf₁ hf₂ =>
        rw [map_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
          Finsupp.add_apply, hf₁, hf₂]
    rw [← hcoeff f, ← hcoeff g, hfg]
  have hHy_sym : Hy.IsSymmetric := by
    intro σ
    apply hpow_inj
    have hcomm : powEndo.comp (MvPolynomial.rename σ) = (MvPolynomial.rename σ).comp powEndo := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [powEndo]
    have h1 := AlgHom.congr_fun hcomm Hy
    change powEndo (MvPolynomial.rename σ Hy) = MvPolynomial.rename σ (powEndo Hy) at h1
    rw [h1, hHy_eq, hsym σ]
  exact ⟨Hy, hHy_sym, hHy_eq⟩

end PolynomialDetAndDescent

/-! ### Part 5: Cofinite Extension (Section B.4) and Distinct Eigenvalues (Remark) -/

section CofiniteExtensionAndRemark

private theorem nhdsWithin_compl_zero_neBot : (nhdsWithin (0 : ℂ) {0}ᶜ).NeBot := by
  rw [nhdsWithin_neBot]
  intro s hs
  rcases Metric.mem_nhds_iff.mp hs with ⟨r, hr, hball⟩
  refine ⟨((r / 2 : ℝ) : ℂ), hball ?_, ?_⟩
  · rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Complex.ofReal_eq_zero]
    linarith

private theorem exists_large_kappa_witness {n k : ℕ} {μ z0 : Fin n → ℂ} {p : ℂ}
    (hk : 0 < k) (hp : p ^ k = 1) (hgen : IsGenericBasisParams μ z0 k) :
    ∃ (κ : ℂ) (y u : Fin n → ℂ),
      (bethePoly μ z0 k κ).coeff n ≠ 0 ∧
      Function.Injective y ∧
      Finset.univ.val.map y = (bethePoly μ z0 k κ).roots ∧
      (∀ i, bethePolyRHS μ z0 k (y i) ≠ 0) ∧
      (∀ i, u i ^ k = y i) ∧
      (∀ i, tildePhiOne μ κ k (u i) z0 = 1) ∧
      Matrix.det (Matrix.of fun j i : Fin n ↦ betheVecOneCoord μ κ p k (u i) z0 j) ≠ 0 := by
  obtain ⟨y, u, _, hmain, hyO, huO, hBAE⟩ := exists_betheRoot_asymptotics hk hgen
  have hy_tend : ∀ i, Tendsto (y i) (nhds 0) (nhds (((μ i)⁻¹ * z0 i) ^ k)) :=
    fun i ↦ tendsto_of_sub_isBigO_pow hk (hyO i)
  have hinj := eventually_betheRoots_injective hgen hy_tend
    (fun i ↦ (hmain i).mono fun _ h ↦ h.2.2)
  have hall_main : ∀ᶠ ε in nhds (0 : ℂ), ∀ i : Fin n,
      bethePolyLHS μ z0 k (y i ε) = ε ^ k * bethePolyRHS μ z0 k (y i ε) ∧
      bethePolyRHS μ z0 k (y i ε) ≠ 0 ∧ u i ε ^ k = y i ε := eventually_all.mpr hmain
  have hall_BAE : ∀ᶠ ε in nhdsWithin (0 : ℂ) {0}ᶜ, ∀ i : Fin n,
      tildePhiOne μ ε⁻¹ k (u i ε) z0 = 1 := eventually_all.mpr hBAE
  have hdet := eventually_det_betheCoordMatrix_ne_zero hk hp hgen huO
  have hprod_μ : (∏ i : Fin n, μ i ^ k) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero k (hgen.mu_ne_zero i)
  have hprod_z : (∏ i : Fin n, -(1 / z0 i ^ k)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦
      neg_ne_zero.mpr (div_ne_zero one_ne_zero (pow_ne_zero k (hgen.z0_ne_zero i)))
  have hpow_tend : Tendsto (fun ε : ℂ ↦ ε ^ k) (nhds 0) (nhds 0) := by
    simpa [zero_pow hk.ne'] using (continuous_pow k).continuousAt (x := (0 : ℂ)) |>.tendsto
  have hne_lead : ∀ᶠ ε in nhds (0 : ℂ), ε ^ k ≠ ∏ i : Fin n, μ i ^ k :=
    hpow_tend.eventually_ne hprod_μ.symm
  have hev : ∀ᶠ ε in nhdsWithin (0 : ℂ) {0}ᶜ,
      (bethePoly μ z0 k ε⁻¹).coeff n ≠ 0 ∧
      Function.Injective (fun i ↦ y i ε) ∧
      Finset.univ.val.map (fun i ↦ y i ε) = (bethePoly μ z0 k ε⁻¹).roots ∧
      (∀ i, bethePolyRHS μ z0 k (y i ε) ≠ 0) ∧
      (∀ i, u i ε ^ k = y i ε) ∧
      (∀ i, tildePhiOne μ ε⁻¹ k (u i ε) z0 = 1) ∧
      Matrix.det (Matrix.of fun j i : Fin n ↦ betheVecOneCoord μ ε⁻¹ p k (u i ε) z0 j) ≠ 0 := by
    filter_upwards [nhdsWithin_le_nhds hall_main, nhdsWithin_le_nhds hinj,
      nhdsWithin_le_nhds hne_lead, hall_BAE, hdet, self_mem_nhdsWithin] with
      ε hε hinjε hleadε hBAEε hdetε hε0
    have hκ_lead : (bethePoly μ z0 k ε⁻¹).coeff n ≠ 0 := by
      rw [bethePoly_coeff_top]
      refine mul_ne_zero hprod_z ?_
      intro hsub
      apply hleadε
      have h1 : (ε⁻¹) ^ k * (∏ i : Fin n, μ i ^ k) = 1 := sub_eq_zero.mp hsub
      rw [inv_pow] at h1
      have h2 := congrArg (ε ^ k * ·) h1
      rw [mul_inv_cancel_left₀ (pow_ne_zero k hε0), mul_one] at h2
      exact h2.symm
    have hroot : ∀ i, (bethePoly μ z0 k ε⁻¹).IsRoot (y i ε) := fun i ↦ by
      rw [IsRoot, bethePoly_eval, (hε i).1, inv_pow, ← mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero k hε0), one_mul, sub_self]
    have hroots := roots_eq_map_of_injective (bethePoly_ne_zero_of_coeff_top hκ_lead)
      (bethePoly_natDegree_eq hκ_lead) hinjε.1 hroot
    exact ⟨hκ_lead, hinjε.1, hroots, fun i ↦ (hε i).2.1, fun i ↦ (hε i).2.2, hBAEε, hdetε⟩
  obtain ⟨ε, hε⟩ := @Filter.Eventually.exists _ _ _ nhdsWithin_compl_zero_neBot hev
  exact ⟨ε⁻¹, fun i ↦ y i ε, fun i ↦ u i ε, hε⟩

private theorem exists_nonzero_disc_poly {n k : ℕ} {μ z0 : Fin n → ℂ}
    (hk : 0 < k) (hgen : IsGenericBasisParams μ z0 k) :
    ∃ (M : ℕ) (Q : Polynomial ℂ), Q ≠ 0 ∧
      ∀ (κ : ℂ) (y : Fin n → ℂ),
        (bethePoly μ z0 k κ).coeff n ≠ 0 →
        Finset.univ.val.map y = (bethePoly μ z0 k κ).roots →
        Q.eval κ =
          ((bethePoly μ z0 k κ).coeff n) ^ M *
            ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (y i - y j) := by
  classical
  let Sdisc : MvPolynomial (Fin n) (Polynomial ℂ) :=
    ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (MvPolynomial.X i - MvPolynomial.X j)
  have hSdisc_sym : Sdisc.IsSymmetric := by
    intro σ
    rw [map_prod]
    simp_rw [map_prod, map_sub, MvPolynomial.rename_X]
    refine Fintype.prod_equiv σ _ _ fun i ↦ ?_
    refine Finset.prod_bij (fun j _ ↦ σ j) (fun j hj ↦ ?_) (fun j₁ _ j₂ _ h ↦ σ.injective h)
      (fun j hj ↦ ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩) (fun _ _ ↦ rfl)
    · rw [Finset.mem_erase] at hj ⊢
      exact ⟨fun h ↦ hj.1 (σ.injective h), Finset.mem_univ _⟩
    · rw [Finset.mem_erase] at hj ⊢
      exact ⟨fun h ↦ hj.1 (by rw [← h, σ.apply_symm_apply]), Finset.mem_univ _⟩
  obtain ⟨M, Q, hQ⟩ := exists_eval_eq_leadingCoeff_pow_mul_of_isSymmetric
    (bethePolyFamily μ z0 k) (fun j hj ↦ bethePolyFamily_coeff_eq_zero_of_gt μ z0 k hj)
    Sdisc hSdisc_sym
  have hQ_eval : ∀ (κ : ℂ) (y : Fin n → ℂ),
      (bethePoly μ z0 k κ).coeff n ≠ 0 →
      Finset.univ.val.map y = (bethePoly μ z0 k κ).roots →
      Q.eval κ =
        ((bethePoly μ z0 k κ).coeff n) ^ M *
          ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (y i - y j) := by
    intro κ y hlead hroots
    have h1 := hQ κ y (by rwa [bethePolyFamily_coeff_top_eval])
      (by rwa [bethePolyFamily_map_eval])
    rw [bethePolyFamily_coeff_top_eval] at h1
    rw [h1]
    congr 1
    simp [Sdisc]
  have hQ_ne : Q ≠ 0 := by
    obtain ⟨κ, y, _, hlead, hinj, hroots, _, _, _, _⟩ :=
      exists_large_kappa_witness (p := 1) hk (one_pow k) hgen
    intro h0
    have hne : Q.eval κ ≠ 0 := by
      rw [hQ_eval κ y hlead hroots]
      refine mul_ne_zero (pow_ne_zero M hlead) ?_
      refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
      exact sub_ne_zero.mpr fun heq ↦ (Finset.mem_erase.mp hj).1 (hinj heq).symm
    exact hne (by rw [h0, eval_zero])
  exact ⟨M, Q, hQ_ne, hQ_eval⟩

private theorem exists_nonzero_det_poly {n k : ℕ} {μ z0 : Fin n → ℂ} {p : ℂ}
    (hk : 0 < k) (hp : IsPrimitiveRoot p k) (hgen : IsGenericBasisParams μ z0 k) :
    ∃ (M : ℕ) (Q : Polynomial ℂ), Q ≠ 0 ∧
      ∀ (κ : ℂ) (y u : Fin n → ℂ),
        (bethePoly μ z0 k κ).coeff n ≠ 0 →
        Finset.univ.val.map y = (bethePoly μ z0 k κ).roots →
        (∀ i, u i ^ k = y i) →
        Q.eval κ =
          ((bethePoly μ z0 k κ).coeff n) ^ M *
            MvPolynomial.eval₂ (Polynomial.evalRingHom κ) u (betheDetInvMvPoly μ z0 p k) := by
  classical
  obtain ⟨Hy, hHy_sym, hHy_eq⟩ := exists_symmetric_descend_pow hk hp
    (betheDetInvMvPoly μ z0 p k) (isSymmetric_betheDetInvMvPoly μ z0 p k)
    (fun i₀ ↦ shiftEndo_betheDetInvMvPoly μ z0 hk hp.pow_eq_one i₀)
  obtain ⟨M, Q, hQ⟩ := exists_eval_eq_leadingCoeff_pow_mul_of_isSymmetric
    (bethePolyFamily μ z0 k) (fun j hj ↦ bethePolyFamily_coeff_eq_zero_of_gt μ z0 k hj)
    Hy hHy_sym
  have hHy_eval : ∀ (κ : ℂ) (y u : Fin n → ℂ), (∀ i, u i ^ k = y i) →
      MvPolynomial.eval₂ (Polynomial.evalRingHom κ) y Hy =
        MvPolynomial.eval₂ (Polynomial.evalRingHom κ) u (betheDetInvMvPoly μ z0 p k) := by
    intro κ y u hu
    rw [← hHy_eq]
    change _ = (MvPolynomial.eval₂Hom (Polynomial.evalRingHom κ) u)
      (MvPolynomial.eval₂ (algebraMap (Polynomial ℂ) (MvPolynomial (Fin n) (Polynomial ℂ)))
        (fun i : Fin n ↦ (MvPolynomial.X i) ^ k) Hy)
    rw [MvPolynomial.eval₂_comp_left]
    congr 1
    · apply RingHom.ext; intro a; simp [MvPolynomial.algebraMap_eq]
    · funext i; simp [hu i]
  have hQ_eval : ∀ (κ : ℂ) (y u : Fin n → ℂ),
      (bethePoly μ z0 k κ).coeff n ≠ 0 →
      Finset.univ.val.map y = (bethePoly μ z0 k κ).roots →
      (∀ i, u i ^ k = y i) →
      Q.eval κ =
        ((bethePoly μ z0 k κ).coeff n) ^ M *
          MvPolynomial.eval₂ (Polynomial.evalRingHom κ) u (betheDetInvMvPoly μ z0 p k) := by
    intro κ y u hlead hroots hu
    have h1 := hQ κ y (by rwa [bethePolyFamily_coeff_top_eval])
      (by rwa [bethePolyFamily_map_eval])
    rw [bethePolyFamily_coeff_top_eval, hHy_eval κ y u hu] at h1
    exact h1
  have hQ_ne : Q ≠ 0 := by
    obtain ⟨κ, y, u, hlead, _, hroots, hRne, hpow, hBAE, hdet⟩ :=
      exists_large_kappa_witness hk hp.pow_eq_one hgen
    intro h0
    have hne : Q.eval κ ≠ 0 := by
      rw [hQ_eval κ y u hlead hroots hpow]
      refine mul_ne_zero (pow_ne_zero M hlead) ?_
      change (MvPolynomial.eval₂Hom (Polynomial.evalRingHom κ) u) (betheDetInvMvPoly μ z0 p k) ≠ 0
      rw [betheDetInvMvPoly, map_prod]
      refine Finset.prod_ne_zero_iff.mpr fun c _ ↦ ?_
      rw [map_pow, MvPolynomial.coe_eval₂Hom, eval₂_scaleEndo]
      refine pow_ne_zero 2 ?_
      have hden_c : ∀ i : Fin n, (betheDenPoly μ z0 p k).eval (p ^ (c i).1 * u i) ≠ 0 := by
        intro i
        have hpow_c : (p ^ (c i).1 * u i) ^ k = y i := by
          rw [mul_pow, ← pow_mul, mul_comm (c i).1 k, pow_mul, hp.pow_eq_one, one_pow, one_mul,
            hpow i]
        have hRi := hRne i
        rw [bethePolyRHS_def, Finset.prod_ne_zero_iff] at hRi
        exact betheDenPoly_eval_ne_zero hp.pow_eq_one hpow_c fun m ↦ hRi m (Finset.mem_univ m)
      rw [eval₂_betheDetMvPoly μ z0 κ p (fun i ↦ p ^ (c i).1 * u i) hden_c]
      refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hden_c i) ?_
      rw [det_betheCoordMatrix_mul_p_pow hp hk hBAE (fun i ↦ (c i).1)]
      refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_) hdet
      exact inv_ne_zero (Finset.prod_ne_zero_iff.mpr fun a _ ↦
        phiOne_shift_ne_zero_of_tildePhiOne_eq_one hp hk (hBAE i) a)
    exact hne (by rw [h0, eval_zero])
  exact ⟨M, Q, hQ_ne, hQ_eval⟩

private theorem exists_pow_root_complex {k : ℕ} (hk : 0 < k) (y : ℂ) :
    ∃ u : ℂ, u ^ k = y := by
  let q : Polynomial ℂ := Polynomial.X ^ k - Polynomial.C y
  have hdeg : q.degree ≠ 0 := by
    have hnd : q.natDegree = k := by
      have hlt : (Polynomial.C y).natDegree < (Polynomial.X ^ k : Polynomial ℂ).natDegree := by
        rw [natDegree_C, natDegree_X_pow]; exact hk
      rw [natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_X_pow]
    intro h0
    have hnd0 : q.natDegree = 0 := natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
    omega
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_root q hdeg
  rw [IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hu
  exact ⟨u, hu⟩

/-- **Cofinite Bethe-basis determinant theorem (Appendix B.4)**:
Under `IsGenericBasisParams \mu z^0 k` with `0 < k` and `p` a primitive `k`-th root of unity,
for all but finitely many `\kappa \in \mathbb{C}`:
- `\kappa \ne 0`,
- `bethePoly \mu z^0 k \kappa` has degree `n` and `n` pairwise distinct nonzero roots `y_i`,
- no denominator `\mu_m^k - y_i / (z_m^0)^k` or `1 - \mu_m^k (y_i / (z_m^0)^k)` vanishes,
- for **every** choice of `k`-th roots `u_i^k = y_i`, each `u_i` is nonzero, lies in
  `masterDomain q \mu p`, solves `\tilde\Phi_1(u_i; z^0) = 1`, and the Bethe coordinate matrix
  `(betheVecOneCoord \mu \kappa p k (u_i) z^0 j)_{j,i}` has **nonzero determinant**. -/
theorem finite_exceptional_kappa_betheDet {n k : ℕ} {μ z0 : Fin n → ℂ} {p : ℂ}
    (hk : 0 < k) (hp : IsPrimitiveRoot p k) (hgen : IsGenericBasisParams μ z0 k) :
    Set.Finite {κ : ℂ | ¬ (κ ≠ 0 ∧ (bethePoly μ z0 k κ).natDegree = n ∧
      ∃ y : Fin n → ℂ,
        Function.Injective y ∧
        Finset.univ.val.map y = (bethePoly μ z0 k κ).roots ∧
        (∀ i, y i ≠ 0) ∧
        (∀ i m, μ m ^ k - y i / z0 m ^ k ≠ 0 ∧ 1 - μ m ^ k * (y i / z0 m ^ k) ≠ 0) ∧
        (∀ u : Fin n → ℂ, (∀ i, u i ^ k = y i) →
          (∀ i, u i ≠ 0) ∧
          Function.Injective u ∧
          (∀ q i, ((fun _ : Fin 1 ↦ u i), z0) ∈ masterDomain q μ p) ∧
          (∀ i, tildePhiOne μ κ k (u i) z0 = 1) ∧
          Matrix.det (Matrix.of fun j i : Fin n ↦
            betheVecOneCoord μ κ p k (u i) z0 j) ≠ 0))} := by
  obtain ⟨Md, Qd, hQd_ne, hQd⟩ := exists_nonzero_disc_poly hk hgen
  obtain ⟨Mh, Qh, hQh_ne, hQh⟩ := exists_nonzero_det_poly hk hp hgen
  let Plead : Polynomial ℂ := (bethePolyFamily μ z0 k).coeff n
  have hPlead_ne : Plead ≠ 0 := bethePolyFamily_coeff_top_ne_zero hk hgen
  let Pzero : Polynomial ℂ := Polynomial.X ^ k - Polynomial.C (∏ i : Fin n, μ i ^ k)
  have hPzero_ne : Pzero ≠ 0 := by
    intro h0
    have hnd : Pzero.natDegree = k := by
      have hlt : (Polynomial.C (∏ i : Fin n, μ i ^ k)).natDegree <
          (Polynomial.X ^ k : Polynomial ℂ).natDegree := by
        rw [natDegree_C, natDegree_X_pow]; exact hk
      rw [natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_X_pow]
    rw [h0, natDegree_zero] at hnd
    omega
  let exc : Set ℂ :=
    ({0} : Set ℂ) ∪ {κ | Plead.IsRoot κ} ∪ {κ | Pzero.IsRoot κ} ∪
      {κ | Qd.IsRoot κ} ∪ {κ | Qh.IsRoot κ}
  have hexc_fin : exc.Finite :=
    ((((Set.finite_singleton 0).union (Polynomial.finite_setOfPred_isRoot hPlead_ne)).union
      (Polynomial.finite_setOfPred_isRoot hPzero_ne)).union
      (Polynomial.finite_setOfPred_isRoot hQd_ne)).union
      (Polynomial.finite_setOfPred_isRoot hQh_ne)
  refine hexc_fin.subset fun κ hκ ↦ ?_
  by_contra hnot
  apply hκ
  have hκ0 : κ ≠ 0 := fun h ↦ hnot (Or.inl (Or.inl (Or.inl (Or.inl h))))
  have hlead : (bethePoly μ z0 k κ).coeff n ≠ 0 := by
    rw [← bethePolyFamily_coeff_top_eval]
    exact fun h ↦ hnot (Or.inl (Or.inl (Or.inl (Or.inr h))))
  have hzero : (bethePoly μ z0 k κ).eval 0 ≠ 0 := by
    rw [bethePoly_eval_zero]
    intro h
    apply hnot
    refine Or.inl (Or.inl (Or.inr ?_))
    change Pzero.IsRoot κ
    rw [IsRoot, eval_sub, eval_pow, eval_X, eval_C]
    exact h
  have hQdκ : Qd.eval κ ≠ 0 := fun h ↦ hnot (Or.inl (Or.inr h))
  have hQhκ : Qh.eval κ ≠ 0 := fun h ↦ hnot (Or.inr h)
  have hdeg : (bethePoly μ z0 k κ).natDegree = n := bethePoly_natDegree_eq hlead
  have hne0 : bethePoly μ z0 k κ ≠ 0 := bethePoly_ne_zero_of_coeff_top hlead
  obtain ⟨y, hroots, hy_root⟩ := exists_roots_enum hne0 hdeg
  have hy_inj : Function.Injective y := by
    have hprod_ne : ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (y i - y j) ≠ 0 := by
      have h := hQd κ y hlead hroots
      rw [h] at hQdκ
      exact right_ne_zero_of_mul hQdκ
    intro i j hij
    by_contra hne
    have h1 := Finset.prod_ne_zero_iff.mp hprod_ne i (Finset.mem_univ i)
    have h2 := Finset.prod_ne_zero_iff.mp h1 j
      (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ j⟩)
    exact h2 (sub_eq_zero.mpr hij)
  have hy_ne0 : ∀ i, y i ≠ 0 := fun i h0 ↦ by
    have hr : (bethePoly μ z0 k κ).eval (y i) = 0 := hy_root i
    rw [h0] at hr
    exact hzero hr
  have hy_fac : ∀ i m, μ m ^ k - y i / z0 m ^ k ≠ 0 ∧ 1 - μ m ^ k * (y i / z0 m ^ k) ≠ 0 :=
    fun i m ↦ bethePoly_root_factors_ne_zero hgen hκ0 (hy_root i) m
  refine ⟨hκ0, hdeg, y, hy_inj, hroots, hy_ne0, hy_fac, fun u hu ↦ ?_⟩
  have hdom : ∀ q i, u i ≠ 0 ∧ ((fun _ : Fin 1 ↦ u i), z0) ∈ masterDomain q μ p := fun q i ↦
    bethePoly_root_mem_masterDomain hk hp.pow_eq_one hgen hκ0 (hy_root i) (hy_ne0 i) (hu i)
  have hu_inj : Function.Injective u := fun i j hij ↦
    hy_inj (by rw [← hu i, ← hu j, hij])
  have hBAE : ∀ i, tildePhiOne μ κ k (u i) z0 = 1 := fun i ↦
    bethePoly_root_tildePhiOne_eq_one hgen hκ0 (hy_root i) (hu i)
  have hH_ne :
      (MvPolynomial.eval₂Hom (Polynomial.evalRingHom κ) u) (betheDetInvMvPoly μ z0 p k) ≠ 0 := by
    have h := hQh κ y u hlead hroots hu
    rw [h] at hQhκ
    exact right_ne_zero_of_mul hQhκ
  rw [betheDetInvMvPoly, map_prod] at hH_ne
  let c0 : Fin n → Fin k := fun _ ↦ ⟨0, hk⟩
  have hc0_ne :
      (MvPolynomial.eval₂Hom (Polynomial.evalRingHom κ) u)
        ((scaleEndo p c0 (betheDetMvPoly μ z0 p k)) ^ 2) ≠ 0 :=
    Finset.prod_ne_zero_iff.mp hH_ne c0 (Finset.mem_univ c0)
  rw [map_pow, MvPolynomial.coe_eval₂Hom, eval₂_scaleEndo] at hc0_ne
  have hF_ne : MvPolynomial.eval₂ (Polynomial.evalRingHom κ) u (betheDetMvPoly μ z0 p k) ≠ 0 := by
    have h1 : (fun i : Fin n ↦ p ^ (c0 i).1 * u i) = u := by funext i; simp [c0]
    rw [h1] at hc0_ne
    exact fun h0 ↦ hc0_ne (by rw [h0, zero_pow (by norm_num)])
  have hden : ∀ i : Fin n, (betheDenPoly μ z0 p k).eval (u i) ≠ 0 := fun i ↦
    betheDenPoly_eval_ne_zero hp.pow_eq_one (hu i) (fun m ↦ (hy_fac i m).1)
  rw [eval₂_betheDetMvPoly μ z0 κ p u hden] at hF_ne
  exact ⟨fun i ↦ (hdom 1 i).1, hu_inj, fun q i ↦ (hdom q i).2, hBAE, right_ne_zero_of_mul hF_ne⟩

/-- **Remark (Appendix B.4, distinct eigenvalues)**:
For any site `m` with `\mu_m^{2k} \ne 1` and `z_m^0 \ne 0`, distinct `k`-th powers
`u_1^k \ne u_2^k` (with nonvanishing denominators) give distinct monodromy eigenvalues
`\tilde\Psi_m(u_1; z^0) \ne \tilde\Psi_m(u_2; z^0)`. -/
theorem tildePsiOne_ne_of_pow_ne {n k : ℕ} {μ z0 : Fin n → ℂ} {m : Fin n} {u₁ u₂ : ℂ}
    (hμ2k : μ m ^ (2 * k) ≠ 1) (hz : z0 m ≠ 0) (hy : u₁ ^ k ≠ u₂ ^ k)
    (hd₁ : 1 - μ m ^ k * (u₁ ^ k / z0 m ^ k) ≠ 0)
    (hd₂ : 1 - μ m ^ k * (u₂ ^ k / z0 m ^ k) ≠ 0) :
    tildePsiOne μ k m u₁ z0 ≠ tildePsiOne μ k m u₂ z0 := by
  rw [tildePsiOne_def, tildePsiOne_def]
  intro heq
  have hcross :
      (μ m ^ k - u₁ ^ k / z0 m ^ k) * (1 - μ m ^ k * (u₂ ^ k / z0 m ^ k)) =
        (μ m ^ k - u₂ ^ k / z0 m ^ k) * (1 - μ m ^ k * (u₁ ^ k / z0 m ^ k)) :=
    (div_eq_div_iff hd₁ hd₂).mp heq
  have hdiff :
      ((μ m ^ k) ^ 2 - 1) * (u₁ ^ k / z0 m ^ k - u₂ ^ k / z0 m ^ k) = 0 := by
    calc ((μ m ^ k) ^ 2 - 1) * (u₁ ^ k / z0 m ^ k - u₂ ^ k / z0 m ^ k)
        = (μ m ^ k - u₁ ^ k / z0 m ^ k) * (1 - μ m ^ k * (u₂ ^ k / z0 m ^ k)) -
            (μ m ^ k - u₂ ^ k / z0 m ^ k) * (1 - μ m ^ k * (u₁ ^ k / z0 m ^ k)) := by ring
      _ = 0 := sub_eq_zero.mpr hcross
  have h1 : (μ m ^ k) ^ 2 - 1 ≠ 0 := by
    rw [← pow_mul, mul_comm k 2]
    exact sub_ne_zero.mpr hμ2k
  have h2 : u₁ ^ k / z0 m ^ k - u₂ ^ k / z0 m ^ k ≠ 0 := by
    rw [← sub_div]
    exact div_ne_zero (sub_ne_zero.mpr hy) (pow_ne_zero k hz)
  exact mul_ne_zero h1 h2 hdiff

/-- **Remark (Appendix B.4)** under `IsGenericBasisParams`: distinct `y_i \ne y_j` yield distinct
`\tilde\Psi_m(u_i; z^0) \ne \tilde\Psi_m(u_j; z^0)` for every `m : Fin n`. -/
theorem tildePsiOne_ne_of_isGenericBasisParams {n k : ℕ} {μ z0 : Fin n → ℂ}
    (hgen : IsGenericBasisParams μ z0 k) {y u : Fin n → ℂ} {i j : Fin n}
    (hy : y i ≠ y j) (hui : u i ^ k = y i) (huj : u j ^ k = y j) (m : Fin n)
    (hdi : 1 - μ m ^ k * (y i / z0 m ^ k) ≠ 0)
    (hdj : 1 - μ m ^ k * (y j / z0 m ^ k) ≠ 0) :
    tildePsiOne μ k m (u i) z0 ≠ tildePsiOne μ k m (u j) z0 :=
  tildePsiOne_ne_of_pow_ne (hgen.mu_pow_two_mul_ne_one m) (hgen.z0_ne_zero m)
    (by rwa [hui, huj]) (by rwa [hui]) (by rwa [huj])

/-- Combined cofinite corollary (Appendix B.4 + Remark): for all but finitely many `\kappa`,
there exist `n` distinct Bethe roots `u : Fin n \to \mathbb{C}` in `masterDomain q \mu p` whose
Bethe vectors `betheVecOne q \mu \kappa p k (u i) z^0` are linearly independent (hence nonzero and
form a basis of `WeightSpace q \mu 1`), and whose monodromy eigenvalues `\tilde\Psi_m(u_i; z^0)`
are pairwise distinct for every site `m`. -/
theorem finite_exceptional_kappa_basis_and_distinct_eigenvalues {q : ℂ} {n k : ℕ}
    {μ z0 : Fin n → ℂ} {p : ℂ} (hq : q ≠ 0) (hk : 0 < k) (hp : IsPrimitiveRoot p k)
    (hgen : IsGenericBasisParams μ z0 k) :
    Set.Finite {κ : ℂ | ¬ (κ ≠ 0 ∧
      ∃ u : Fin n → ℂ,
        Function.Injective u ∧
        (∀ i, ((fun _ : Fin 1 ↦ u i), z0) ∈ masterDomain q μ p) ∧
        (∀ i, tildePhiOne μ κ k (u i) z0 = 1) ∧
        LinearIndependent ℂ (fun i : Fin n ↦ betheVecOne q μ κ p k (u i) z0) ∧
        (∀ i, betheVecOne q μ κ p k (u i) z0 ≠ 0) ∧
        (∀ (m : Fin n) (i j : Fin n), i ≠ j →
          tildePsiOne μ k m (u i) z0 ≠ tildePsiOne μ k m (u j) z0))} := by
  refine (finite_exceptional_kappa_betheDet hk hp hgen).subset fun κ hκ hgood ↦ hκ ?_
  rcases hgood with ⟨hκ0, _, y, hy_inj, _, _, hy_fac, hall_u⟩
  choose u hu using fun i ↦ exists_pow_root_complex hk (y i)
  rcases hall_u u hu with ⟨_, hu_inj, hdom, hBAE, hdet⟩
  have hli : LinearIndependent ℂ (fun i : Fin n ↦ betheVecOne q μ κ p k (u i) z0) := by
    refine linearIndependent_of_det_ne_zero hq hgen.mu_ne_zero
      (fun i ↦ betheVecOne q μ κ p k (u i) z0) ?_
    simpa only [weightSpaceBasis_repr_betheVecOne] using hdet
  refine ⟨hκ0, u, hu_inj, fun i ↦ hdom q i, hBAE, hli, fun i ↦ hli.ne_zero i,
    fun m i j hij ↦ ?_⟩
  exact tildePsiOne_ne_of_isGenericBasisParams hgen (fun h ↦ hij (hy_inj h))
    (hu i) (hu j) m (hy_fac i m).2 (hy_fac j m).2

end CofiniteExtensionAndRemark

end

end Papers.arxiv_2609_17742
