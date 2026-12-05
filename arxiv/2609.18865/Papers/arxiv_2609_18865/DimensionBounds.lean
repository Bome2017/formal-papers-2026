module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minbo Gao, Zhengfeng Ji, Chenghua Liu,
   "Quantum Behaviors Are Not Semialgebraic", arXiv:2609.18865 (v1),
   https://arxiv.org/abs/2609.18865. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_18865.ExactSlice

import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.Trace
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Dimension Lower Bounds, Schmidt Support Rank Integrality, and Asymptotic Scaling

Reduced denominator `q_m = m / gcd(m, 2)`, SVD-free Schmidt support rank integrality for pure
and mixed finite-dimensional quantum strategies as well as arbitrary measurable shared randomness,
shared-randomness dimension-`m` realization of `curveBehavior (discreteAlpha m)`, and exact
`Theta((2 - alpha_m)^(-1))` scaling bounds for `D_m` and `D_m^{sr}`, for Minbo Gao, Zhengfeng Ji,
and Chenghua Liu, *"Quantum Behaviors Are Not Semialgebraic"* (`arXiv:2609.18865v1`).

## Main declarations

* `Papers.arxiv_2609_18865.reducedDenom`, `Papers.arxiv_2609_18865.reducedDenom_bounds`,
  `Papers.arxiv_2609_18865.reducedDenom_dvd_of_discreteAlpha_mul_eq`,
  `Papers.arxiv_2609_18865.reducedDenom_le_of_discreteAlpha_mul_eq`.
* `Papers.arxiv_2609_18865.pureState_synchronous_relations`,
  `Papers.arxiv_2609_18865.witnessF_pureState_eq_norm_sq`,
  `Papers.arxiv_2609_18865.witnessF_nonneg_of_pureState_synchronous`,
  `Papers.arxiv_2609_18865.rank_integrality_of_pureState_synchronous`,
  `Papers.arxiv_2609_18865.dimension_lower_bound_of_pureState_synchronous`.
* `Papers.arxiv_2609_18865.witnessF_nonneg_of_fixedDim_synchronous`,
  `Papers.arxiv_2609_18865.dimension_lower_bound_of_fixedDim_synchronous`,
  `Papers.arxiv_2609_18865.dimension_lower_bound_of_sharedRandomness_synchronous`.
* `Papers.arxiv_2609_18865.curveBehavior_discreteAlpha_mem_sharedRandomness`,
  `Papers.arxiv_2609_18865.minQuantumDim`, `Papers.arxiv_2609_18865.minSharedRandomnessDim`,
  `Papers.arxiv_2609_18865.dimension_lower_bound_fixedDim`,
  `Papers.arxiv_2609_18865.dimension_lower_bound_sharedRandomness`,
  `Papers.arxiv_2609_18865.minSharedRandomnessDim_bounds`,
  `Papers.arxiv_2609_18865.minQuantumDim_bounds`,
  `Papers.arxiv_2609_18865.minDim_theta_scaling`.

## Source correspondence

* `prl-Nonsemialgebraicity.tex`,  (L412--433), ,
  , and  (L1237--1341).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder InnerProductSpace Topology
open CStarAlgebra Filter MeasureTheory Set

namespace Papers.arxiv_2609_18865

/-! ### 1. Reduced Denominator `q_m = m / gcd(m, 2)` and Rank Integrality -/

section ReducedDenominator

/-- Reduced denominator `q_m = m / gcd(m, 2)` of `alpha_m = 2 - 2 / m`. -/
def reducedDenom (m : ℕ) : ℕ := m / m.gcd 2

/-- Definitional formula for `reducedDenom`. -/
theorem reducedDenom_def (m : ℕ) : reducedDenom m = m / m.gcd 2 := by rfl

/-- Elementary bounds `1 <= q_m`, `m <= 2 * q_m`, and `q_m <= m` for all `m >= 1`. -/
theorem reducedDenom_bounds {m : ℕ} (hm : 1 ≤ m) :
    1 ≤ reducedDenom m ∧ m ≤ 2 * reducedDenom m ∧ reducedDenom m ≤ m := by
  have hg_dvd_m : m.gcd 2 ∣ m := Nat.gcd_dvd_left m 2
  refine ⟨Nat.div_pos (Nat.le_of_dvd hm hg_dvd_m) (Nat.gcd_pos_of_pos_right m (by omega)),
    ?_, Nat.div_le_self m _⟩
  calc m = m.gcd 2 * reducedDenom m := (Nat.mul_div_cancel' hg_dvd_m).symm
    _ ≤ 2 * reducedDenom m :=
      Nat.mul_le_mul_right _ (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right m 2))

/-- If `m >= 3` and `discreteAlpha m * s = r` for natural numbers `s, r`, then `reducedDenom m`
divides `s` (`supp:eq:rank-integrality`). -/
theorem reducedDenom_dvd_of_discreteAlpha_mul_eq {m s r : ℕ} (hm : 3 ≤ m)
    (h : discreteAlpha m * (s : ℝ) = (r : ℝ)) : reducedDenom m ∣ s := by
  rw [discreteAlpha_def] at h
  rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hk_eq : m = 2 * k := by omega
    subst hk_eq
    have hq : reducedDenom (2 * k) = k := by
      rw [reducedDenom_def, Nat.gcd_eq_right (dvd_mul_right 2 k), Nat.mul_div_right k (by omega)]
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hreal : (((2 * k - 1 : ℕ) * s : ℕ) : ℝ) = ((k * r : ℕ) : ℝ) := by
      have hsub : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
        have : 1 ≤ 2 * k := by omega
        push_cast [this]; ring
      rw [Nat.cast_mul, Nat.cast_mul, hsub]
      have hc : (2 - 2 / ((2 * k : ℕ) : ℝ)) * (s : ℝ) * (k : ℝ) = (r : ℝ) * (k : ℝ) := by rw [h]
      push_cast at hc; field_simp [hk_ne] at hc ⊢; linarith
    have hcop : Nat.Coprime (2 * k - 1) k := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      have hd1 : 1 < Nat.gcd (2 * k - 1) k :=
        lt_of_le_of_ne (Nat.gcd_pos_of_pos_right _ (by omega)) (Ne.symm hne)
      have hsub := Nat.dvd_sub (dvd_mul_of_dvd_right (Nat.gcd_dvd_right (2 * k - 1) k) 2)
        (Nat.gcd_dvd_left (2 * k - 1) k)
      rw [show 2 * k - (2 * k - 1) = 1 by omega] at hsub
      exact Nat.not_dvd_of_pos_of_lt (by omega) hd1 hsub
    rw [hq]; exact hcop.symm.dvd_of_dvd_mul_left ⟨r, Nat.cast_injective hreal⟩
  · subst hk
    have hnot2 : ¬ 2 ∣ (2 * k + 1) := by omega
    have hg : (2 * k + 1).gcd 2 = 1 := by
      rcases (Nat.dvd_prime Nat.prime_two).mp (Nat.gcd_dvd_right (2 * k + 1) 2) with h1 | h2
      · exact h1
      · have hd := Nat.gcd_dvd_left (2 * k + 1) 2; rw [h2] at hd; exact absurd hd hnot2
    have hq : reducedDenom (2 * k + 1) = 2 * k + 1 := by rw [reducedDenom_def, hg, Nat.div_one]
    have hm_ne : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hreal : (((4 * k : ℕ) * s : ℕ) : ℝ) = (((2 * k + 1) * r : ℕ) : ℝ) := by
      push_cast
      have hc : (2 - 2 / ((2 * k + 1 : ℕ) : ℝ)) * (s : ℝ) * ((2 * k + 1 : ℕ) : ℝ) =
          (r : ℝ) * ((2 * k + 1 : ℕ) : ℝ) := by rw [h]
      push_cast at hc; field_simp [hm_ne] at hc ⊢; linarith
    have hcop : Nat.Coprime (4 * k) (2 * k + 1) := by
      rw [show 4 * k = 2 * (2 * k) by ring]
      exact (Nat.prime_two.coprime_iff_not_dvd.mpr hnot2).mul_left
        (Nat.coprime_self_add_right.mpr (by simp))
    rw [hq]; exact hcop.symm.dvd_of_dvd_mul_left ⟨r, Nat.cast_injective hreal⟩

/-- If `m >= 3`, `1 <= s`, and `discreteAlpha m * s = r` in `N`, then `reducedDenom m <= s`. -/
theorem reducedDenom_le_of_discreteAlpha_mul_eq {m s r : ℕ} (hm : 3 ≤ m) (hs : 1 ≤ s)
    (h : discreteAlpha m * (s : ℝ) = (r : ℝ)) : reducedDenom m ≤ s :=
  Nat.le_of_dvd hs (reducedDenom_dvd_of_discreteAlpha_mul_eq hm h)

end ReducedDenominator

/-! ### 2. SVD-Free Pure-State Schmidt Support and Rank Integrality -/

section PureStateSchmidt

private lemma nonneg_tensorLeftCLM {dA dB : ℕ}
    {T : EuclideanSpace ℂ (Fin dA) →L[ℂ] EuclideanSpace ℂ (Fin dA)} (hT : 0 ≤ T) :
    0 ≤ tensorLeftCLM (dB := dB) T := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
  intro ξ
  have hpos := ContinuousLinearMap.nonneg_iff_isPositive.mp hT
  rw [ContinuousLinearMap.isPositive_iff_complex] at hpos
  have hinner : ⟪tensorLeftCLM (dB := dB) T ξ, ξ⟫_ℂ =
      ∑ j : Fin dB, ⟪T (WithLp.toLp 2 fun i ↦ ξ (i, j)), WithLp.toLp 2 fun i ↦ ξ (i, j)⟫_ℂ := by
    rw [PiLp.inner_apply, Fintype.sum_prod_type, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by rw [tensorLeftCLM_apply]
  rw [hinner]
  exact ⟨by simp only [RCLike.re_to_complex, Complex.re_sum, Complex.ofReal_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by simpa [RCLike.re_to_complex] using (hpos _).1,
    by simp only [RCLike.re_to_complex, Complex.re_sum]
       exact Finset.sum_nonneg fun j _ ↦ by simpa [RCLike.re_to_complex] using (hpos _).2⟩

private lemma nonneg_tensorRightCLM {dA dB : ℕ}
    {S : EuclideanSpace ℂ (Fin dB) →L[ℂ] EuclideanSpace ℂ (Fin dB)} (hS : 0 ≤ S) :
    0 ≤ tensorRightCLM (dA := dA) S := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
  intro ξ
  have hpos := ContinuousLinearMap.nonneg_iff_isPositive.mp hS
  rw [ContinuousLinearMap.isPositive_iff_complex] at hpos
  have hinner : ⟪tensorRightCLM (dA := dA) S ξ, ξ⟫_ℂ =
      ∑ i : Fin dA, ⟪S (WithLp.toLp 2 fun j ↦ ξ (i, j)), WithLp.toLp 2 fun j ↦ ξ (i, j)⟫_ℂ := by
    rw [PiLp.inner_apply, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun j _ ↦ by rw [tensorRightCLM_apply]
  rw [hinner]
  exact ⟨by simp only [RCLike.re_to_complex, Complex.re_sum, Complex.ofReal_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by simpa [RCLike.re_to_complex] using (hpos _).1,
    by simp only [RCLike.re_to_complex, Complex.re_sum]
       exact Finset.sum_nonneg fun i _ ↦ by simpa [RCLike.re_to_complex] using (hpos _).2⟩

private lemma re_inner_nonneg_of_nonneg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →L[ℂ] H} (hA : 0 ≤ A) (v : H) :
    0 ≤ (⟪v, A v⟫_ℂ).re := by
  have hpos := ContinuousLinearMap.nonneg_iff_isPositive.mp hA
  rw [ContinuousLinearMap.isPositive_iff_complex] at hpos
  rw [show (⟪v, A v⟫_ℂ).re = (⟪A v, v⟫_ℂ).re by
    rw [← ContinuousLinearMap.adjoint_inner_left, hA.isSelfAdjoint.adjoint_eq]]
  simpa [RCLike.re_to_complex] using (hpos v).2

private lemma apply_eq_zero_of_nonneg_of_re_inner_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →L[ℂ] H} (hA : 0 ≤ A) {w : H}
    (hw : (⟪w, A w⟫_ℂ).re = 0) : A w = 0 := by
  set u : H := A w
  have hwu : ⟪w, A u⟫_ℂ = ⟪u, u⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, hA.isSelfAdjoint.adjoint_eq]
  have hquad (t : ℝ) : 0 ≤ 2 * t * ‖u‖ ^ 2 + t ^ 2 * (⟪u, A u⟫_ℂ).re := by
    have h0 := re_inner_nonneg_of_nonneg hA (w + (t : ℂ) • u)
    have hnorm : (⟪u, u⟫_ℂ).re = ‖u‖ ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; simp [sq]
    have hexp : ⟪w + (t : ℂ) • u, A (w + (t : ℂ) • u)⟫_ℂ = ⟪w, A w⟫_ℂ +
        (t : ℂ) * ⟪u, u⟫_ℂ + (t : ℂ) * ⟪u, u⟫_ℂ + ((t : ℂ) * (t : ℂ)) * ⟪u, A u⟫_ℂ := by
      rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right, inner_smul_left,
        inner_smul_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal, hwu]
      have huw : ⟪u, A w⟫_ℂ = ⟪u, u⟫_ℂ := rfl
      rw [huw]; ring
    rw [hexp, Complex.add_re, Complex.add_re, Complex.add_re, hw, zero_add,
      Complex.re_ofReal_mul, hnorm, ← Complex.ofReal_mul, Complex.re_ofReal_mul] at h0
    linarith
  by_contra hne
  have hb_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  have ha_nn := re_inner_nonneg_of_nonneg hA u
  have hden_pos : 0 < (⟪u, A u⟫_ℂ).re + 1 := by linarith
  have hbad := hquad (-‖u‖ ^ 2 / ((⟪u, A u⟫_ℂ).re + 1))
  have hcalc : 2 * (-‖u‖ ^ 2 / ((⟪u, A u⟫_ℂ).re + 1)) * ‖u‖ ^ 2 +
      (-‖u‖ ^ 2 / ((⟪u, A u⟫_ℂ).re + 1)) ^ 2 * (⟪u, A u⟫_ℂ).re =
      -((‖u‖ ^ 2) ^ 2 * ((⟪u, A u⟫_ℂ).re + 2)) / ((⟪u, A u⟫_ℂ).re + 1) ^ 2 := by
    field_simp [hden_pos.ne']; ring
  rw [hcalc] at hbad
  exact absurd hbad (not_le.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity))
    (by positivity)))

private lemma contraction_mul_one_sub_nonneg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT0 : 0 ≤ T) (hT1 : 0 ≤ 1 - T)
    (v : H) :
    0 ≤ (⟪v, (T - T * T) v⟫_ℂ).re ∧
      ((⟪v, (T - T * T) v⟫_ℂ).re = 0 → (T - T * T) v = 0) := by
  have hid : T - T * T = T * (1 - T) * T + (1 - T) * T * (1 - T) := by noncomm_ring
  have h1 : (⟪v, (T * (1 - T) * T) v⟫_ℂ).re = (⟪T v, (1 - T) (T v)⟫_ℂ).re := by
    rw [show ⟪v, (T * (1 - T) * T) v⟫_ℂ = ⟪T v, (1 - T) (T v)⟫_ℂ by
      change ⟪v, T ((1 - T) (T v))⟫_ℂ = _
      rw [← ContinuousLinearMap.adjoint_inner_left, hT0.isSelfAdjoint.adjoint_eq]]
  have h2 : (⟪v, ((1 - T) * T * (1 - T)) v⟫_ℂ).re = (⟪(1 - T) v, T ((1 - T) v)⟫_ℂ).re := by
    rw [show ⟪v, ((1 - T) * T * (1 - T)) v⟫_ℂ = ⟪(1 - T) v, T ((1 - T) v)⟫_ℂ by
      change ⟪v, (1 - T) (T ((1 - T) v))⟫_ℂ = _
      rw [← ContinuousLinearMap.adjoint_inner_left, hT1.isSelfAdjoint.adjoint_eq]]
  have hsum : (⟪v, (T - T * T) v⟫_ℂ).re =
      (⟪T v, (1 - T) (T v)⟫_ℂ).re + (⟪(1 - T) v, T ((1 - T) v)⟫_ℂ).re := by
    rw [hid, add_apply, inner_add_right, Complex.add_re, h1, h2]
  have hp1 := re_inner_nonneg_of_nonneg hT1 (T v)
  have hp2 := re_inner_nonneg_of_nonneg hT0 ((1 - T) v)
  refine ⟨by linarith, fun hz ↦ ?_⟩
  have hzero := apply_eq_zero_of_nonneg_of_re_inner_eq_zero hT1 (w := T v) (by linarith)
  change T v - T (T v) = 0; simpa [sub_apply, one_apply_eq_self] using hzero

private lemma povm_one_sub_eq_zero_outcome {d : ℕ}
    {E : Input4 → Output2 → EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)}
    (hE : IsFiniteDimPOVM E) (i : Input4) : E i 0 = 1 - E i 1 :=
  eq_sub_of_add_eq (by simpa [Fin.sum_univ_two] using (isFiniteDimPOVM_iff.mp hE).2 i)

/-- For a synchronous pure-state finite-dimensional POVM strategy, `X_i = E_i^1 \otimes I` and
`Y_i = I \otimes G_i^1` satisfy `X_i \psi = Y_i \psi` and `(X_i - X_i^2) \psi = 0`,
`(Y_i - Y_i^2) \psi = 0` (`L1265--1273`). -/
theorem pureState_synchronous_relations {dA dB : ℕ}
    {ψ : EuclideanSpace ℂ (Fin dA × Fin dB)}
    {E : Input4 → Output2 → EuclideanSpace ℂ (Fin dA) →L[ℂ] EuclideanSpace ℂ (Fin dA)}
    {G : Input4 → Output2 → EuclideanSpace ℂ (Fin dB) →L[ℂ] EuclideanSpace ℂ (Fin dB)}
    (hE : IsFiniteDimPOVM E) (hG : IsFiniteDimPOVM G)
    (hsync : IsSynchronous (povmCorrelationTable (pureStateDensity ψ) E G)) (i : Input4) :
    tensorLeftCLM (dB := dB) (E i 1) ψ = tensorRightCLM (dA := dA) (G i 1) ψ ∧
      (tensorLeftCLM (dB := dB) (E i 1) -
        tensorLeftCLM (dB := dB) (E i 1) * tensorLeftCLM (dB := dB) (E i 1)) ψ = 0 ∧
      (tensorRightCLM (dA := dA) (G i 1) -
        tensorRightCLM (dA := dA) (G i 1) * tensorRightCLM (dA := dA) (G i 1)) ψ = 0 := by
  set X := tensorLeftCLM (dB := dB) (E i 1)
  set Y := tensorRightCLM (dA := dA) (G i 1)
  have hX0 : 0 ≤ X := nonneg_tensorLeftCLM ((isFiniteDimPOVM_iff.mp hE).1 i 1)
  have hY0 : 0 ≤ Y := nonneg_tensorRightCLM ((isFiniteDimPOVM_iff.mp hG).1 i 1)
  have hsubX : tensorLeftCLM (dB := dB) (E i 0) = 1 - X := by
    ext ξ p; simp [X, povm_one_sub_eq_zero_outcome hE i, tensorLeftCLM_apply]
  have hsubY : tensorRightCLM (dA := dA) (G i 0) = 1 - Y := by
    ext ξ p; simp [Y, povm_one_sub_eq_zero_outcome hG i, tensorRightCLM_apply]
  have hX1 : 0 ≤ 1 - X := hsubX ▸ nonneg_tensorLeftCLM ((isFiniteDimPOVM_iff.mp hE).1 i 0)
  have hY1 : 0 ≤ 1 - Y := hsubY ▸ nonneg_tensorRightCLM ((isFiniteDimPOVM_iff.mp hG).1 i 0)
  have hsync' := isSynchronous_binary_iff.mp hsync i
  have hr10 : (⟪ψ, (X * (1 - Y)) ψ⟫_ℂ).re = 0 := by
    have h := hsync'.1
    rwa [povmCorrelationTable_pureStateDensity, pvmCorrelationTable_apply, hsubY] at h
  have hr01 : (⟪ψ, ((1 - X) * Y) ψ⟫_ℂ).re = 0 := by
    have h := hsync'.2
    rwa [povmCorrelationTable_pureStateDensity, pvmCorrelationTable_apply, hsubX] at h
  have hid : ⟪(X - Y) ψ, (X - Y) ψ⟫_ℂ + ⟪ψ, (X - X * X) ψ⟫_ℂ + ⟪ψ, (Y - Y * Y) ψ⟫_ℂ =
      ⟪ψ, (X * (1 - Y)) ψ⟫_ℂ + ⟪ψ, ((1 - X) * Y) ψ⟫_ℂ := by
    have hsub_adj : (X - Y).adjoint = X - Y := by
      rw [map_sub, hX0.isSelfAdjoint.adjoint_eq, hY0.isSelfAdjoint.adjoint_eq]
    have hXY_inner : ⟪(X - Y) ψ, (X - Y) ψ⟫_ℂ = ⟪ψ, ((X - Y) * (X - Y)) ψ⟫_ℂ := by
      calc ⟪(X - Y) ψ, (X - Y) ψ⟫_ℂ = ⟪(X - Y).adjoint ψ, (X - Y) ψ⟫_ℂ := by rw [hsub_adj]
        _ = ⟪ψ, ((X - Y) * (X - Y)) ψ⟫_ℂ := ContinuousLinearMap.adjoint_inner_left _ _ _
    rw [hXY_inner, ← inner_add_right, ← inner_add_right, ← inner_add_right]
    congr 1
    have hsum_op : (X - Y) * (X - Y) + (X - X * X) + (Y - Y * Y) =
        X * (1 - Y) + (1 - X) * Y := by
      calc (X - Y) * (X - Y) + (X - X * X) + (Y - Y * Y)
          = X + Y - X * Y - Y * X := by noncomm_ring
        _ = X + Y - X * Y - X * Y := by rw [tensorLeftCLM_mul_tensorRightCLM]
        _ = X * (1 - Y) + (1 - X) * Y := by noncomm_ring
    rw [← add_apply, ← add_apply, hsum_op, add_apply]
  have hre := congrArg Complex.re hid
  have hnorm_re : (⟪(X - Y) ψ, (X - Y) ψ⟫_ℂ).re = ‖(X - Y) ψ‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]; simp [sq]
  rw [Complex.add_re, Complex.add_re, Complex.add_re, hnorm_re, hr10, hr01, add_zero] at hre
  have hX_nn := contraction_mul_one_sub_nonneg hX0 hX1 ψ
  have hY_nn := contraction_mul_one_sub_nonneg hY0 hY1 ψ
  have hnorm0 : ‖(X - Y) ψ‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖(X - Y) ψ‖, hX_nn.1, hY_nn.1]
  exact ⟨sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)),
    hX_nn.2 (by linarith [sq_nonneg ‖(X - Y) ψ‖, hX_nn.1, hY_nn.1]),
    hY_nn.2 (by linarith [sq_nonneg ‖(X - Y) ψ‖, hX_nn.1, hY_nn.1])⟩

/-- Witness identity `F(r, alpha) = ||((sum_i E_i^1 \otimes I) - alpha I) psi||^2` for any
synchronous pure-state realization (`L1294`). -/
theorem witnessF_pureState_eq_norm_sq {dA dB : ℕ}
    {ψ : EuclideanSpace ℂ (Fin dA × Fin dB)} (hψ : ‖ψ‖ = 1)
    {E : Input4 → Output2 → EuclideanSpace ℂ (Fin dA) →L[ℂ] EuclideanSpace ℂ (Fin dA)}
    {G : Input4 → Output2 → EuclideanSpace ℂ (Fin dB) →L[ℂ] EuclideanSpace ℂ (Fin dB)}
    (hE : IsFiniteDimPOVM E) (hG : IsFiniteDimPOVM G)
    (hsync : IsSynchronous (povmCorrelationTable (pureStateDensity ψ) E G)) (α : ℝ) :
    witnessF (povmCorrelationTable (pureStateDensity ψ) E G) α =
      ‖((∑ i : Input4, tensorLeftCLM (dB := dB) (E i 1)) - (α : ℂ) • 1) ψ‖ ^ 2 := by
  let X := fun i : Input4 ↦ tensorLeftCLM (dB := dB) (E i 1)
  have hrel := fun i ↦ pureState_synchronous_relations hE hG hsync i
  have hX_adj (i : Input4) : (X i).adjoint = X i :=
    (nonneg_tensorLeftCLM ((isFiniteDimPOVM_iff.mp hE).1 i 1)).isSelfAdjoint.adjoint_eq
  have hp11 (i j : Input4) :
      (⟪X i ψ, X j ψ⟫_ℂ).re = povmCorrelationTable (pureStateDensity ψ) E G i j 1 1 := by
    rw [povmCorrelationTable_pureStateDensity, pvmCorrelationTable_apply, (hrel j).1]
    change (⟪X i ψ, tensorRightCLM (dA := dA) (G j 1) ψ⟫_ℂ).re =
      (⟪ψ, (X i * tensorRightCLM (dA := dA) (G j 1)) ψ⟫_ℂ).re
    rw [← ContinuousLinearMap.adjoint_inner_right, hX_adj i]; rfl
  have hp_diag (i : Input4) :
      (⟪X i ψ, ψ⟫_ℂ).re = povmCorrelationTable (pureStateDensity ψ) E G i i 1 1 ∧
        (⟪ψ, X i ψ⟫_ℂ).re = povmCorrelationTable (pureStateDensity ψ) E G i i 1 1 := by
    have hXi_sq : X i (X i ψ) = X i ψ := by
      have h := (hrel i).2.1; rw [sub_apply, sub_eq_zero] at h; exact h.symm
    have hself : ⟪X i ψ, X i ψ⟫_ℂ = ⟪ψ, X i ψ⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, hX_adj i, hXi_sq]
    have hleft : ⟪X i ψ, ψ⟫_ℂ = ⟪X i ψ, X i ψ⟫_ℂ := by
      calc ⟪X i ψ, ψ⟫_ℂ = ⟪X i (X i ψ), ψ⟫_ℂ := by rw [hXi_sq]
        _ = ⟪(X i).adjoint (X i ψ), ψ⟫_ℂ := by rw [hX_adj i]
        _ = ⟪X i ψ, X i ψ⟫_ℂ := ContinuousLinearMap.adjoint_inner_left _ _ _
    exact ⟨by rw [hleft, hp11 i i], by rw [← hself, hp11 i i]⟩
  set S := ∑ i : Input4, X i
  have hS_ψ : S ψ = ∑ i : Input4, X i ψ := sum_apply _ _ _
  have hSS : (⟪S ψ, S ψ⟫_ℂ).re =
      ∑ i : Input4, ∑ j : Input4, povmCorrelationTable (pureStateDensity ψ) E G i j 1 1 := by
    rw [hS_ψ, sum_inner, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [inner_sum, Complex.re_sum]; exact Finset.sum_congr rfl fun j _ ↦ hp11 i j
  have hS1 : (⟪S ψ, (α : ℂ) • ψ⟫_ℂ).re =
      α * ∑ i : Input4, povmCorrelationTable (pureStateDensity ψ) E G i i 1 1 := by
    rw [hS_ψ, inner_smul_right, sum_inner, Complex.re_ofReal_mul, Complex.re_sum]
    exact congrArg (α * ·) (Finset.sum_congr rfl fun i _ ↦ (hp_diag i).1)
  have h1S : (⟪(α : ℂ) • ψ, S ψ⟫_ℂ).re =
      α * ∑ i : Input4, povmCorrelationTable (pureStateDensity ψ) E G i i 1 1 := by
    rw [hS_ψ, inner_smul_left, Complex.conj_ofReal, inner_sum, Complex.re_ofReal_mul,
      Complex.re_sum]
    exact congrArg (α * ·) (Finset.sum_congr rfl fun i _ ↦ (hp_diag i).2)
  have h11 : (⟪(α : ℂ) • ψ, (α : ℂ) • ψ⟫_ℂ).re = α ^ 2 := by
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K, hψ]
    simp [sq]
  have hnorm_re : ‖(S - (α : ℂ) • 1) ψ‖ ^ 2 =
      (⟪(S - (α : ℂ) • 1) ψ, (S - (α : ℂ) • 1) ψ⟫_ℂ).re := by
    rw [inner_self_eq_norm_sq_to_K]; simp [sq]
  rw [hnorm_re, show (S - (α : ℂ) • 1) ψ = S ψ - (α : ℂ) • ψ by simp, inner_sub_left,
    inner_sub_right, inner_sub_right, Complex.sub_re, Complex.sub_re, Complex.sub_re, hSS, hS1,
    h1S, h11, witnessF_def]
  ring

/-- Nonnegativity of `witnessF r alpha` for every synchronous pure-state strategy. -/
theorem witnessF_nonneg_of_pureState_synchronous {dA dB : ℕ}
    {ψ : EuclideanSpace ℂ (Fin dA × Fin dB)} (hψ : ‖ψ‖ = 1)
    {E : Input4 → Output2 → EuclideanSpace ℂ (Fin dA) →L[ℂ] EuclideanSpace ℂ (Fin dA)}
    {G : Input4 → Output2 → EuclideanSpace ℂ (Fin dB) →L[ℂ] EuclideanSpace ℂ (Fin dB)}
    (hE : IsFiniteDimPOVM E) (hG : IsFiniteDimPOVM G)
    (hsync : IsSynchronous (povmCorrelationTable (pureStateDensity ψ) E G)) (α : ℝ) :
    0 ≤ witnessF (povmCorrelationTable (pureStateDensity ψ) E G) α := by
  rw [witnessF_pureState_eq_norm_sq hψ hE hG hsync α]; exact sq_nonneg _

private lemma schmidtSupport_rank_integrality_left {dA dB : ℕ}
    {ψ : EuclideanSpace ℂ (Fin dA × Fin dB)} (hψ : ‖ψ‖ = 1)
    {E₁ : Input4 → EuclideanSpace ℂ (Fin dA) →L[ℂ] EuclideanSpace ℂ (Fin dA)}
    {G₁ : Input4 → EuclideanSpace ℂ (Fin dB) →L[ℂ] EuclideanSpace ℂ (Fin dB)}
    (hXY : ∀ i : Input4, tensorLeftCLM (dB := dB) (E₁ i) ψ = tensorRightCLM (dA := dA) (G₁ i) ψ)
    (hIdemp : ∀ i : Input4, (tensorLeftCLM (dB := dB) (E₁ i) -
      tensorLeftCLM (dB := dB) (E₁ i) * tensorLeftCLM (dB := dB) (E₁ i)) ψ = 0)
    {α : ℝ}
    (hSum : ((∑ i : Input4, tensorLeftCLM (dB := dB) (E₁ i)) - (α : ℂ) • 1) ψ = 0) :
    ∃ (s r : ℕ), 1 ≤ s ∧ s ≤ dA ∧ α * (s : ℝ) = (r : ℝ) := by
  let col : Fin dB → EuclideanSpace ℂ (Fin dA) := fun j ↦ WithLp.toLp 2 fun k ↦ ψ (k, j)
  let V : Submodule ℂ (EuclideanSpace ℂ (Fin dA)) := Submodule.span ℂ (Set.range col)
  have hcol_mem (j : Fin dB) : col j ∈ V := Submodule.subset_span ⟨j, rfl⟩
  have hV_pos : 1 ≤ Module.finrank ℂ V := by
    have hψ_ne : ψ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hψ; norm_num at hψ
    obtain ⟨⟨k₀, j₀⟩, hkj⟩ : ∃ p : Fin dA × Fin dB, ψ p ≠ 0 := by
      by_contra! hall; exact hψ_ne (by ext p; exact hall p)
    have hcol_ne : (⟨col j₀, hcol_mem j₀⟩ : V) ≠ 0 := fun h0 ↦
      hkj (congrArg (fun x : V ↦ (x.1 : EuclideanSpace ℂ (Fin dA)) k₀) h0)
    have : Nontrivial V := ⟨⟨⟨col j₀, hcol_mem j₀⟩, 0, hcol_ne⟩⟩
    exact Module.finrank_pos
  have hV_le : Module.finrank ℂ V ≤ dA :=
    (Submodule.finrank_le V).trans_eq finrank_euclideanSpace_fin
  have hE_col (i : Input4) (j : Fin dB) :
      E₁ i (col j) = ∑ l : Fin dB, (G₁ i (PiLp.single 2 l (1 : ℂ)) j) • col l := by
    ext k
    have hxy := congrArg (fun v : EuclideanSpace ℂ (Fin dA × Fin dB) ↦ v (k, j)) (hXY i)
    rw [tensorLeftCLM_apply, tensorRightCLM_apply] at hxy
    have hrow : (WithLp.toLp 2 fun l ↦ ψ (k, l) : EuclideanSpace ℂ (Fin dB)) =
        ∑ l : Fin dB, ψ (k, l) • PiLp.single 2 l (1 : ℂ) := by ext l; simp [Pi.single_apply]
    have hrhs : G₁ i (WithLp.toLp 2 fun l ↦ ψ (k, l)) j =
        ∑ l : Fin dB, ψ (k, l) * G₁ i (PiLp.single 2 l (1 : ℂ)) j := by
      rw [hrow, map_sum]; simp [smul_eq_mul]
    rw [hxy, hrhs]; simp [col, mul_comm]
  have hV_inv (i : Input4) : ∀ v ∈ V, E₁ i v ∈ V := fun v hv ↦ by
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb ↦ by
      rw [map_add]; exact V.add_mem ha hb) (fun c _ _ ha ↦ by
      rw [map_smul]; exact V.smul_mem c ha) hv
    rintro _ ⟨j, rfl⟩; rw [hE_col i j]
    exact V.sum_mem fun l _ ↦ V.smul_mem _ (hcol_mem l)
  let P : Input4 → V →ₗ[ℂ] V := fun i ↦ (E₁ i).toLinearMap.restrict (hV_inv i)
  have hP_idemp (i : Input4) : P i ∘ₗ P i = P i := by
    ext1 ⟨v, hv⟩; apply Subtype.ext; change E₁ i (E₁ i v) = E₁ i v
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ hx hy ↦ by
      simp only [map_add, hx, hy]) (fun _ _ _ hx ↦ by simp only [map_smul, hx]) hv
    rintro _ ⟨j, rfl⟩; ext k
    have hid := congrArg (fun w : EuclideanSpace ℂ (Fin dA × Fin dB) ↦ w (k, j)) (hIdemp i)
    change E₁ i (col j) k - E₁ i (E₁ i (col j)) k = 0 at hid
    exact (sub_eq_zero.mp hid).symm
  have hP_sum : ∑ i : Input4, P i = (α : ℂ) • (LinearMap.id : V →ₗ[ℂ] V) := by
    ext1 ⟨v, hv⟩; apply Subtype.ext; change (∑ i : Input4, E₁ i v) = (α : ℂ) • v
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ hx hy ↦ by
      simp only [map_add, Finset.sum_add_distrib, hx, hy, smul_add]) (fun c x _ hx ↦ by
      simp only [map_smul, ← Finset.smul_sum, hx, smul_comm c (α : ℂ) x]) hv
    rintro _ ⟨j, rfl⟩; ext k
    have hsum := congrArg (fun w : EuclideanSpace ℂ (Fin dA × Fin dB) ↦ w (k, j)) hSum
    rw [sub_apply, sum_apply, smul_apply, one_apply_eq_self, PiLp.sub_apply] at hsum
    have hsum0 : (∑ i : Input4, E₁ i (col j) k) - (α : ℂ) * col j k = 0 := by
      simpa [col, tensorLeftCLM_apply] using hsum
    simpa using sub_eq_zero.mp hsum0
  have htr_id : LinearMap.trace ℂ V (∑ i : Input4, P i) = (α : ℂ) * (Module.finrank ℂ V : ℂ) := by
    rw [hP_sum, map_smul, LinearMap.trace_id, smul_eq_mul]
  have htr_sum : LinearMap.trace ℂ V (∑ i : Input4, P i) =
      ((∑ i : Input4, Module.finrank ℂ (LinearMap.range (P i)) : ℕ) : ℂ) := by
    rw [map_sum, Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ ↦
      ((LinearMap.isProj_range_iff_isIdempotentElem (P i)).mpr (hP_idemp i)).trace
  have hre := congrArg Complex.re (htr_id.symm.trans htr_sum)
  rw [Complex.re_ofReal_mul, Complex.natCast_re, Complex.natCast_re] at hre
  exact ⟨Module.finrank ℂ V, ∑ i : Input4, Module.finrank ℂ (LinearMap.range (P i)),
    hV_pos, hV_le, hre⟩

/-- SVD-free Schmidt support rank integrality for synchronous pure-state behaviors satisfying
`witnessF r alpha = 0` (`supp:eq:rank-integrality`). -/
theorem rank_integrality_of_pureState_synchronous {dA dB : ℕ}
    {ψ : EuclideanSpace ℂ (Fin dA × Fin dB)} (hψ : ‖ψ‖ = 1)
    {E : Input4 → Output2 → EuclideanSpace ℂ (Fin dA) →L[ℂ] EuclideanSpace ℂ (Fin dA)}
    {G : Input4 → Output2 → EuclideanSpace ℂ (Fin dB) →L[ℂ] EuclideanSpace ℂ (Fin dB)}
    (hE : IsFiniteDimPOVM E) (hG : IsFiniteDimPOVM G)
    (hsync : IsSynchronous (povmCorrelationTable (pureStateDensity ψ) E G))
    {α : ℝ} (hwit : witnessF (povmCorrelationTable (pureStateDensity ψ) E G) α = 0) :
    (∃ s r : ℕ, 1 ≤ s ∧ s ≤ dA ∧ α * (s : ℝ) = (r : ℝ)) ∧
      (∃ s r : ℕ, 1 ≤ s ∧ s ≤ dB ∧ α * (s : ℝ) = (r : ℝ)) := by
  have hrel := fun i ↦ pureState_synchronous_relations hE hG hsync i
  have hsq : ‖((∑ i : Input4, tensorLeftCLM (dB := dB) (E i 1)) - (α : ℂ) • 1) ψ‖ ^ 2 = 0 := by
    rw [← witnessF_pureState_eq_norm_sq hψ hE hG hsync α, hwit]
  have hSum_L : ((∑ i : Input4, tensorLeftCLM (dB := dB) (E i 1)) - (α : ℂ) • 1) ψ = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hleft := schmidtSupport_rank_integrality_left hψ (fun i ↦ (hrel i).1)
    (fun i ↦ (hrel i).2.1) hSum_L
  let ψ' : EuclideanSpace ℂ (Fin dB × Fin dA) := WithLp.toLp 2 fun p ↦ ψ (p.2, p.1)
  have hψ' : ‖ψ'‖ = 1 := by
    have hsq' : ‖ψ'‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]
      have hsq1 : ‖ψ‖ ^ 2 = 1 := by rw [hψ]; norm_num
      simpa [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, ψ'] using hsq1
    nlinarith [norm_nonneg ψ']
  have hswapL (i : Input4) (j : Fin dB) (k : Fin dA) :
      tensorLeftCLM (dB := dA) (G i 1) ψ' (j, k) =
        tensorRightCLM (dA := dA) (G i 1) ψ (k, j) := by
    rw [tensorLeftCLM_apply, tensorRightCLM_apply]
  have hswapR (i : Input4) (j : Fin dB) (k : Fin dA) :
      tensorRightCLM (dA := dB) (E i 1) ψ' (j, k) =
        tensorLeftCLM (dB := dB) (E i 1) ψ (k, j) := by
    rw [tensorRightCLM_apply, tensorLeftCLM_apply]
  have hXY' (i : Input4) :
      tensorLeftCLM (dB := dA) (G i 1) ψ' = tensorRightCLM (dA := dB) (E i 1) ψ' := by
    ext ⟨j, k⟩; rw [hswapL, hswapR, (hrel i).1]
  have hIdemp' (i : Input4) :
      (tensorLeftCLM (dB := dA) (G i 1) -
        tensorLeftCLM (dB := dA) (G i 1) * tensorLeftCLM (dB := dA) (G i 1)) ψ' = 0 := by
    ext ⟨j, k⟩
    have hid := congrArg (fun v : EuclideanSpace ℂ (Fin dA × Fin dB) ↦ v (k, j)) (hrel i).2.2
    rw [sub_apply, PiLp.sub_apply] at hid ⊢
    have hL2 : (tensorLeftCLM (dB := dA) (G i 1) * tensorLeftCLM (dB := dA) (G i 1)) ψ' (j, k) =
        (tensorRightCLM (dA := dA) (G i 1) * tensorRightCLM (dA := dA) (G i 1)) ψ (k, j) := by
      change tensorLeftCLM (dB := dA) (G i 1) (tensorLeftCLM (dB := dA) (G i 1) ψ') (j, k) =
        tensorRightCLM (dA := dA) (G i 1) (tensorRightCLM (dA := dA) (G i 1) ψ) (k, j)
      rw [tensorLeftCLM_apply, tensorRightCLM_apply]
      have hcol : (WithLp.toLp 2 fun l ↦ tensorLeftCLM (dB := dA) (G i 1) ψ' (l, k)) =
          WithLp.toLp 2 fun l ↦ tensorRightCLM (dA := dA) (G i 1) ψ (k, l) := by
        ext l; exact hswapL i l k
      rw [hcol]
    rw [hswapL, hL2]; simpa using hid
  have hSum' : ((∑ i : Input4, tensorLeftCLM (dB := dA) (G i 1)) - (α : ℂ) • 1) ψ' = 0 := by
    ext ⟨j, k⟩
    have hsum := congrArg (fun v : EuclideanSpace ℂ (Fin dA × Fin dB) ↦ v (k, j)) hSum_L
    rw [sub_apply, sum_apply, smul_apply, one_apply_eq_self, PiLp.sub_apply] at hsum
    have heq : (∑ i : Input4, tensorLeftCLM (dB := dA) (G i 1)) ψ' (j, k) =
        (∑ i : Input4, tensorLeftCLM (dB := dB) (E i 1)) ψ (k, j) := by
      rw [sum_apply, sum_apply]; simp only [WithLp.ofLp_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hswapL, (hrel i).1]
    rw [sub_apply, PiLp.sub_apply, smul_apply, one_apply_eq_self, heq]
    simpa [ψ'] using hsum
  exact ⟨hleft, schmidtSupport_rank_integrality_left hψ' hXY' hIdemp' hSum'⟩

/-- Local dimension lower bounds `reducedDenom m <= dA` and `reducedDenom m <= dB` for any
synchronous pure-state strategy realizing `witnessF r (discreteAlpha m) = 0`. -/
theorem dimension_lower_bound_of_pureState_synchronous {m dA dB : ℕ} (hm : 3 ≤ m)
    {ψ : EuclideanSpace ℂ (Fin dA × Fin dB)} (hψ : ‖ψ‖ = 1)
    {E : Input4 → Output2 → EuclideanSpace ℂ (Fin dA) →L[ℂ] EuclideanSpace ℂ (Fin dA)}
    {G : Input4 → Output2 → EuclideanSpace ℂ (Fin dB) →L[ℂ] EuclideanSpace ℂ (Fin dB)}
    (hE : IsFiniteDimPOVM E) (hG : IsFiniteDimPOVM G)
    (hsync : IsSynchronous (povmCorrelationTable (pureStateDensity ψ) E G))
    (hwit : witnessF (povmCorrelationTable (pureStateDensity ψ) E G) (discreteAlpha m) = 0) :
    reducedDenom m ≤ dA ∧ reducedDenom m ≤ dB := by
  obtain ⟨⟨sA, _, hsA1, hsAdA, hA⟩, ⟨sB, _, hsB1, hsBdB, hB⟩⟩ :=
    rank_integrality_of_pureState_synchronous hψ hE hG hsync hwit
  exact ⟨(reducedDenom_le_of_discreteAlpha_mul_eq hm hsA1 hA).trans hsAdA,
    (reducedDenom_le_of_discreteAlpha_mul_eq hm hsB1 hB).trans hsBdB⟩

end PureStateSchmidt

/-! ### 3. Extension to Mixed States and Arbitrary Measurable Shared Randomness -/

section MixedAndSharedRandomness

private lemma fixedDim_pure_decomp {dA dB : ℕ}
    {r : BipartiteCorrelation Input4 Input4 Output2 Output2}
    (hr : r ∈ FixedDimQuantumCorrelations Input4 Input4 Output2 Output2 dA dB) :
    1 ≤ dA ∧ 1 ≤ dB ∧
      ∃ (E : Input4 → Output2 → EuclideanSpace ℂ (Fin dA) →L[ℂ] EuclideanSpace ℂ (Fin dA))
        (G : Input4 → Output2 → EuclideanSpace ℂ (Fin dB) →L[ℂ] EuclideanSpace ℂ (Fin dB))
        (ψs : Fin (dA * dB) → EuclideanSpace ℂ (Fin dA × Fin dB))
        (μ : Fin (dA * dB) → ℝ),
        IsFiniteDimPOVM E ∧ IsFiniteDimPOVM G ∧ (∀ k, ‖ψs k‖ = 1) ∧
          (∀ k, 0 ≤ μ k) ∧ (∑ k, μ k = 1) ∧
          (∀ k i j a b, 0 ≤ povmCorrelationTable (pureStateDensity (ψs k)) E G i j a b) ∧
          r = ∑ k : Fin (dA * dB), μ k • povmCorrelationTable (pureStateDensity (ψs k)) E G := by
  rw [mem_fixedDimQuantumCorrelations_iff] at hr
  obtain ⟨hdA, hdB, ρ, E, G, hρ, hE, hG, rfl⟩ := hr
  rw [isDensityOperatorCLM_iff] at hρ
  have hn : Module.finrank ℂ (EuclideanSpace ℂ (Fin dA × Fin dB)) = dA * dB := by
    rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  let b := hρ.1.isSelfAdjoint.isSymmetric.eigenvectorBasis hn
  let μ := hρ.1.isSelfAdjoint.isSymmetric.eigenvalues hn
  have hρ_eig (k : Fin (dA * dB)) : ρ (b k) = (μ k : ℂ) • b k :=
    hρ.1.isSelfAdjoint.isSymmetric.apply_eigenvectorBasis hn k
  have hμ_nn (k : Fin (dA * dB)) : 0 ≤ μ k := by
    have hpos := ContinuousLinearMap.nonneg_iff_isPositive.mp hρ.1
    rw [ContinuousLinearMap.isPositive_iff_complex] at hpos
    have hv := (hpos (b k)).2
    rw [hρ_eig k, inner_smul_left, inner_self_eq_norm_sq_to_K, b.orthonormal.1 k] at hv
    simpa using hv
  have hμ_sum : ∑ k : Fin (dA * dB), μ k = 1 := by
    have htr : finTrace ρ = ∑ k : Fin (dA * dB), (μ k : ℂ) := by
      rw [finTrace_eq_sum_orthonormalBasis b]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [hρ_eig k, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 k]; simp
    simpa [Complex.re_sum] using congrArg Complex.re (htr.symm.trans hρ.2)
  have hpure_nn (k : Fin (dA * dB)) (i j : Input4) (a b_o : Output2) :
      0 ≤ povmCorrelationTable (pureStateDensity (b k)) E G i j a b_o := by
    have hmem : povmCorrelationTable (pureStateDensity (b k)) E G ∈
        CommutingOperatorCorrelations Input4 Input4 Output2 Output2 := by
      apply finiteTensorCorrelations_subset_commutingOperatorCorrelations
      rw [← mixedPOVMCorrelations_binary_eq_finiteTensorCorrelations, mem_mixedPOVMCorrelations_iff]
      exact ⟨dA, dB, mem_fixedDimQuantumCorrelations_iff.mpr
        ⟨hdA, hdB, pureStateDensity (b k), E, G,
          isDensityOperatorCLM_pureStateDensity (b.orthonormal.1 k), hE, hG, rfl⟩⟩
    exact (mem_Icc_of_mem_commutingOperatorCorrelations hmem i j a b_o).1
  have hdecomp : povmCorrelationTable ρ E G =
      ∑ k : Fin (dA * dB), μ k • povmCorrelationTable (pureStateDensity (b k)) E G := by
    ext i j a b_o
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, povmCorrelationTable_apply,
      finTrace_pureStateDensity_mul]
    rw [finTrace_eq_sum_orthonormalBasis b, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hmul :
        (ρ * (tensorLeftCLM (dB := dB) (E i a) * tensorRightCLM (dA := dA) (G j b_o))) (b k) =
        ρ ((tensorLeftCLM (dB := dB) (E i a) * tensorRightCLM (dA := dA) (G j b_o)) (b k)) := rfl
    rw [hmul, ← ContinuousLinearMap.adjoint_inner_left, hρ.1.isSelfAdjoint.adjoint_eq, hρ_eig k,
      inner_smul_left, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  exact ⟨hdA, hdB, E, G, fun k ↦ b k, μ, hE, hG, fun k ↦ b.orthonormal.1 k, hμ_nn, hμ_sum,
    hpure_nn, hdecomp⟩

private lemma fixedDim_component_synchronous {ι : Type*} [Fintype ι]
    {μ : ι → ℝ} {p : ι → BipartiteCorrelation Input4 Input4 Output2 Output2}
    (hμ_nn : ∀ k, 0 ≤ μ k) (hp_nn : ∀ k i j a b, 0 ≤ p k i j a b)
    (hsync : IsSynchronous (∑ k : ι, μ k • p k)) {k : ι} (hk : 0 < μ k) :
    IsSynchronous (p k) := by
  rw [isSynchronous_binary_iff]
  intro i
  have hm := isSynchronous_binary_iff.mp hsync i
  have h10 : μ k * p k i i 1 0 ≤ 0 := by
    calc μ k * p k i i 1 0 ≤ ∑ k', μ k' * p k' i i 1 0 :=
          Finset.single_le_sum (fun k' _ ↦ mul_nonneg (hμ_nn k') (hp_nn k' i i 1 0))
            (Finset.mem_univ k)
      _ = 0 := by simpa [Finset.sum_apply, Pi.smul_apply] using hm.1
  have h01 : μ k * p k i i 0 1 ≤ 0 := by
    calc μ k * p k i i 0 1 ≤ ∑ k', μ k' * p k' i i 0 1 :=
          Finset.single_le_sum (fun k' _ ↦ mul_nonneg (hμ_nn k') (hp_nn k' i i 0 1))
            (Finset.mem_univ k)
      _ = 0 := by simpa [Finset.sum_apply, Pi.smul_apply] using hm.2
  exact ⟨le_antisymm (nonpos_of_mul_nonpos_right h10 hk) (hp_nn k i i 1 0),
    le_antisymm (nonpos_of_mul_nonpos_right h01 hk) (hp_nn k i i 0 1)⟩

/-- Any synchronous fixed-dimension mixed-state POVM correlation satisfies `0 <= witnessF r alpha`
for every `alpha : R` (`L1308--1312`). -/
theorem witnessF_nonneg_of_fixedDim_synchronous {dA dB : ℕ}
    {r : BipartiteCorrelation Input4 Input4 Output2 Output2}
    (hr : r ∈ FixedDimQuantumCorrelations Input4 Input4 Output2 Output2 dA dB)
    (hsync : IsSynchronous r) (α : ℝ) : 0 ≤ witnessF r α := by
  obtain ⟨_, _, E, G, ψs, μ, hE, hG, hψs, hμ_nn, hμ_sum, hp_nn, rfl⟩ := fixedDim_pure_decomp hr
  rw [witnessF_sum_smul Finset.univ μ _ α hμ_sum]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  by_cases hk : 0 < μ k
  · exact mul_nonneg (hμ_nn k) (witnessF_nonneg_of_pureState_synchronous (hψs k) hE hG
      (fixedDim_component_synchronous hμ_nn hp_nn hsync hk) α)
  · simp [le_antisymm (not_lt.mp hk) (hμ_nn k)]

/-- Local dimension lower bounds `reducedDenom m <= dA` and `reducedDenom m <= dB` for any
synchronous mixed-state POVM correlation satisfying `witnessF r (discreteAlpha m) = 0`
(`L1308--1316`). -/
theorem dimension_lower_bound_of_fixedDim_synchronous {m dA dB : ℕ} (hm : 3 ≤ m)
    {r : BipartiteCorrelation Input4 Input4 Output2 Output2}
    (hr : r ∈ FixedDimQuantumCorrelations Input4 Input4 Output2 Output2 dA dB)
    (hsync : IsSynchronous r) (hwit : witnessF r (discreteAlpha m) = 0) :
    reducedDenom m ≤ dA ∧ reducedDenom m ≤ dB := by
  obtain ⟨_, _, E, G, ψs, μ, hE, hG, hψs, hμ_nn, hμ_sum, hp_nn, rfl⟩ := fixedDim_pure_decomp hr
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin (dA * dB), 0 < μ k₀ := by
    by_contra! hall
    have h0 : ∑ k : Fin (dA * dB), μ k = 0 :=
      Finset.sum_eq_zero fun k _ ↦ le_antisymm (hall k) (hμ_nn k)
    linarith
  have hwit_sum :
      ∑ k : Fin (dA * dB),
        μ k * witnessF (povmCorrelationTable (pureStateDensity (ψs k)) E G)
          (discreteAlpha m) = 0 := by
    rwa [witnessF_sum_smul Finset.univ μ _ (discreteAlpha m) hμ_sum] at hwit
  have hterm_nn (k : Fin (dA * dB)) :
      0 ≤ μ k * witnessF (povmCorrelationTable (pureStateDensity (ψs k)) E G)
        (discreteAlpha m) := by
    by_cases hk : 0 < μ k
    · exact mul_nonneg (hμ_nn k) (witnessF_nonneg_of_pureState_synchronous (hψs k) hE hG
        (fixedDim_component_synchronous hμ_nn hp_nn hsync hk) (discreteAlpha m))
    · simp [le_antisymm (not_lt.mp hk) (hμ_nn k)]
  have hprod0 : μ k₀ *
      witnessF (povmCorrelationTable (pureStateDensity (ψs k₀)) E G) (discreteAlpha m) = 0 := by
    have hle := Finset.single_le_sum (fun k _ ↦ hterm_nn k) (Finset.mem_univ k₀)
    have hge := hterm_nn k₀
    linarith
  have hwit0 : witnessF (povmCorrelationTable (pureStateDensity (ψs k₀)) E G)
      (discreteAlpha m) = 0 := (mul_eq_zero.mp hprod0).resolve_left hk₀.ne'
  exact dimension_lower_bound_of_pureState_synchronous hm (hψs k₀) hE hG
    (fixedDim_component_synchronous hμ_nn hp_nn hsync hk₀) hwit0

/-- Extension of the dimension lower bounds `reducedDenom m <= dA, dB` to synchronous behaviors
with `witnessF r (discreteAlpha m) = 0` under arbitrary measurable shared classical randomness
(`L1318--1328`). -/
theorem dimension_lower_bound_of_sharedRandomness_synchronous {m dA dB : ℕ} (hm : 3 ≤ m)
    {r : BipartiteCorrelation Input4 Input4 Output2 Output2}
    (hr : r ∈ SharedRandomnessQuantumCorrelations Input4 Input4 Output2 Output2 dA dB)
    (hsync : IsSynchronous r) (hwit : witnessF r (discreteAlpha m) = 0) :
    reducedDenom m ≤ dA ∧ reducedDenom m ≤ dB := by
  rw [mem_sharedRandomnessQuantumCorrelations_iff] at hr
  obtain ⟨Ω, _, μ, _, rω, hr_int, hr_dim, hr_eq⟩ := hr
  have hr_nn (ω i j a b) : 0 ≤ rω ω i j a b := by
    obtain ⟨dA', dB', _, _, hmem⟩ := hr_dim ω
    have hcqc : rω ω ∈ CommutingOperatorCorrelations Input4 Input4 Output2 Output2 := by
      apply finiteTensorCorrelations_subset_commutingOperatorCorrelations
      rw [← mixedPOVMCorrelations_binary_eq_finiteTensorCorrelations, mem_mixedPOVMCorrelations_iff]
      exact ⟨dA', dB', hmem⟩
    exact (mem_Icc_of_mem_commutingOperatorCorrelations hcqc i j a b).1
  have hsync_i (i : Input4) :
      (∀ᵐ ω ∂μ, rω ω i i 1 0 = 0) ∧ (∀ᵐ ω ∂μ, rω ω i i 0 1 = 0) := by
    have hr_s := isSynchronous_binary_iff.mp hsync i
    exact ⟨(integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun ω ↦ hr_nn ω i i 1 0)
        (hr_int i i 1 0)).mp (by rw [← hr_eq i i 1 0, hr_s.1]),
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun ω ↦ hr_nn ω i i 0 1)
        (hr_int i i 0 1)).mp (by rw [← hr_eq i i 0 1, hr_s.2])⟩
  have hsync_ae : ∀ᵐ ω ∂μ, IsSynchronous (rω ω) := by
    filter_upwards [ae_all_iff.mpr fun i ↦ (hsync_i i).1,
      ae_all_iff.mpr fun i ↦ (hsync_i i).2] with ω h10 h01
    exact isSynchronous_binary_iff.mpr fun i ↦ ⟨h10 i, h01 i⟩
  set α : ℝ := discreteAlpha m
  have hint_S1 : Integrable (fun ω ↦ ∑ i : Input4, ∑ j : Input4, rω ω i j 1 1) μ :=
    integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hr_int i j 1 1
  have hint_S2 : Integrable (fun ω ↦ 2 * α * ∑ i : Input4, rω ω i i 1 1) μ :=
    (integrable_finsetSum _ fun i _ ↦ hr_int i i 1 1).const_mul (2 * α)
  have hsub : Integrable (fun ω ↦
      (∑ i : Input4, ∑ j : Input4, rω ω i j 1 1) - 2 * α * ∑ i : Input4, rω ω i i 1 1) μ :=
    hint_S1.sub hint_S2
  have hint_F : Integrable (fun ω ↦ witnessF (rω ω) α) μ := by
    have heq : (fun ω ↦ witnessF (rω ω) α) = (fun ω ↦
        (∑ i : Input4, ∑ j : Input4, rω ω i j 1 1) - 2 * α * ∑ i : Input4, rω ω i i 1 1) +
        fun _ ↦ α ^ 2 := by ext ω; simp [witnessF_def]
    rw [heq]; exact hsub.add (integrable_const (α ^ 2))
  have hint_eq : (∫ ω, witnessF (rω ω) α ∂μ) = witnessF r α := by
    have h1 : (∫ ω, ∑ i : Input4, ∑ j : Input4, rω ω i j 1 1 ∂μ) =
        ∑ i : Input4, ∑ j : Input4, r i j 1 1 := by
      rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hr_int i j 1 1]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [integral_finsetSum _ fun j _ ↦ hr_int i j 1 1]
        exact Finset.sum_congr rfl fun j _ ↦ (hr_eq i j 1 1).symm
    have h2 : (∫ ω, 2 * α * ∑ i : Input4, rω ω i i 1 1 ∂μ) =
        2 * α * ∑ i : Input4, r i i 1 1 := by
      rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hr_int i i 1 1]
      exact congrArg (2 * α * ·) (Finset.sum_congr rfl fun i _ ↦ (hr_eq i i 1 1).symm)
    simp only [witnessF_def]
    rw [integral_add hsub (integrable_const (α ^ 2)), integral_sub hint_S1 hint_S2, h1, h2]
    simp
  have hwit_nn_ae : 0 ≤ᵐ[μ] fun ω ↦ witnessF (rω ω) α := by
    filter_upwards [hsync_ae] with ω hω
    obtain ⟨_, _, _, _, hmem⟩ := hr_dim ω
    exact witnessF_nonneg_of_fixedDim_synchronous hmem hω α
  have hwit_ae : ∀ᵐ ω ∂μ, witnessF (rω ω) α = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hwit_nn_ae hint_F).mp (hint_eq.trans hwit)
  obtain ⟨ω₀, hsync0, hwit0⟩ := (hsync_ae.and hwit_ae).exists
  obtain ⟨dA', dB', hdA', hdB', hmem0⟩ := hr_dim ω₀
  obtain ⟨hlowA, hlowB⟩ := dimension_lower_bound_of_fixedDim_synchronous hm hmem0 hsync0 hwit0
  exact ⟨hlowA.trans hdA', hlowB.trans hdB'⟩

end MixedAndSharedRandomness

/-! ### 4. Shared-Randomness Realization and Exact Dimension Bounds -/

section ExactDimensionBounds

private lemma finset_sum_dirac_univ {Ω : Type} [MeasurableSpace Ω] (s : Finset Ω) :
    (∑ x ∈ s, Measure.dirac x) Set.univ = s.card := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s has ih =>
      rw [Finset.sum_insert has, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
        Set.indicator_of_mem (Set.mem_univ a), Pi.one_apply, ih,
        Finset.card_insert_of_notMem has, Nat.cast_add, Nat.cast_one, add_comm]

/-- For every `m >= 3`, `curveBehavior (discreteAlpha m)` admits a shared-randomness realization
with local quantum dimensions `(m, m)` (`L1332--1337`). -/
theorem curveBehavior_discreteAlpha_mem_sharedRandomness {m : ℕ} (hm : 3 ≤ m) :
    curveBehavior (discreteAlpha m) ∈
      SharedRandomnessQuantumCorrelations Input4 Input4 Output2 Output2 m m := by
  let _ : MeasurableSpace (Equiv.Perm Input4) := ⊤
  have : MeasurableSingletonClass (Equiv.Perm Input4) := ⟨fun _ ↦ trivial⟩
  let μ : Measure (Equiv.Perm Input4) :=
    (24 : ENNReal)⁻¹ • ∑ π : Equiv.Perm Input4, Measure.dirac π
  have hcard24 : Fintype.card (Equiv.Perm Input4) = 24 := by decide
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, smul_apply, smul_eq_mul, finset_sum_dirac_univ, Finset.card_univ, hcard24,
      Nat.cast_ofNat]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  rw [mem_sharedRandomnessQuantumCorrelations_iff]
  refine ⟨Equiv.Perm Input4, inferInstance, μ, hprob, permPairBehavior m, fun i j a b ↦ ?_,
    fun π ↦ ⟨m, m, le_rfl, le_rfl, permPairBehavior_mem_fixedDimQuantumCorrelations hm π⟩,
    fun i j a b ↦ ?_⟩
  · exact (integrable_finsetSum_measure.mpr
      fun π _ ↦ integrable_dirac eNorm_lt_top).smul_measure (by simp)
  · have havg := congrFun (congrFun (congrFun (congrFun
      (avg_permPairBehavior_eq_curveBehavior hm) i) j) a) b
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul] at havg
    rw [← havg]
    dsimp only [μ]
    rw [integral_smul_measure,
      integral_finsetSum_measure (fun π _ ↦ integrable_dirac eNorm_lt_top)]
    simp [ENNReal.toReal_inv, integral_dirac]

/-- Minimal uniform local quantum dimension `D_m` realizing `curveBehavior (discreteAlpha m)`
without shared randomness (`L1246--1247`). -/
def minQuantumDim (m : ℕ) : ℕ :=
  sInf {D : ℕ | ∃ dA ≤ D, ∃ dB ≤ D,
    curveBehavior (discreteAlpha m) ∈
      FixedDimQuantumCorrelations Input4 Input4 Output2 Output2 dA dB}

/-- Definitional formula for `minQuantumDim`. -/
theorem minQuantumDim_def (m : ℕ) :
    minQuantumDim m =
      sInf {D : ℕ | ∃ dA ≤ D, ∃ dB ≤ D,
        curveBehavior (discreteAlpha m) ∈
          FixedDimQuantumCorrelations Input4 Input4 Output2 Output2 dA dB} := by rfl

/-- Minimal uniform local quantum dimension `D_m^{sr}` realizing `curveBehavior (discreteAlpha m)`
with arbitrary measurable shared classical randomness (`L413--415`, `L1247--1248`). -/
def minSharedRandomnessDim (m : ℕ) : ℕ :=
  sInf {D : ℕ |
    curveBehavior (discreteAlpha m) ∈
      SharedRandomnessQuantumCorrelations Input4 Input4 Output2 Output2 D D}

/-- Definitional formula for `minSharedRandomnessDim`. -/
theorem minSharedRandomnessDim_def (m : ℕ) :
    minSharedRandomnessDim m =
      sInf {D : ℕ |
        curveBehavior (discreteAlpha m) ∈
          SharedRandomnessQuantumCorrelations Input4 Input4 Output2 Output2 D D} := by rfl

/-- Fixed-dimension lower bound: any finite-dimensional realization of
`curveBehavior (discreteAlpha m)` (`m >= 3`) requires `reducedDenom m <= dA, dB`
(`supp:cor:dimension`). -/
theorem dimension_lower_bound_fixedDim {m dA dB : ℕ} (hm : 3 ≤ m)
    (h : curveBehavior (discreteAlpha m) ∈
      FixedDimQuantumCorrelations Input4 Input4 Output2 Output2 dA dB) :
    reducedDenom m ≤ dA ∧ reducedDenom m ≤ dB :=
  dimension_lower_bound_of_fixedDim_synchronous hm h
    (isSynchronous_curveBehavior (discreteAlpha m)) (witnessF_curveBehavior (discreteAlpha m))

/-- Shared-randomness lower bound: any realization of `curveBehavior (discreteAlpha m)` (`m >= 3`)
with arbitrary measurable shared randomness requires `reducedDenom m <= dA, dB`
(`supp:cor:dimension`). -/
theorem dimension_lower_bound_sharedRandomness {m dA dB : ℕ} (hm : 3 ≤ m)
    (h : curveBehavior (discreteAlpha m) ∈
      SharedRandomnessQuantumCorrelations Input4 Input4 Output2 Output2 dA dB) :
    reducedDenom m ≤ dA ∧ reducedDenom m ≤ dB :=
  dimension_lower_bound_of_sharedRandomness_synchronous hm h
    (isSynchronous_curveBehavior (discreteAlpha m)) (witnessF_curveBehavior (discreteAlpha m))

/-- Exact bounds `m / gcd(m, 2) <= D_m^{sr} <= m` for all `m >= 3` (`eq:dimension`,
`supp:eq:dimension-bounds`). -/
theorem minSharedRandomnessDim_bounds {m : ℕ} (hm : 3 ≤ m) :
    reducedDenom m ≤ minSharedRandomnessDim m ∧ minSharedRandomnessDim m ≤ m := by
  have hmem_m : m ∈ {D : ℕ |
      curveBehavior (discreteAlpha m) ∈
        SharedRandomnessQuantumCorrelations Input4 Input4 Output2 Output2 D D} :=
    curveBehavior_discreteAlpha_mem_sharedRandomness hm
  have hmem_min := Nat.sInf_mem ⟨m, hmem_m⟩
  exact ⟨(dimension_lower_bound_sharedRandomness hm hmem_min).1, Nat.sInf_le hmem_m⟩

/-- Exact bounds `m / gcd(m, 2) <= D_m <= 24 * m` for all `m >= 3`
(`supp:eq:dimension-bounds`). -/
theorem minQuantumDim_bounds {m : ℕ} (hm : 3 ≤ m) :
    reducedDenom m ≤ minQuantumDim m ∧ minQuantumDim m ≤ 24 * m := by
  have hmem_24m : 24 * m ∈ {D : ℕ | ∃ dA ≤ D, ∃ dB ≤ D,
      curveBehavior (discreteAlpha m) ∈
        FixedDimQuantumCorrelations Input4 Input4 Output2 Output2 dA dB} :=
    ⟨24 * m, le_rfl, 24 * m, le_rfl, curveBehavior_discreteAlpha_mem_fixedDimQuantumCorrelations hm⟩
  obtain ⟨dA, hdA, _, _, hmem_min⟩ := Nat.sInf_mem ⟨24 * m, hmem_24m⟩
  exact ⟨(dimension_lower_bound_fixedDim hm hmem_min).1.trans hdA, Nat.sInf_le hmem_24m⟩

/-- Exact `Theta((2 - alpha_m)^(-1))` asymptotic scaling for both `D_m^{sr}` and `D_m` (`m >= 3`,
`eq:dimension`, `supp:cor:dimension`). -/
theorem minDim_theta_scaling {m : ℕ} (hm : 3 ≤ m) :
    1 / (2 - discreteAlpha m) ≤ (minSharedRandomnessDim m : ℝ) ∧
      (minSharedRandomnessDim m : ℝ) ≤ 2 / (2 - discreteAlpha m) ∧
      1 / (2 - discreteAlpha m) ≤ (minQuantumDim m : ℝ) ∧
      (minQuantumDim m : ℝ) ≤ 48 / (2 - discreteAlpha m) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hgap : 2 - discreteAlpha m = 2 / (m : ℝ) := by rw [discreteAlpha_def]; ring
  have hinv1 : 1 / (2 - discreteAlpha m) = (m : ℝ) / 2 := by rw [hgap]; field_simp [hm_pos.ne']
  have hinv2 : 2 / (2 - discreteAlpha m) = (m : ℝ) := by rw [hgap]; field_simp [hm_pos.ne']
  have hinv48 : 48 / (2 - discreteAlpha m) = 24 * (m : ℝ) := by
    rw [hgap]; field_simp [hm_pos.ne']; ring
  have hq : (m : ℝ) / 2 ≤ (reducedDenom m : ℝ) := by
    have hbR : (m : ℝ) ≤ 2 * (reducedDenom m : ℝ) := by
      exact_mod_cast (reducedDenom_bounds (by omega)).2.1
    linarith
  obtain ⟨hsr_low, hsr_high⟩ := minSharedRandomnessDim_bounds hm
  obtain ⟨hq_low, hq_high⟩ := minQuantumDim_bounds hm
  rw [hinv1, hinv2, hinv48]
  exact ⟨hq.trans (by exact_mod_cast hsr_low), by exact_mod_cast hsr_high,
    hq.trans (by exact_mod_cast hq_low), by exact_mod_cast hq_high⟩

end ExactDimensionBounds

end Papers.arxiv_2609_18865
