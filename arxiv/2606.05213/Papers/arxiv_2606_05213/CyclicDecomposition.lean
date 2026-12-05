module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Dattoli, Roberto Ricci, Tommaso
   Severati, "Umbral methods, function factorisation and generalisation of the Fourier transform
   method", arXiv:2606.05213 (v1), https://arxiv.org/abs/2606.05213. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_05213.Defs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Cyclic Decomposition and Higher-Order Gaussian Functions (`arXiv:2606.05213v1`)

This module establishes the root-of-unity orthogonality relations, rational partial fraction
decompositions, third-order trigonometric derivative cycle, and general `n`-fold cyclic
decomposition of the Mittag--Leffler exponential `I_n(η) = E_{1/n, 1}(η)` into cyclic components
`I_{n, r}(η) = η^r E_{1, 1 + r/n}(η^n)`.

It specializes the general decomposition to the quadratic, cubic, and quartic super-Gaussian
settings, including counterexamples and sharp repairs for the quartic sign discrepancy in the
four-term partial fraction expansion and super-Gaussian average. All results are proved under
standard Lean axioms.
-/

namespace Papers.arxiv_2606_05213

public section

open Complex Finset
open scoped Real

/-! ### Roots of Unity -/

/-- The primitive `n`-th root of unity satisfies `ω_n^n = 1` for `n ≠ 0`. -/
theorem rootOfUnity_pow_self {n : ℕ} (hn : n ≠ 0) : rootOfUnity n ^ n = 1 := by
  rw [rootOfUnity_def, ← Complex.exp_nat_mul]
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have harg : (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / (n : ℂ)) =
      2 * (Real.pi : ℂ) * Complex.I := by
    field_simp [hnC]
  rw [harg]
  exact Complex.exp_two_pi_mul_I

/-- For `0 < m < n`, the `m`-th power of `ω_n` is not equal to `1`. -/
theorem rootOfUnity_pow_ne_one {n m : ℕ} (hn : n ≠ 0) (hm0 : 0 < m) (hmn : m < n) :
    rootOfUnity n ^ m ≠ 1 := by
  rw [rootOfUnity_def, ← Complex.exp_nat_mul, ne_eq, Complex.exp_eq_one_iff]
  rintro ⟨k, hk⟩
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
    exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hdiv : (m : ℂ) / (n : ℂ) = (k : ℂ) := by
    apply mul_right_cancel₀ h2piI
    calc (m : ℂ) / (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)
        = (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / (n : ℂ)) := by ring
      _ = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hk
  have hmulC : (m : ℂ) = (k : ℂ) * (n : ℂ) := (div_eq_iff hnC).mp hdiv
  have hmulZ : (m : ℤ) = k * (n : ℤ) := by
    exact_mod_cast hmulC
  have hm0Z : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm0
  have hmnZ : (m : ℤ) < (n : ℤ) := by exact_mod_cast hmn
  rcases le_or_gt k 0 with hk0 | hk1
  · have : k * (n : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hk0 (Int.natCast_nonneg n)
    omega
  · have : (n : ℤ) ≤ k * (n : ℤ) := by
      have hk1' : (1 : ℤ) ≤ k := hk1
      calc (n : ℤ) = 1 * (n : ℤ) := (one_mul _).symm
        _ ≤ k * (n : ℤ) := mul_le_mul_of_nonneg_right hk1' (Int.natCast_nonneg n)
    omega

private lemma rootOfUnity_ne_zero (n : ℕ) : rootOfUnity n ≠ 0 := by
  rw [rootOfUnity_def]
  exact Complex.exp_ne_zero _

private lemma rootOfUnity_zpow_mul_self {n : ℕ} (hn : n ≠ 0) (q : ℤ) :
    rootOfUnity n ^ ((n : ℤ) * q) = 1 := by
  rw [zpow_mul, zpow_natCast, rootOfUnity_pow_self hn, one_zpow]

/-- Orthogonality of `n`-th roots of unity: `∑_{k=0}^{n-1} ω_n^{k d}` equals `n` if `n ∣ d`
and `0` otherwise. -/
theorem sum_rootOfUnity_pow {n : ℕ} (hn : 0 < n) (d : ℤ) :
    (∑ k ∈ Finset.range n, rootOfUnity n ^ ((k : ℤ) * d)) =
      if (n : ℤ) ∣ d then (n : ℂ) else 0 := by
  have hterm : ∀ k : ℕ, rootOfUnity n ^ ((k : ℤ) * d) = (rootOfUnity n ^ d) ^ k := by
    intro k
    rw [mul_comm, zpow_mul, zpow_natCast]
  simp_rw [hterm]
  split_ifs with hd
  · rcases hd with ⟨q, rfl⟩
    have h1 : rootOfUnity n ^ ((n : ℤ) * q) = 1 := rootOfUnity_zpow_mul_self hn.ne' q
    simp [h1]
  · have hne1 : rootOfUnity n ^ d ≠ 1 := by
      have hnZ : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
      have hmod_nonneg : 0 ≤ d % (n : ℤ) := Int.emod_nonneg d hnZ.ne'
      have hmod_lt : d % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos d hnZ
      have hmod_ne : d % (n : ℤ) ≠ 0 := fun h0 ↦ hd (Int.dvd_of_emod_eq_zero h0)
      let r : ℕ := (d % (n : ℤ)).toNat
      have hr_cast : (r : ℤ) = d % (n : ℤ) := Int.toNat_of_nonneg hmod_nonneg
      have hr0 : 0 < r := by omega
      have hrn : r < n := by omega
      have hdecomp : d = (n : ℤ) * (d / (n : ℤ)) + (r : ℤ) := by
        rw [hr_cast]
        exact (Int.mul_ediv_add_emod d (n : ℤ)).symm
      rw [hdecomp, zpow_add₀ (rootOfUnity_ne_zero n), rootOfUnity_zpow_mul_self hn.ne', one_mul,
        zpow_natCast]
      exact rootOfUnity_pow_ne_one hn.ne' hr0 hrn
    rw [geom_sum_eq hne1 n]
    have hpow : (rootOfUnity n ^ d) ^ n = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, rootOfUnity_zpow_mul_self hn.ne']
    rw [hpow, sub_self, zero_div]

/-- The primitive cube root of unity satisfies `ω^3 = 1`. -/
theorem cubicRoot_cube : cubicRoot ^ 3 = 1 := by
  have h : cubicRoot = rootOfUnity 3 := by
    rw [cubicRoot_def, rootOfUnity_def]
    norm_num
  rw [h]
  exact rootOfUnity_pow_self (by norm_num)

/-- The primitive cube root of unity satisfies `1 + ω + ω^2 = 0`. -/
theorem one_add_cubicRoot_add_sq : 1 + cubicRoot + cubicRoot ^ 2 = 0 := by
  have h : cubicRoot = rootOfUnity 3 := by
    rw [cubicRoot_def, rootOfUnity_def]
    norm_num
  have hne : cubicRoot ≠ 1 := by
    rw [h]
    simpa using rootOfUnity_pow_ne_one (n := 3) (m := 1) (by norm_num) (by norm_num) (by norm_num)
  have hfac : (cubicRoot - 1) * (1 + cubicRoot + cubicRoot ^ 2) = 0 := by
    calc (cubicRoot - 1) * (1 + cubicRoot + cubicRoot ^ 2)
        = cubicRoot ^ 3 - 1 := by ring
      _ = 0 := by rw [cubicRoot_cube, sub_self]
  exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne)

/-- The primitive fourth root of unity equals the imaginary unit `i`. -/
theorem rootOfUnity_four : rootOfUnity 4 = Complex.I := by
  rw [rootOfUnity_def]
  have harg : 2 * (Real.pi : ℂ) * Complex.I / (4 : ℕ) = (Real.pi : ℂ) / 2 * Complex.I := by
    push_cast
    ring
  rw [harg]
  exact Complex.exp_pi_div_two_mul_I

/-! ### Third-Order Trigonometric Functions -/

private lemma hasDerivAt_thirdOrderTrig_aux (j : Fin 3) (z : ℂ) :
    HasDerivAt (thirdOrderTrig j)
      ((1 / 3 : ℂ) *
        (Complex.exp z +
          cubicRoot ^ ((j : ℕ) + 1) * Complex.exp (cubicRoot * z) +
          cubicRoot ^ (2 * ((j : ℕ) + 1)) * Complex.exp (cubicRoot ^ 2 * z))) z := by
  have hfun : thirdOrderTrig j = fun w : ℂ ↦
      (1 / 3 : ℂ) *
        (Complex.exp w + cubicRoot ^ (j : ℕ) * Complex.exp (cubicRoot * w) +
          cubicRoot ^ (2 * (j : ℕ)) * Complex.exp (cubicRoot ^ 2 * w)) := by
    ext w
    exact thirdOrderTrig_def j w
  rw [hfun]
  have h0 : HasDerivAt Complex.exp (Complex.exp z) z := Complex.hasDerivAt_exp z
  have h1 : HasDerivAt (fun w : ℂ ↦ Complex.exp (cubicRoot * w))
      (Complex.exp (cubicRoot * z) * cubicRoot) z := by
    have hlin : HasDerivAt (fun w : ℂ ↦ cubicRoot * w) cubicRoot z := by
      simpa using (hasDerivAt_id z).const_mul cubicRoot
    exact (Complex.hasDerivAt_exp (cubicRoot * z)).comp z hlin
  have h2 : HasDerivAt (fun w : ℂ ↦ Complex.exp (cubicRoot ^ 2 * w))
      (Complex.exp (cubicRoot ^ 2 * z) * cubicRoot ^ 2) z := by
    have hlin : HasDerivAt (fun w : ℂ ↦ cubicRoot ^ 2 * w) (cubicRoot ^ 2) z := by
      simpa using (hasDerivAt_id z).const_mul (cubicRoot ^ 2)
    exact (Complex.hasDerivAt_exp (cubicRoot ^ 2 * z)).comp z hlin
  have hsum := ((h0.add (h1.const_mul (cubicRoot ^ (j : ℕ)))).add
    (h2.const_mul (cubicRoot ^ (2 * (j : ℕ))))).const_mul (1 / 3 : ℂ)
  convert hsum using 1
  rw [pow_succ, show 2 * ((j : ℕ) + 1) = 2 * (j : ℕ) + 2 by omega, pow_add]
  ring

/-- Derivative of the zeroth third-order trigonometric function `C_0^3`. -/
theorem hasDerivAt_thirdOrderTrig_zero (z : ℂ) :
    HasDerivAt (thirdOrderTrig 0) (thirdOrderTrig 1 z) z := by
  have h := hasDerivAt_thirdOrderTrig_aux 0 z
  convert h using 1
  rw [thirdOrderTrig_def]
  simp

/-- Derivative of the first third-order trigonometric function `C_1^3`. -/
theorem hasDerivAt_thirdOrderTrig_one (z : ℂ) :
    HasDerivAt (thirdOrderTrig 1) (thirdOrderTrig 2 z) z := by
  have h := hasDerivAt_thirdOrderTrig_aux 1 z
  convert h using 1
  rw [thirdOrderTrig_def]
  simp

/-- Derivative of the second third-order trigonometric function `C_2^3`. -/
theorem hasDerivAt_thirdOrderTrig_two (z : ℂ) :
    HasDerivAt (thirdOrderTrig 2) (thirdOrderTrig 0 z) z := by
  have h := hasDerivAt_thirdOrderTrig_aux 2 z
  convert h using 1
  rw [thirdOrderTrig_def]
  have h6 : cubicRoot ^ 6 = 1 := by
    calc cubicRoot ^ 6 = (cubicRoot ^ 3) ^ 2 := by ring
      _ = 1 := by rw [cubicRoot_cube, one_pow]
  simp [cubicRoot_cube, h6]

/-- The three-step derivative cycle of the third-order trigonometric functions. -/
theorem deriv_thirdOrderTrig_cycle (z : ℂ) :
    deriv (thirdOrderTrig 0) z = thirdOrderTrig 1 z ∧
      deriv^[2] (thirdOrderTrig 0) z = thirdOrderTrig 2 z ∧
      deriv^[3] (thirdOrderTrig 0) z = thirdOrderTrig 0 z := by
  have hd0 : deriv (thirdOrderTrig 0) = thirdOrderTrig 1 :=
    funext fun w ↦ (hasDerivAt_thirdOrderTrig_zero w).deriv
  have hd1 : deriv (thirdOrderTrig 1) = thirdOrderTrig 2 :=
    funext fun w ↦ (hasDerivAt_thirdOrderTrig_one w).deriv
  have hd2 : deriv (thirdOrderTrig 2) = thirdOrderTrig 0 :=
    funext fun w ↦ (hasDerivAt_thirdOrderTrig_two w).deriv
  refine ⟨congr_fun hd0 z, ?_, ?_⟩
  · simp [Function.iterate_succ_apply', hd0, hd1]
  · simp [Function.iterate_succ_apply', hd0, hd1, hd2]

/-! ### Rational Factorizations and Partial Fractions -/

/-- Cyclic rational factorization `1 / (1 - y) = ∑_{r=0}^{n-1} y^r / (1 - y^n)`. -/
theorem rational_cyclic_decomp {n : ℕ} (hn : 0 < n) {y : ℂ} (h1 : 1 - y ≠ 0)
    (hn1 : 1 - y ^ n ≠ 0) :
    1 / (1 - y) = ∑ r ∈ Finset.range n, y ^ r / (1 - y ^ n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [← Finset.sum_div]
  have hgeom : (∑ r ∈ Finset.range (m + 1), y ^ r) * (1 - y) = 1 - y ^ (m + 1) := by
    have hmul := geom_sum_mul y (m + 1)
    calc (∑ r ∈ Finset.range (m + 1), y ^ r) * (1 - y)
        = -((∑ r ∈ Finset.range (m + 1), y ^ r) * (y - 1)) := by ring
      _ = -(y ^ (m + 1) - 1) := by rw [hmul]
      _ = 1 - y ^ (m + 1) := by ring
  rw [div_eq_div_iff h1 hn1, one_mul, hgeom]

/-- Root-of-unity partial fraction decomposition
`1 / (1 - y^n) = (1 / n) ∑_{k=0}^{n-1} 1 / (1 - ω_n^k y)`. -/
theorem rootOfUnity_partial_fraction {n : ℕ} (hn : 0 < n) {y : ℂ} (h : 1 - y ^ n ≠ 0) :
    1 / (1 - y ^ n) =
      (1 / (n : ℂ)) * ∑ k ∈ Finset.range n, 1 / (1 - rootOfUnity n ^ k * y) := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hpow : ∀ k : ℕ, (rootOfUnity n ^ k * y) ^ n = y ^ n := by
    intro k
    rw [mul_pow, ← pow_mul, mul_comm k n, pow_mul, rootOfUnity_pow_self hn.ne', one_pow, one_mul]
  have hterm : ∀ k ∈ Finset.range n,
      1 / (1 - rootOfUnity n ^ k * y) =
        ∑ r ∈ Finset.range n, (rootOfUnity n ^ k * y) ^ r / (1 - y ^ n) := by
    intro k _
    have hyn : 1 - (rootOfUnity n ^ k * y) ^ n ≠ 0 := by
      rw [hpow k]
      exact h
    have hy1 : 1 - rootOfUnity n ^ k * y ≠ 0 := by
      intro h0
      have hgeom := geom_sum_mul (rootOfUnity n ^ k * y) n
      have : (rootOfUnity n ^ k * y) ^ n - 1 = 0 := by
        rw [← hgeom, show rootOfUnity n ^ k * y - 1 = -(1 - rootOfUnity n ^ k * y) by ring, h0,
          neg_zero, mul_zero]
      exact hyn (by linear_combination -this)
    rw [rational_cyclic_decomp hn hy1 hyn, hpow k]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  have hinner : ∀ r ∈ Finset.range n,
      (∑ k ∈ Finset.range n, (rootOfUnity n ^ k * y) ^ r / (1 - y ^ n)) =
        (if r = 0 then (n : ℂ) else 0) * (y ^ r / (1 - y ^ n)) := by
    intro r hr
    have hrn : r < n := Finset.mem_range.mp hr
    have hfac : ∀ k ∈ Finset.range n,
        (rootOfUnity n ^ k * y) ^ r / (1 - y ^ n) =
          rootOfUnity n ^ ((k : ℤ) * (r : ℤ)) * (y ^ r / (1 - y ^ n)) := by
      intro k _
      rw [mul_pow, ← pow_mul, ← zpow_natCast, Nat.cast_mul]
      ring
    rw [Finset.sum_congr rfl hfac, ← Finset.sum_mul, sum_rootOfUnity_pow hn (r : ℤ)]
    have hdvd : ((n : ℤ) ∣ (r : ℤ)) ↔ r = 0 := by
      constructor
      · intro hd
        have hnat : n ∣ r := Int.natCast_dvd_natCast.mp hd
        rcases eq_or_ne r 0 with rfl | hr0
        · rfl
        · exfalso
          exact Nat.not_lt.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero hr0) hnat) hrn
      · rintro rfl
        exact dvd_zero _
    simp [hdvd]
  rw [Finset.sum_congr rfl hinner, Finset.sum_eq_single 0]
  · simp [hnC]
  · intro b _ hb
    simp [hb]
  · intro h0
    exact absurd (Finset.mem_range.mpr hn) h0

/-- Cubic partial fraction expansion `1 / (1 + u^3) = (1 / 3) ∑_{r=0}^2 1 / (1 + ω^r u)`. -/
theorem cubic_partial_fraction {u : ℂ} (h : 1 + u ^ 3 ≠ 0) :
    1 / (1 + u ^ 3) = (1 / 3 : ℂ) * ∑ r ∈ Finset.range 3, 1 / (1 + cubicRoot ^ r * u) := by
  have h1 : 1 - (-u) ^ 3 ≠ 0 := by
    convert h using 1
    ring
  have hpf := rootOfUnity_partial_fraction (n := 3) (by norm_num) h1
  have hcub : rootOfUnity 3 = cubicRoot := by
    rw [cubicRoot_def, rootOfUnity_def]
    norm_num
  have hLHS : 1 - (-u) ^ 3 = 1 + u ^ 3 := by ring
  rw [hLHS, hcub] at hpf
  convert hpf using 2
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  ring

/-- Quartic quadratic-factor partial fraction identity
`1 / (1 + u^4) = (1 / 2) * (1 / (1 - i u^2) + 1 / (1 + i u^2))`. -/
theorem quartic_partial_fraction_quad {u : ℂ} (h : 1 + u ^ 4 ≠ 0) :
    1 / (1 + u ^ 4) =
      (1 / 2 : ℂ) * (1 / (1 - Complex.I * u ^ 2) + 1 / (1 + Complex.I * u ^ 2)) := by
  have hprod : (1 - Complex.I * u ^ 2) * (1 + Complex.I * u ^ 2) = 1 + u ^ 4 := by
    ring_nf
    rw [Complex.I_sq]
    ring
  have hne1 : 1 - Complex.I * u ^ 2 ≠ 0 := fun h0 ↦ h (by rw [← hprod, h0, zero_mul])
  have hne2 : 1 + Complex.I * u ^ 2 ≠ 0 := fun h0 ↦ h (by rw [← hprod, h0, mul_zero])
  rw [div_add_div _ _ hne1 hne2]
  have hnum : (1 : ℂ) * (1 + Complex.I * u ^ 2) + (1 - Complex.I * u ^ 2) * 1 = 2 := by ring
  rw [hnum, hprod]
  ring

/-! ### General `n`-Fold Cyclic Decomposition of `I_n(η) = E_{1/n, 1}(η)` -/

private lemma inv_nat_re_pos {n : ℕ} (hn : 0 < n) : (0 : ℝ) < (1 / (n : ℂ)).re := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hcast : (1 / (n : ℂ)) = (((1 / (n : ℝ) : ℝ) : ℂ)) := by push_cast; rfl
  rw [hcast, Complex.ofReal_re]
  exact one_div_pos.mpr hnR

/-- Series representation of the `(n, r)` cyclic component `I_{n, r}(η)`. -/
theorem cyclicComp_eq_tsum {n : ℕ} (hn : 0 < n) (r : ℕ) (η : ℂ) :
    cyclicComp n r η =
      η ^ r * ∑' q : ℕ, η ^ (n * q) / Complex.Gamma (1 + (q : ℂ) + (r : ℂ) / (n : ℂ)) := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [cyclicComp_def, Complex.mittagLeffler_def]
  congr 1
  refine tsum_congr fun q ↦ ?_
  rw [pow_mul]
  congr 2
  field_simp [hnC]
  ring

private lemma hasSum_cyclicComp_subseq {n : ℕ} (hn : 0 < n) (r : ℕ) (η : ℂ) :
    HasSum
      (fun q : ℕ ↦ η ^ (n * q + r) / Complex.Gamma ((1 / (n : ℂ)) * (n * q + r : ℕ) + 1))
      (cyclicComp n r η) := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hML : HasSum
      (fun q : ℕ ↦ (η ^ n) ^ q / Complex.Gamma ((1 : ℂ) * (q : ℂ) + (1 + (r : ℂ) / (n : ℂ))))
      (Complex.mittagLeffler 1 (1 + (r : ℂ) / (n : ℂ)) (η ^ n)) :=
    Complex.hasSum_mittagLeffler (by norm_num) (1 + (r : ℂ) / (n : ℂ)) (η ^ n)
  have hmul := hML.mul_left (η ^ r)
  rw [← cyclicComp_def] at hmul
  convert hmul using 1
  ext q
  have harg : (1 / (n : ℂ)) * ((n * q + r : ℕ) : ℂ) + 1 =
      (1 : ℂ) * (q : ℂ) + (1 + (r : ℂ) / (n : ℂ)) := by
    push_cast
    field_simp [hnC]
    ring
  rw [harg, pow_add, pow_mul]
  ring

/-- General `n`-fold cyclic decomposition `I_n(η) = ∑_{r=0}^{n-1} I_{n, r}(η)`. -/
theorem cyclicExp_eq_sum_cyclicComp {n : ℕ} (hn : 0 < n) (η : ℂ) :
    cyclicExp n η = ∑ r ∈ Finset.range n, cyclicComp n r η := by
  let f : ℕ → ℂ := fun m ↦ η ^ m / Complex.Gamma ((1 / (n : ℂ)) * (m : ℂ) + 1)
  have hfull : HasSum f (cyclicExp n η) := by
    rw [cyclicExp_def]
    exact Complex.hasSum_mittagLeffler (inv_nat_re_pos hn) 1 η
  let e : Fin n × ℕ ≃ ℕ :=
    { toFun := fun p ↦ n * p.2 + p.1.1
      invFun := fun m ↦ (⟨m % n, Nat.mod_lt m hn⟩, m / n)
      left_inv := fun ⟨⟨r, hr⟩, q⟩ ↦ by
        ext
        · dsimp
          rw [mul_comm, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]
        · dsimp
          rw [Nat.mul_add_div hn, Nat.div_eq_of_lt hr, add_zero]
      right_inv := fun m ↦ Nat.div_add_mod m n }
  have hfe : Summable (fun p : Fin n × ℕ ↦ f (e p)) := e.summable_iff.mpr hfull.summable
  have htsum_eq : cyclicExp n η = ∑' p : Fin n × ℕ, f (e p) := by
    rw [← hfull.tsum_eq, ← e.tsum_eq f]
  have he : ∀ b : Fin n, ∀ c : ℕ, e (b, c) = n * c + (b : ℕ) := fun _ _ ↦ rfl
  rw [htsum_eq, hfe.tsum_prod, tsum_fintype]
  simp_rw [he]
  rw [Fin.sum_univ_eq_sum_range (fun r : ℕ ↦ ∑' q : ℕ, f (n * q + r))]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  exact (hasSum_cyclicComp_subseq hn r η).tsum_eq

private lemma cyclicComp_rootOfUnity_mul {n : ℕ} (hn : 0 < n) (j k : ℕ) (η : ℂ) :
    cyclicComp n j (rootOfUnity n ^ k * η) = rootOfUnity n ^ (j * k) * cyclicComp n j η := by
  rw [cyclicComp_def, cyclicComp_def]
  have hpow : (rootOfUnity n ^ k * η) ^ n = η ^ n := by
    rw [mul_pow, ← pow_mul, mul_comm k n, pow_mul, rootOfUnity_pow_self hn.ne', one_pow, one_mul]
  rw [hpow, mul_pow, ← pow_mul, mul_comm k j]
  ring

/-- Discrete Fourier inversion for the cyclic components `I_{n, r}(η)` via `n`-th roots of
unity. -/
theorem cyclicComp_eq_rootOfUnity_avg {n r : ℕ} (hn : 0 < n) (hr : r < n) (η : ℂ) :
    cyclicComp n r η =
      (1 / (n : ℂ)) *
        ∑ k ∈ Finset.range n,
          (rootOfUnity n ^ (r * k))⁻¹ * cyclicExp n (rootOfUnity n ^ k * η) := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hstep : ∀ k ∈ Finset.range n,
      (rootOfUnity n ^ (r * k))⁻¹ * cyclicExp n (rootOfUnity n ^ k * η) =
        ∑ j ∈ Finset.range n,
          rootOfUnity n ^ ((k : ℤ) * ((j : ℤ) - (r : ℤ))) * cyclicComp n j η := by
    intro k _
    rw [cyclicExp_eq_sum_cyclicComp hn, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [cyclicComp_rootOfUnity_mul hn j k η, ← mul_assoc]
    congr 1
    have hmul : (rootOfUnity n ^ (r * k))⁻¹ * rootOfUnity n ^ (j * k) =
        rootOfUnity n ^ ((k : ℤ) * ((j : ℤ) - (r : ℤ))) := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg,
        ← zpow_add₀ (rootOfUnity_ne_zero n)]
      congr 1
      push_cast
      ring
    exact hmul
  rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
  have hinner : ∀ j ∈ Finset.range n,
      (∑ k ∈ Finset.range n,
        rootOfUnity n ^ ((k : ℤ) * ((j : ℤ) - (r : ℤ))) * cyclicComp n j η) =
      (if j = r then (n : ℂ) else 0) * cyclicComp n j η := by
    intro j hj
    have hjn : j < n := Finset.mem_range.mp hj
    rw [← Finset.sum_mul, sum_rootOfUnity_pow hn ((j : ℤ) - (r : ℤ))]
    have hdvd : ((n : ℤ) ∣ (j : ℤ) - (r : ℤ)) ↔ j = r := by
      constructor
      · intro hd
        rcases hd with ⟨q, hq⟩
        have hlt1 : -(n : ℤ) < (j : ℤ) - (r : ℤ) := by omega
        have hlt2 : (j : ℤ) - (r : ℤ) < (n : ℤ) := by omega
        have hq0 : q = 0 := by
          rcases lt_trichotomy q 0 with hneg | rfl | hpos
          · have : (n : ℤ) * q ≤ -(n : ℤ) := by nlinarith
            omega
          · rfl
          · have : (n : ℤ) ≤ (n : ℤ) * q := by nlinarith
            omega
        rw [hq0, mul_zero] at hq
        omega
      · rintro rfl
        simp
    simp [hdvd]
  rw [Finset.sum_congr rfl hinner, Finset.sum_eq_single r]
  · simp [hnC]
  · intro b _ hbr
    simp [hbr]
  · intro hr'
    exact absurd (Finset.mem_range.mpr hr) hr'

/-! ### Quadratic and Cubic Specializations -/

/-- Two-fold cyclic splitting of `I_2(η) = E_{1/2, 1}(η)`. -/
theorem cyclicExp_two_eq_add (η : ℂ) :
    cyclicExp 2 η = cyclicComp 2 0 η + cyclicComp 2 1 η := by
  rw [cyclicExp_eq_sum_cyclicComp (n := 2) (by norm_num) η]
  simp [Finset.sum_range_succ]

/-- The even quadratic cyclic component equals `exp(η^2)`. -/
theorem cyclicComp_two_zero (η : ℂ) : cyclicComp 2 0 η = Complex.exp (η ^ 2) := by
  rw [cyclicComp_def]
  simp [Complex.mittagLeffler_one_one]

/-- Evaluation of `I_{2, 0}(i z)` yields the Gaussian cosine `C_g(z)`. -/
theorem cyclicComp_two_zero_I_mul (z : ℂ) :
    cyclicComp 2 0 (Complex.I * z) = gaussianCos z := by
  rw [cyclicComp_two_zero, gaussianCos_def, mul_pow, Complex.I_sq]
  ring_nf

/-- Evaluation of `(1 / i) I_{2, 1}(i z)` yields the Gaussian sine `S_g(z)`. -/
theorem cyclicComp_two_one_I_mul (z : ℂ) :
    (1 / Complex.I) * cyclicComp 2 1 (Complex.I * z) = gaussianSin z := by
  have hexp : cyclicExp 2 (Complex.I * z) = gaussianExp z := by
    rw [cyclicExp_def, gaussianExp_def]
    norm_num
  have h1 := cyclicExp_two_eq_add (Complex.I * z)
  rw [hexp, gaussianExp_eq_cos_add_I_sin, cyclicComp_two_zero_I_mul] at h1
  have hcomp : cyclicComp 2 1 (Complex.I * z) = Complex.I * gaussianSin z :=
    (add_left_cancel h1).symm
  rw [hcomp]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp [hI]

/-- Three-fold cyclic splitting of `I_3(η) = E_{1/3, 1}(η)`. -/
theorem cyclicExp_three_eq_sum (η : ℂ) :
    cyclicExp 3 η = cyclicComp 3 0 η + cyclicComp 3 1 η + cyclicComp 3 2 η := by
  rw [cyclicExp_eq_sum_cyclicComp (n := 3) (by norm_num) η]
  simp [Finset.sum_range_succ]

/-- The zeroth cubic cyclic component equals `exp(η^3)`. -/
theorem cyclicComp_three_zero (η : ℂ) : cyclicComp 3 0 η = Complex.exp (η ^ 3) := by
  rw [cyclicComp_def]
  simp [Complex.mittagLeffler_one_one]

/-- Identification of the cubic Gaussian components `C_j^{g_3}(z)` with `I_{3, j}(-z)`. -/
theorem cubicGaussianComp_eq_cyclicComp (j : Fin 3) (z : ℂ) :
    cubicGaussianComp j z = cyclicComp 3 (j : ℕ) (-z) := by
  rw [cubicGaussianComp_def, cyclicComp_eq_rootOfUnity_avg (n := 3) (by norm_num) j.isLt (-z)]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
    cubicRoot ^ (3 - (j : ℕ) * k % 3) *
      Complex.mittagLeffler (1 / 3) 1 (-(cubicRoot ^ k * z)))]
  have hcub : rootOfUnity 3 = cubicRoot := by
    rw [cubicRoot_def, rootOfUnity_def]
    norm_num
  have h3 : (1 / (3 : ℕ) : ℂ) = (1 / 3 : ℂ) := by norm_num
  rw [h3]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hinv : cubicRoot ^ (3 - ((j : ℕ) * k) % 3) = (cubicRoot ^ ((j : ℕ) * k))⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_add]
    have hmod : ((j : ℕ) * k) % 3 < 3 := Nat.mod_lt _ (by norm_num)
    have hsum : 3 - ((j : ℕ) * k) % 3 + (j : ℕ) * k = 3 * (((j : ℕ) * k) / 3 + 1) := by
      omega
    rw [hsum, pow_mul, cubicRoot_cube, one_pow]
  rw [hcub, cyclicExp_def, hinv, show (1 / (3 : ℕ) : ℂ) = 1 / 3 by norm_num, mul_neg]

/-- Closed form `C_0^{g_3}(z) = exp(-z^3)`. -/
theorem cubicGaussianComp_zero (z : ℂ) :
    cubicGaussianComp 0 z = Complex.exp (-z ^ 3) := by
  rw [cubicGaussianComp_eq_cyclicComp 0 z, Fin.val_zero, cyclicComp_three_zero]
  congr 1
  ring

/-- Closed form `C_1^{g_3}(z) = -z E_{1, 4/3}(-z^3)`. -/
theorem cubicGaussianComp_one (z : ℂ) :
    cubicGaussianComp 1 z = -z * Complex.mittagLeffler 1 (4 / 3) (-z ^ 3) := by
  rw [cubicGaussianComp_eq_cyclicComp 1 z, cyclicComp_def]
  have h2 : (-z) ^ (1 : ℕ) = -z := by ring
  have h3 : (-z) ^ (3 : ℕ) = -z ^ 3 := by ring
  simp only [Fin.val_one, h2, h3]
  congr 1
  norm_num

/-- Closed form `C_2^{g_3}(z) = z^2 E_{1, 5/3}(-z^3)`. -/
theorem cubicGaussianComp_two (z : ℂ) :
    cubicGaussianComp 2 z = z ^ 2 * Complex.mittagLeffler 1 (5 / 3) (-z ^ 3) := by
  rw [cubicGaussianComp_eq_cyclicComp 2 z, cyclicComp_def]
  have h2 : (-z) ^ (2 : ℕ) = z ^ 2 := by ring
  have h3 : (-z) ^ (3 : ℕ) = -z ^ 3 := by ring
  simp only [Fin.val_two, h2, h3]
  congr 1
  norm_num

/-! ### Quartic Super-Gaussian and Sign-Discrepancy Repairs -/

/-- Substitution `z ↦ z^2` in the Gaussian cosine yields the quartic super-Gaussian
`exp(-z^4)`. -/
theorem gaussianCos_sq (z : ℂ) : gaussianCos (z ^ 2) = Complex.exp (-z ^ 4) := by
  rw [gaussianCos_def]
  congr 1
  ring

/-- Substitution `z ↦ z^2` in the Gaussian sine yields `exp(-z^4) * erfi(z^2)`. -/
theorem gaussianSin_sq (z : ℂ) :
    gaussianSin (z ^ 2) = Complex.exp (-z ^ 4) * Complex.erfi (z ^ 2) := by
  rw [gaussianSin_def]
  congr 2
  ring

/-- Four-term partial fraction expansion for `1 / (1 - u^4)` using the fourth roots of unity. -/
theorem quartic_partial_fraction_neg {u : ℂ} (h : 1 - u ^ 4 ≠ 0) :
    1 / (1 - u ^ 4) =
      (1 / 4 : ℂ) *
        (1 / (1 - Complex.I * u) + 1 / (1 + Complex.I * u) +
          1 / (1 - u) + 1 / (1 + u)) := by
  have hpf := rootOfUnity_partial_fraction (n := 4) (by norm_num) h
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    at hpf
  simp only [pow_zero, pow_one, one_mul, rootOfUnity_four] at hpf
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
      _ = -Complex.I := by rw [Complex.I_sq]; ring
  rw [hI2, hI3] at hpf
  convert hpf using 1
  norm_num
  ring

/-- The average of `c^{g_4}(z)` and `ch^{g_4}(z)` equals `exp(z^4)` (not `exp(-z^4)`). -/
theorem quartic_exp_pos_eq_avg (z : ℂ) :
    Complex.exp (z ^ 4) =
      (1 / 2 : ℂ) * (quarticGaussianCos z + quarticGaussianCosh z) := by
  have h0 : cyclicComp 4 0 z = Complex.exp (z ^ 4) := by
    rw [cyclicComp_def]
    simp [Complex.mittagLeffler_one_one]
  rw [← h0, cyclicComp_eq_rootOfUnity_avg (n := 4) (r := 0) (by norm_num) (by norm_num) z]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [zero_mul, pow_zero, inv_one, one_mul, pow_one, rootOfUnity_four, cyclicExp_def]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
      _ = -Complex.I := by rw [Complex.I_sq]; ring
  rw [hI2, hI3, quarticGaussianCos_def, quarticGaussianCosh_def]
  have h4 : (1 / (4 : ℕ) : ℂ) = (1 / 4 : ℂ) := by norm_num
  rw [h4]
  ring_nf

/-- Counterexample showing the four-term partial fraction expansion with fourth roots of unity
does not equal `1 / (1 + u^4)` (witness `u = 2`, giving `1 / 17 ≠ -1 / 15`). -/
theorem erratum_quartic_partial_fraction_false :
    ∃ u : ℂ, 1 + u ^ 4 ≠ 0 ∧ 1 - u ^ 4 ≠ 0 ∧
      1 / (1 + u ^ 4) ≠
        (1 / 4 : ℂ) *
          (1 / (1 - Complex.I * u) + 1 / (1 + Complex.I * u) +
            1 / (1 - u) + 1 / (1 + u)) := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  rw [← quartic_partial_fraction_neg (u := 2) (by norm_num)]
  norm_num

/-- Counterexample showing `exp(-x^4)` does not equal `(1 / 2) * (c^{g_4}(x) + ch^{g_4}(x))`
(witness `x = 1`, giving `exp(-1) ≠ exp(1)`). -/
theorem erratum_quartic_superGaussian_false :
    ∃ x : ℝ,
      Complex.exp (-(x : ℂ) ^ 4) ≠
        (1 / 2 : ℂ) * (quarticGaussianCos (x : ℂ) + quarticGaussianCosh (x : ℂ)) := by
  refine ⟨1, ?_⟩
  simp only [Complex.ofReal_one]
  rw [← quartic_exp_pos_eq_avg (1 : ℂ)]
  intro heq
  have hre : (Real.exp (-1) : ℂ) = (Real.exp 1 : ℂ) := by
    simpa [Complex.ofReal_exp] using heq
  have hreal : Real.exp (-1) = Real.exp 1 := Complex.ofReal_injective hre
  have hneg : (-1 : ℝ) = 1 := Real.exp_injective hreal
  norm_num at hneg

private lemma exp_pi_I_div_four_pow_four :
    Complex.exp ((Real.pi : ℂ) * Complex.I / 4) ^ 4 = -1 := by
  rw [← Complex.exp_nat_mul]
  have harg : (4 : ℕ) * ((Real.pi : ℂ) * Complex.I / 4) = (Real.pi : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg]
  exact Complex.exp_pi_mul_I

/-- Sharp repair of the four-term partial fraction expansion for `1 / (1 + u^4)` using the
primitive eighth root of unity `ζ = exp(i π / 4)` satisfying `ζ^4 = -1`. -/
theorem quartic_partial_fraction_pos_repaired {u : ℂ} (h : 1 + u ^ 4 ≠ 0) :
    1 / (1 + u ^ 4) =
      (1 / 4 : ℂ) *
        ∑ k ∈ Finset.range 4,
          1 / (1 - Complex.exp ((Real.pi : ℂ) * Complex.I / 4) * rootOfUnity 4 ^ k * u) := by
  let ζ : ℂ := Complex.exp ((Real.pi : ℂ) * Complex.I / 4)
  have hζ4 : ζ ^ 4 = -1 := exp_pi_I_div_four_pow_four
  have h1 : 1 - (ζ * u) ^ 4 = 1 + u ^ 4 := by
    rw [mul_pow, hζ4]
    ring
  have hne : 1 - (ζ * u) ^ 4 ≠ 0 := by rw [h1]; exact h
  have hpf := rootOfUnity_partial_fraction (n := 4) (by norm_num) hne
  rw [h1] at hpf
  convert hpf using 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only [ζ]
  ring

/-- Sharp repair of the quartic super-Gaussian average: rotating the argument by
`ζ = exp(i π / 4)` gives `exp(-z^4) = (1 / 2) * (c^{g_4}(ζ z) + ch^{g_4}(ζ z))`. -/
theorem quartic_superGaussian_repaired (z : ℂ) :
    Complex.exp (-z ^ 4) =
      (1 / 2 : ℂ) *
        (quarticGaussianCos (Complex.exp ((Real.pi : ℂ) * Complex.I / 4) * z) +
          quarticGaussianCosh (Complex.exp ((Real.pi : ℂ) * Complex.I / 4) * z)) := by
  have h := quartic_exp_pos_eq_avg (Complex.exp ((Real.pi : ℂ) * Complex.I / 4) * z)
  rw [mul_pow, exp_pi_I_div_four_pow_four] at h
  simpa using h

end

end Papers.arxiv_2606_05213
