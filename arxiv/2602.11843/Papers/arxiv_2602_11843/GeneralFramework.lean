module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piyush Sao, "Fast Evaluation of Truncated
   Neumann Series by Low-Product Radix Kernels", arXiv:2602.11843v1,
   https://arxiv.org/abs/2602.11843v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2602_11843.Defs

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# General Radix-Kernel Framework

Formalization of the general radix-kernel framework from Piyush Sao's paper
*Fast Evaluation of Truncated Neumann Series by Low-Product Radix Kernels*
(`arXiv:2602.11843v1`, Section 5 / `src/generalradix.tex`), under standard Lean axioms.

## Main results

- `errorMap_coeff_eq`, `errorMap_order`, `errorMap_of_isExactRadixKernel`:
  error order and exact-kernel identity (`lem:errororder`).
- `errorMap_comp_errorMap`, `errorMap_radixSumLift`:
  composition identity (`lem:composition`, `eq:composition`).
- `X_pow_mul_dvd_comp`, `radixSumLift_isApproxRadixKernel`, `radixSumLift_coeff_eq_one`:
  prefix growth under one radix-kernel lift (`lem:prefixgrowth`).
- `sub_one_dvd_pow_sub_one`, `geom_sum_eq_div`, `polyIterComp_order`,
  `polyIterComp_order_div`, `iterErrorMap_order`:
  error propagation under iterated composition (`lem:errorprop`).
- `leading_coeff_antitone`, `leading_coeff_tendsto_zero`:
  analytic stability of the leading error coefficient (`rem:stability`).
- `errorMap_iterPoly`, `iterPoly_isApproxRadixKernel`, `iterPoly_sub_neumannSeries_dvd`,
  `iterResidual_eq_aeval`, `iterApproxInv_eq_aeval`, `generalRadixIter_spec`,
  `generalRadixIter_matrix_spec`:
  general radix-kernel iteration in an $R$-algebra and on real matrices (`lem:generaliter`).
-/

public section

namespace Papers.arxiv_2602_11843

open scoped Polynomial
open Polynomial Finset

/-! ### Error Order -/

/-- The degree-$m$ coefficient of the error map $E(z) = 1 - (1 - z) f(z)$ of an approximate
radix-$m$ kernel $f$ (with $m \ge 1$) equals $1 - [f]_m$. -/
theorem errorMap_coeff_eq {R : Type*} [CommRing R] {m : ℕ} (hm : 1 ≤ m) {f : R[X]}
    (hf : IsApproxRadixKernel m f) :
    (errorMap f).coeff m = 1 - f.coeff m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hk : f.coeff k = 1 :=
    (isApproxRadixKernel_iff_coeff (k + 1) f).mp hf k (Nat.lt_succ_self k)
  rw [errorMap_def, sub_mul, one_mul, coeff_sub, coeff_one]
  simp only [Nat.succ_ne_zero, ↓reduceIte, zero_sub, coeff_sub, coeff_X_mul, hk, neg_sub]

/-- Error order for an approximate radix-$m$ kernel $f$ (with $m \ge 1$):
$E(z) = (1 - [f]_m) z^m + O(z^{m+1})$, stated via polynomial divisibility by $X^m$ and
$X^{m+1}$. -/
theorem errorMap_order {R : Type*} [CommRing R] {m : ℕ} (hm : 1 ≤ m) {f : R[X]}
    (hf : IsApproxRadixKernel m f) :
    X ^ m ∣ errorMap f ∧ X ^ (m + 1) ∣ errorMap f - C (1 - f.coeff m) * X ^ m := by
  have hdvd : X ^ m ∣ errorMap f := (isApproxRadixKernel_iff_dvd_errorMap m f).mp hf
  refine ⟨hdvd, ?_⟩
  rw [Polynomial.X_pow_dvd_iff]
  intro j hj
  rw [coeff_sub, coeff_C_mul_X_pow]
  by_cases hjm : j = m
  · subst hjm
    simp [errorMap_coeff_eq hm hf]
  · have hjlt : j < m := by omega
    have hcoeff0 : (errorMap f).coeff j = 0 :=
      (Polynomial.X_pow_dvd_iff.mp hdvd) j hjlt
    simp [hjm, hcoeff0]

private theorem errorMap_neumannSeries {R : Type*} [CommRing R] (m : ℕ) :
    errorMap (neumannSeries m (X : R[X])) = X ^ m := by
  induction m with
  | zero =>
    rw [errorMap_def, neumannSeries_zero]
    simp
  | succ m ih =>
    rw [errorMap_def, neumannSeries_succ, mul_add, ← sub_sub, ← errorMap_def, ih]
    ring

/-- For an exact radix-$m$ kernel $f$, the degree-$m$ coefficient vanishes, $1 - [f]_m = 1$,
and the error map simplifies to $E(z) = z^m$. -/
theorem errorMap_of_isExactRadixKernel {R : Type*} [CommRing R] {m : ℕ} {f : R[X]}
    (hf : IsExactRadixKernel m f) :
    f.coeff m = 0 ∧ 1 - f.coeff m = 1 ∧ errorMap f = X ^ m := by
  have hfm : f.coeff m = 0 := ((isExactRadixKernel_iff m f).mp hf).2 m le_rfl
  have hfeq : f = neumannSeries m (X : R[X]) :=
    (isExactRadixKernel_iff_eq_neumannSeries m f).mp hf
  refine ⟨hfm, by simp [hfm], ?_⟩
  rw [hfeq, errorMap_neumannSeries]

/-! ### Composition Identity and Prefix Growth -/

/-- Composition identity for the error map:
$E(E(z)) = 1 - (1 - z) f(z) f(E(z)) = 1 - (1 - z) \cdot \mathrm{radixSumLift}(f)(z)$. -/
theorem errorMap_comp_errorMap {R : Type*} [CommRing R] (f : R[X]) :
    (errorMap f).comp (errorMap f) = 1 - (1 - X) * radixSumLift f := by
  conv_lhs => arg 1; rw [errorMap_def]
  simp only [sub_comp, one_comp, mul_comp, X_comp]
  rw [one_sub_errorMap, radixSumLift_def, mul_assoc]

/-- The error map of one radix-kernel summation lift equals the self-composition $E \circ E$. -/
theorem errorMap_radixSumLift {R : Type*} [CommRing R] (f : R[X]) :
    errorMap (radixSumLift f) = (errorMap f).comp (errorMap f) := by
  rw [errorMap_def, errorMap_comp_errorMap]

/-- Multiplicativity of vanishing order at $0$ under polynomial composition:
if $X^a \mid p$ and $X^b \mid q$, then $X^{ab} \mid p \circ q$. -/
theorem X_pow_mul_dvd_comp {R : Type*} [CommRing R] {p q : R[X]} {a b : ℕ}
    (hp : X ^ a ∣ p) (hq : X ^ b ∣ q) :
    X ^ (a * b) ∣ p.comp q := by
  obtain ⟨p', rfl⟩ := hp
  obtain ⟨q', rfl⟩ := hq
  rw [mul_comp, pow_comp, X_comp, mul_pow, ← pow_mul, mul_comm b a, mul_assoc]
  exact dvd_mul_right _ _

/-- Prefix growth: if $f$ is an approximate radix-$m$ kernel, then one lift
$f(z) f(E(z))$ is an approximate radix-$m^2$ kernel. -/
theorem radixSumLift_isApproxRadixKernel {R : Type*} [CommRing R] {m : ℕ} {f : R[X]}
    (hf : IsApproxRadixKernel m f) :
    IsApproxRadixKernel (m ^ 2) (radixSumLift f) := by
  rw [isApproxRadixKernel_iff_dvd_errorMap, errorMap_radixSumLift, sq]
  have hdvd : X ^ m ∣ errorMap f := (isApproxRadixKernel_iff_dvd_errorMap m f).mp hf
  exact X_pow_mul_dvd_comp hdvd hdvd

/-- Corollary of prefix growth: the first $m^2$ coefficients of $f(z) f(E(z))$ all equal $1$. -/
theorem radixSumLift_coeff_eq_one {R : Type*} [CommRing R] {m : ℕ} {f : R[X]}
    (hf : IsApproxRadixKernel m f) {j : ℕ} (hj : j < m ^ 2) :
    (radixSumLift f).coeff j = 1 :=
  (isApproxRadixKernel_iff_coeff (m ^ 2) (radixSumLift f)).mp
    (radixSumLift_isApproxRadixKernel hf) j hj

/-! ### Error Propagation -/

private theorem sub_one_mul_geom_sum {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    (m - 1) * (∑ i ∈ Finset.range n, m ^ i) = m ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hpow : 1 ≤ m ^ n := Nat.one_le_pow n m (by omega)
    have hpow' : 1 ≤ m ^ (n + 1) := Nat.one_le_pow (n + 1) m (by omega)
    have hmul : m ^ n + (m - 1) * m ^ n = m ^ (n + 1) := by
      have h1 : 1 + (m - 1) = m := by omega
      calc m ^ n + (m - 1) * m ^ n
          = (1 + (m - 1)) * m ^ n := by ring
        _ = m * m ^ n := by rw [h1]
        _ = m ^ (n + 1) := (pow_succ' m n).symm
    omega

/-- Divisibility identity $(m - 1) \mid (m^n - 1)$ for all natural numbers $m, n$. -/
theorem sub_one_dvd_pow_sub_one (m n : ℕ) : (m - 1) ∣ (m ^ n - 1) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · cases n <;> simp
  · exact ⟨∑ i ∈ Finset.range n, m ^ i, (sub_one_mul_geom_sum (Nat.pos_of_ne_zero hm0) n).symm⟩

/-- Closed form for the geometric exponent $\sum_{i=0}^{n-1} m^i = (m^n - 1) / (m - 1)$
when $m \ge 2$. -/
theorem geom_sum_eq_div {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    (∑ i ∈ Finset.range n, m ^ i) = (m ^ n - 1) / (m - 1) := by
  have hmul := sub_one_mul_geom_sum (by omega : 1 ≤ m) n
  rw [← hmul, Nat.mul_div_cancel_left _ (by omega)]

private theorem polyIterComp_dvd {R : Type*} [CommRing R] {E : R[X]} {m : ℕ}
    (hE : X ^ m ∣ E) (n : ℕ) :
    X ^ (m ^ n) ∣ polyIterComp E n := by
  induction n with
  | zero =>
    simp [polyIterComp_zero]
  | succ n ih =>
    rw [polyIterComp_succ, pow_succ']
    exact X_pow_mul_dvd_comp hE ih

private theorem polyIterComp_sub_lead_dvd {R : Type*} [CommRing R] {E : R[X]} {c : R} {m : ℕ}
    (hm : 1 ≤ m) (hE : X ^ m ∣ E) (hlead : X ^ (m + 1) ∣ E - C c * X ^ m) (n : ℕ) :
    X ^ (m ^ n + 1) ∣
      polyIterComp E n - C (c ^ (∑ i ∈ Finset.range n, m ^ i)) * X ^ (m ^ n) := by
  induction n with
  | zero =>
    simp [polyIterComp_zero]
  | succ n ih =>
    set P : R[X] := polyIterComp E n
    set k : ℕ := m ^ n
    set s : ℕ := ∑ i ∈ Finset.range n, m ^ i
    set a : R := c ^ s
    have hP_dvd : X ^ k ∣ P := polyIterComp_dvd hE n
    obtain ⟨R₁, hR₁⟩ := ih
    obtain ⟨R₂, hR₂⟩ := hlead
    have hP_eq : P = X ^ k * (C a + X * R₁) := by
      have h1 : P = C a * X ^ k + X ^ (k + 1) * R₁ := eq_add_of_sub_eq' hR₁
      rw [h1, pow_succ]
      ring
    have hE_eq : E = C c * X ^ m + X ^ (m + 1) * R₂ := eq_add_of_sub_eq' hR₂
    have hcomp : polyIterComp E (n + 1) = C c * P ^ m + P ^ (m + 1) * R₂.comp P := by
      rw [polyIterComp_succ]
      conv_lhs => arg 1; rw [hE_eq]
      simp only [add_comp, mul_comp, C_comp, pow_comp, X_comp]
      rfl
    have hkm : k * m = m ^ (n + 1) := (pow_succ m n).symm
    have hpow_exp : c * a ^ m = c ^ (∑ i ∈ Finset.range (n + 1), m ^ i) := by
      have hsum : ∑ i ∈ Finset.range (n + 1), m ^ i = 1 + s * m := by
        rw [Finset.sum_range_succ', pow_zero, add_comm]
        congr 1
        simp only [s, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        exact (pow_succ m i).symm
      rw [hsum, pow_add, pow_one, pow_mul]
    have hterm1 : X ^ (m ^ (n + 1) + 1) ∣ C c * P ^ m - C (c * a ^ m) * X ^ (m ^ (n + 1)) := by
      have hX : X ∣ (C a + X * R₁) ^ m - C (a ^ m) := by
        rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
        simp
      obtain ⟨Q₁, hQ₁⟩ := hX
      refine ⟨C c * Q₁, ?_⟩
      have hPm : P ^ m = X ^ (m ^ (n + 1)) * (C a + X * R₁) ^ m := by
        rw [hP_eq, mul_pow, ← pow_mul, hkm]
      calc C c * P ^ m - C (c * a ^ m) * X ^ (m ^ (n + 1))
          = C c * X ^ (m ^ (n + 1)) * ((C a + X * R₁) ^ m - C (a ^ m)) := by
            rw [hPm, map_mul]
            ring
        _ = C c * X ^ (m ^ (n + 1)) * (X * Q₁) := by rw [hQ₁]
        _ = X ^ (m ^ (n + 1) + 1) * (C c * Q₁) := by
            rw [pow_succ]
            ring
    have hterm2 : X ^ (m ^ (n + 1) + 1) ∣ P ^ (m + 1) * R₂.comp P := by
      obtain ⟨Q₂, hQ₂⟩ := hP_dvd
      have hk1 : 1 ≤ k := Nat.one_le_pow n m (by omega)
      have hle : m ^ (n + 1) + 1 ≤ k * (m + 1) := by
        rw [mul_add, mul_one, hkm]
        omega
      have hdvd_pow : (X : R[X]) ^ (m ^ (n + 1) + 1) ∣ (X : R[X]) ^ (k * (m + 1)) :=
        pow_dvd_pow (X : R[X]) hle
      have hPpow : X ^ (k * (m + 1)) ∣ P ^ (m + 1) := by
        rw [hQ₂, mul_pow, ← pow_mul]
        exact dvd_mul_right _ _
      exact dvd_mul_of_dvd_left (dvd_trans hdvd_pow hPpow) _
    rw [hcomp, ← hpow_exp]
    have hsplit :
        C c * P ^ m + P ^ (m + 1) * R₂.comp P - C (c * a ^ m) * X ^ (m ^ (n + 1)) =
          (C c * P ^ m - C (c * a ^ m) * X ^ (m ^ (n + 1))) + P ^ (m + 1) * R₂.comp P := by
      ring
    rw [hsplit]
    exact dvd_add hterm1 hterm2

/-- Error propagation under $n$-fold self-composition for any $m \ge 1$:
if $E(z) = c z^m + O(z^{m+1})$, then
$E^{[n]}(z) = c^{\sum_{i=0}^{n-1} m^i} z^{m^n} + O(z^{m^n+1})$. -/
theorem polyIterComp_order {R : Type*} [CommRing R] {E : R[X]} {c : R} {m : ℕ}
    (hm : 1 ≤ m) (hE : X ^ m ∣ E) (hlead : X ^ (m + 1) ∣ E - C c * X ^ m) (n : ℕ) :
    X ^ (m ^ n) ∣ polyIterComp E n ∧
      (polyIterComp E n).coeff (m ^ n) = c ^ (∑ i ∈ Finset.range n, m ^ i) ∧
      X ^ (m ^ n + 1) ∣
        polyIterComp E n - C (c ^ (∑ i ∈ Finset.range n, m ^ i)) * X ^ (m ^ n) := by
  have hdvd1 : X ^ (m ^ n) ∣ polyIterComp E n := polyIterComp_dvd hE n
  have hdvd2 := polyIterComp_sub_lead_dvd hm hE hlead n
  have hcoeff :
      (polyIterComp E n).coeff (m ^ n) = c ^ (∑ i ∈ Finset.range n, m ^ i) := by
    have h0 := (Polynomial.X_pow_dvd_iff.mp hdvd2) (m ^ n) (Nat.lt_succ_self (m ^ n))
    rw [coeff_sub, coeff_C_mul_X_pow] at h0
    simp only [↓reduceIte, sub_eq_zero] at h0
    exact h0
  exact ⟨hdvd1, hcoeff, hdvd2⟩

/-- Error propagation in closed exponent form for $m \ge 2$:
$E^{[n]}(z) = c^{(m^n - 1)/(m - 1)} z^{m^n} + O(z^{m^n + 1})$. -/
theorem polyIterComp_order_div {R : Type*} [CommRing R] {E : R[X]} {c : R} {m : ℕ}
    (hm : 2 ≤ m) (hE : X ^ m ∣ E) (hlead : X ^ (m + 1) ∣ E - C c * X ^ m) (n : ℕ) :
    X ^ (m ^ n) ∣ polyIterComp E n ∧
      (polyIterComp E n).coeff (m ^ n) = c ^ ((m ^ n - 1) / (m - 1)) ∧
      X ^ (m ^ n + 1) ∣
        polyIterComp E n - C (c ^ ((m ^ n - 1) / (m - 1))) * X ^ (m ^ n) := by
  rw [← geom_sum_eq_div hm n]
  exact polyIterComp_order (by omega) hE hlead n

/-- Iterated error map order for an approximate radix-$m$ kernel $f$ with $m \ge 2$:
$E^{[n]}(z) = (1 - [f]_m)^{(m^n - 1)/(m - 1)} z^{m^n} + O(z^{m^n + 1})$. -/
theorem iterErrorMap_order {R : Type*} [CommRing R] {m : ℕ} (hm : 2 ≤ m) {f : R[X]}
    (hf : IsApproxRadixKernel m f) (n : ℕ) :
    X ^ (m ^ n) ∣ iterErrorMap f n ∧
      (iterErrorMap f n).coeff (m ^ n) = (1 - f.coeff m) ^ ((m ^ n - 1) / (m - 1)) ∧
      X ^ (m ^ n + 1) ∣
        iterErrorMap f n - C ((1 - f.coeff m) ^ ((m ^ n - 1) / (m - 1))) * X ^ (m ^ n) := by
  obtain ⟨hE, hlead⟩ := errorMap_order (by omega : 1 ≤ m) hf
  rw [iterErrorMap_def]
  exact polyIterComp_order_div hm hE hlead n

/-! ### Analytic Stability -/

/-- When $|c| < 1$ and $m \ge 2$, the leading coefficient magnitude
$|c|^{(m^n - 1)/(m - 1)}$ is monotonically non-increasing in $n$. -/
theorem leading_coeff_antitone {m : ℕ} (hm : 2 ≤ m) {c : ℝ} (hc : |c| < 1) :
    Antitone (fun n : ℕ => |c| ^ ((m ^ n - 1) / (m - 1))) := by
  intro a b hab
  dsimp only
  rw [← geom_sum_eq_div hm a, ← geom_sum_eq_div hm b]
  have hle : (∑ i ∈ Finset.range a, m ^ i) ≤ ∑ i ∈ Finset.range b, m ^ i :=
    Finset.sum_le_sum_of_subset (Finset.range_mono hab)
  exact pow_le_pow_of_le_one (abs_nonneg c) hc.le hle

/-- When $|c| < 1$ and $m \ge 2$, the leading coefficient magnitude
$|c|^{(m^n - 1)/(m - 1)}$ converges to $0$ as $n \to \infty$. -/
theorem leading_coeff_tendsto_zero {m : ℕ} (hm : 2 ≤ m) {c : ℝ} (hc : |c| < 1) :
    Filter.Tendsto (fun n : ℕ => |c| ^ ((m ^ n - 1) / (m - 1))) Filter.atTop (nhds 0) := by
  have hexp : Filter.Tendsto (fun n : ℕ => (m ^ n - 1) / (m - 1)) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono (fun n => ?_) Filter.tendsto_id
    rw [← geom_sum_eq_div hm n]
    calc n = ∑ _i ∈ Finset.range n, (1 : ℕ) := by simp
      _ ≤ ∑ i ∈ Finset.range n, m ^ i :=
        Finset.sum_le_sum fun i _ => Nat.one_le_pow i m (by omega)
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg c) hc).comp hexp

/-! ### General Radix-Kernel Iteration -/

/-- The error map of the $n$-th accumulated polynomial $P_n$ equals the $n$-fold iterated
error map $E^{[n]}$. -/
theorem errorMap_iterPoly {R : Type*} [CommRing R] (f : R[X]) (n : ℕ) :
    errorMap (iterPoly f n) = iterErrorMap f n := by
  induction n with
  | zero =>
    rw [iterPoly_zero, iterErrorMap_zero, errorMap_def]
    ring
  | succ n ih =>
    rw [iterPoly_succ, iterErrorMap_succ, errorMap_def, ← mul_assoc, ← one_sub_errorMap, ih]
    conv_rhs => rw [errorMap_def]
    simp only [sub_comp, one_comp, mul_comp, X_comp]

/-- The $n$-th accumulated polynomial $P_n$ of an approximate radix-$m$ kernel $f$ is an
approximate radix-$m^n$ kernel. -/
theorem iterPoly_isApproxRadixKernel {R : Type*} [CommRing R] {m : ℕ} {f : R[X]}
    (hf : IsApproxRadixKernel m f) (n : ℕ) :
    IsApproxRadixKernel (m ^ n) (iterPoly f n) := by
  rw [isApproxRadixKernel_iff_dvd_errorMap, errorMap_iterPoly, iterErrorMap_def]
  exact polyIterComp_dvd ((isApproxRadixKernel_iff_dvd_errorMap m f).mp hf) n

/-- The $n$-th accumulated polynomial $P_n$ agrees with the truncated Neumann series
$\sum_{j=0}^{m^n - 1} X^j$ modulo $X^{m^n}$. -/
theorem iterPoly_sub_neumannSeries_dvd {R : Type*} [CommRing R] {m : ℕ} {f : R[X]}
    (hf : IsApproxRadixKernel m f) (n : ℕ) :
    X ^ (m ^ n) ∣ iterPoly f n - neumannSeries (m ^ n) (X : R[X]) := by
  rw [Polynomial.X_pow_dvd_iff]
  intro j hj
  have h1 : (iterPoly f n).coeff j = 1 :=
    (isApproxRadixKernel_iff_coeff (m ^ n) (iterPoly f n)).mp
      (iterPoly_isApproxRadixKernel hf n) j hj
  rw [coeff_sub, h1, neumannSeries_X_coeff]
  simp [hj]

private theorem iterApproxInv_and_iterResidual_eq_aeval
    {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (f : R[X]) (a : A) (n : ℕ) :
    iterApproxInv f a n = Polynomial.aeval a (iterPoly f n) ∧
      iterResidual f a n = Polynomial.aeval a (iterErrorMap f n) := by
  induction n with
  | zero =>
    simp [iterApproxInv_zero, iterResidual_zero, iterPoly_zero, iterErrorMap_zero]
  | succ n ih =>
    obtain ⟨ihY, ihR⟩ := ih
    have hY : iterApproxInv f a (n + 1) = Polynomial.aeval a (iterPoly f (n + 1)) := by
      rw [iterApproxInv_succ, iterPoly_succ, ihY, ihR, map_mul, Polynomial.aeval_comp]
    have hR : iterResidual f a (n + 1) = Polynomial.aeval a (iterErrorMap f (n + 1)) := by
      rw [iterResidual_succ, hY, ← errorMap_iterPoly f (n + 1), errorMap_def]
      simp [map_sub, map_mul]
    exact ⟨hY, hR⟩

/-- The $n$-th residual $R_n$ of the general radix-kernel iteration equals $E^{[n]}(a)$. -/
theorem iterResidual_eq_aeval {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (f : R[X]) (a : A) (n : ℕ) :
    iterResidual f a n = Polynomial.aeval a (iterErrorMap f n) :=
  (iterApproxInv_and_iterResidual_eq_aeval f a n).2

/-- The $n$-th approximate inverse $Y_n$ of the general radix-kernel iteration equals $P_n(a)$. -/
theorem iterApproxInv_eq_aeval {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (f : R[X]) (a : A) (n : ℕ) :
    iterApproxInv f a n = Polynomial.aeval a (iterPoly f n) :=
  (iterApproxInv_and_iterResidual_eq_aeval f a n).1

/-- General radix-kernel iteration in any $R$-algebra $A$:
after $n$ steps starting from $(Y_0, R_0) = (1, a)$,
1. $R_n = E^{[n]}(a)$;
2. $R_n = a^{m^n} Q(a)$ for a polynomial $Q \in R[X]$ with $E^{[n]}(X) = X^{m^n} Q(X)$;
3. $Y_n = \sum_{j=0}^{m^n - 1} a^j + a^{m^n} H(a)$ for a polynomial $H \in R[X]$ with
   $P_n(X) = \sum_{j=0}^{m^n - 1} X^j + X^{m^n} H(X)$. -/
theorem generalRadixIter_spec {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {m : ℕ} {f : R[X]} (hf : IsApproxRadixKernel m f) (a : A) (n : ℕ) :
    iterResidual f a n = Polynomial.aeval a (iterErrorMap f n) ∧
      (∃ Q : R[X], iterErrorMap f n = X ^ (m ^ n) * Q ∧
        iterResidual f a n = a ^ (m ^ n) * Polynomial.aeval a Q) ∧
      (∃ H : R[X], iterPoly f n = neumannSeries (m ^ n) X + X ^ (m ^ n) * H ∧
        iterApproxInv f a n = neumannSeries (m ^ n) a + a ^ (m ^ n) * Polynomial.aeval a H) := by
  have hR := iterResidual_eq_aeval f a n
  have hY := iterApproxInv_eq_aeval f a n
  have hEdvd : X ^ (m ^ n) ∣ iterErrorMap f n := by
    rw [← errorMap_iterPoly f n]
    exact (isApproxRadixKernel_iff_dvd_errorMap (m ^ n) (iterPoly f n)).mp
      (iterPoly_isApproxRadixKernel hf n)
  obtain ⟨Q, hQ⟩ := hEdvd
  obtain ⟨H, hH⟩ := iterPoly_sub_neumannSeries_dvd hf n
  have hP : iterPoly f n = neumannSeries (m ^ n) (X : R[X]) + X ^ (m ^ n) * H :=
    eq_add_of_sub_eq' hH
  refine ⟨hR, ⟨Q, hQ, ?_⟩, ⟨H, hP, ?_⟩⟩
  · rw [hR, hQ, map_mul, map_pow, Polynomial.aeval_X]
  · rw [hY, hP, map_add, aeval_neumannSeries_X, map_mul, map_pow, Polynomial.aeval_X]

/-- Matrix specialization of the general radix-kernel iteration for real matrices
$A \in \mathrm{Matrix}\,\iota\,\iota\,\mathbb{R}$. -/
theorem generalRadixIter_matrix_spec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} {f : ℝ[X]} (hf : IsApproxRadixKernel m f) (A : Matrix ι ι ℝ) (n : ℕ) :
    iterResidual f A n = Polynomial.aeval A (iterErrorMap f n) ∧
      (∃ Q : ℝ[X], iterErrorMap f n = X ^ (m ^ n) * Q ∧
        iterResidual f A n = A ^ (m ^ n) * Polynomial.aeval A Q) ∧
      (∃ H : ℝ[X], iterPoly f n = neumannSeries (m ^ n) X + X ^ (m ^ n) * H ∧
        iterApproxInv f A n = neumannSeries (m ^ n) A + A ^ (m ^ n) * Polynomial.aeval A H) :=
  generalRadixIter_spec hf A n

end Papers.arxiv_2602_11843

end
