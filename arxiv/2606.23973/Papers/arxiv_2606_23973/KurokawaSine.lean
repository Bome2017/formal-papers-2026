module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. R. Holcombe, "A Regularised Wallis
   Hierarchy", arXiv:2606.23973, https://arxiv.org/abs/2606.23973. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.NumberTheory.Harmonic.Defs
public import Papers.arxiv_2606_23973.EvenBranch
public import Papers.arxiv_2606_23973.HyperbolicCompanion
public import Papers.arxiv_2606_23973.OneSidedFactors

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Group

/-!
# Hyperbolic Companion at $z = i$ and Kurokawa Multiple Sine Functions

This module formalizes the second half of Section 5 of S. R. Holcombe, *A Regularised Wallis
Hierarchy* (`arXiv:2606.23973`), in Lean with standard Lean axioms.

Evaluating the tail parameterized Wallis product $G_m(z)$ at the imaginary unit $z = i$ recovers
the hyperbolic companion $P_m^+ = F_m(i) / (2 e^{E_m})$. Introducing Kurokawa's canonical factors
$\mathcal{P}_r(u) = (1 - u)\exp(\sum_{j=1}^r u^j / j)$ and multiple sine functions $S_r(z)$
expresses $S_{m+1}(z) = e^{z^m / m} \Phi_m(-z) \Phi_m(z)^{(-1)^m}$ in terms of the one-sided
canonical product $\Phi_m$. On the even branch $m = 2a$ ($a \ge 1$), this yields
$F_{2a}(z) = e^{-z^{2a}/(2a)} S_{2a+1}(z)$, linking $S_{2a+1}'(1)$ to $P_{2a}$ (in particular
$S_3'(1) = -2\pi$ and $P_2 = \pi / e^{3/2}$) and $S_{2a+1}(i)$ to $P_{2a}^+$. On the odd branch
$m = 2a + 1$, $S_{2a+2}(z)$ becomes a quotient of $\Phi_{2a+1}(-z)$ by $\Phi_{2a+1}(z)$ away from
the negative integer poles, whereas $F_{2a+1}(1)$ and $F_{2a+1}(i)$ remain symmetric products.

## Main declarations

* `Papers.arxiv_2606_23973.wallisParamTailProd_I_eq_wallisHypProd`,
  `Papers.arxiv_2606_23973.wallisParamProd_I_eq_two_mul_exp_mul_hyp`,
  `Papers.arxiv_2606_23973.wallisHypProd_eq_wallisParamProd_I_div`: recovery of the hyperbolic
  companion $P_m^+$ from $G_m(i)$ and $F_m(i)$.
* `Papers.arxiv_2606_23973.kurokawaCanonicalFactor`,
  `Papers.arxiv_2606_23973.kurokawaCanonicalFactor_neg_div_pow_eq`,
  `Papers.arxiv_2606_23973.oneSidedWallisProd_eq_tprod_kurokawaCanonicalFactor`,
  `Papers.arxiv_2606_23973.kurokawaMultipleSine`,
  `Papers.arxiv_2606_23973.kurokawaMultipleSine_succ`: Kurokawa canonical factors
  $\mathcal{P}_r(u)$, multiple sine functions $S_r(z)$, and factorization via $\Phi_m$.
* `Papers.arxiv_2606_23973.kurokawaMultipleSine_two_mul_add_one`,
  `Papers.arxiv_2606_23973.wallisParamProd_two_mul_eq_kurokawaMultipleSine`,
  `Papers.arxiv_2606_23973.kurokawaMultipleSine_two_mul_add_one_eq_exp_mul_wallisParamProd`,
  `Papers.arxiv_2606_23973.differentiable_kurokawaMultipleSine_two_mul_add_one`:
  relation between $F_{2a}$ and $S_{2a+1}$ and entireness of $S_{2a+1}$ ($a \ge 1$).
* `Papers.arxiv_2606_23973.deriv_kurokawaMultipleSine_two_mul_add_one_one`,
  `Papers.arxiv_2606_23973.deriv_kurokawaMultipleSine_three_one`,
  `Papers.arxiv_2606_23973.wallisProd_two_eq_pi_div_exp_three_halves`,
  `Papers.arxiv_2606_23973.kurokawaMultipleSine_two_mul_add_one_I`: closed-form values of
  $S_{2a+1}'(1)$, Allouche's evaluation $P_2 = \pi / e^{3/2}$, and $S_{2a+1}(i)$.
* `Papers.arxiv_2606_23973.kurokawaMultipleSine_two_mul_add_two`,
  `Papers.arxiv_2606_23973.wallisParamProd_two_mul_add_one_one`,
  `Papers.arxiv_2606_23973.wallisParamProd_two_mul_add_one_I`: odd-branch quotient formula for
  $S_{2a+2}$ and symmetric companions $F_{2a+1}(1)$ and $F_{2a+1}(i)$.

## Source correspondence

* Section 5 (*One-sided factors and Kurokawa multiple sine functions*, lines 742–752 of
  `regularised_wallis_hierarchy.tex`): `wallisParamTailProd_I_eq_wallisHypProd`,
  `wallisParamProd_I_eq_two_mul_exp_mul_hyp`, `wallisHypProd_eq_wallisParamProd_I_div`.
* Section 5 (lines 798–831 of `regularised_wallis_hierarchy.tex`): `kurokawaCanonicalFactor`,
  `kurokawaCanonicalFactor_def`, `kurokawaCanonicalFactor_zero_right`,
  `kurokawaCanonicalFactor_neg_div_pow_eq`, `oneSidedWallisProd_eq_tprod_kurokawaCanonicalFactor`,
  `kurokawaMultipleSine`, `kurokawaMultipleSine_def`, `kurokawaMultipleSine_succ`.
* Section 5 (lines 833–912 of `regularised_wallis_hierarchy.tex`):
  `kurokawaMultipleSine_two_mul_add_one`, `wallisParamProd_two_mul_eq_kurokawaMultipleSine`,
  `kurokawaMultipleSine_two_mul_add_one_eq_exp_mul_wallisParamProd`,
  `differentiable_kurokawaMultipleSine_two_mul_add_one`,
  `kurokawaMultipleSine_two_mul_add_one_one`, `deriv_wallisParamProd_two_mul_one`,
  `deriv_kurokawaMultipleSine_two_mul_add_one_one_eq_wallisProd`, `riemannZeta_nat_ofReal_re`,
  `deriv_kurokawaMultipleSine_two_mul_add_one_one`, `deriv_kurokawaMultipleSine_three_one`,
  `wallisProd_two_eq_neg_deriv_kurokawaMultipleSine_three_one`,
  `wallisProd_two_eq_pi_div_exp_three_halves`, `wallisParamProd_two_mul_I`,
  `kurokawaMultipleSine_two_mul_add_one_I`.
* Section 5 (lines 914–929 of `regularised_wallis_hierarchy.tex`):
  `kurokawaMultipleSine_two_mul_add_two`, `wallisParamProd_two_mul_add_one_one`,
  `wallisParamProd_two_mul_add_one_I`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_23973

/-! ### Hyperbolic companion via $F_m(i)$ -/

private lemma wallisParamFactor_I_eq_wallisHypFactor (m n : ℕ) :
    wallisParamFactor m n Complex.I = (wallisHypFactor m n : ℂ) := by
  rw [wallisParamFactor_def, wallisHypFactor_def]
  push_cast
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_mul, Complex.I_sq]
    ring
  · congr 1
    rw [Complex.I_sq, neg_div, sub_neg_eq_add]

/-- Evaluating the tail parameterized Wallis product at $z = i$ recovers the hyperbolic companion:
$G_m(i) = P_m^+$. -/
theorem wallisParamTailProd_I_eq_wallisHypProd (m : ℕ) :
    wallisParamTailProd m Complex.I = (wallisHypProd m : ℂ) := by
  have hreal : HasProd (fun k : ℕ ↦ (wallisHypFactor m (k + 2) : ℂ)) (wallisHypProd m : ℂ) :=
    (hasProd_wallisHypFactor m).map Complex.ofRealHom Complex.continuous_ofReal
  have hparam := hasProd_wallisParamTailFactor m Complex.I
  simp only [wallisParamFactor_I_eq_wallisHypFactor] at hparam
  exact hparam.unique hreal

/-- Evaluation of $F_m(i)$ in terms of the alternating harmonic cutoff $E_m$ and $P_m^+$:
$F_m(i) = 2 e^{E_m} P_m^+$. -/
theorem wallisParamProd_I_eq_two_mul_exp_mul_hyp (m : ℕ) :
    wallisParamProd m Complex.I =
      2 * Complex.exp (altHarmonicCutoff m : ℂ) * (wallisHypProd m : ℂ) := by
  rw [wallisParamProd_I_eq_two_mul_exp_mul_tail, wallisParamTailProd_I_eq_wallisHypProd]

/-- Recovery of the hyperbolic companion from $F_m(i)$:
$P_m^+ = F_m(i) / (2 e^{E_m})$. -/
theorem wallisHypProd_eq_wallisParamProd_I_div (m : ℕ) :
    (wallisHypProd m : ℂ) =
      wallisParamProd m Complex.I / (2 * Complex.exp (altHarmonicCutoff m : ℂ)) := by
  have hne : (2 : ℂ) * Complex.exp (altHarmonicCutoff m : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.exp_ne_zero _)
  rw [wallisParamProd_I_eq_two_mul_exp_mul_hyp]
  exact (mul_div_cancel_left₀ (wallisHypProd m : ℂ) hne).symm

/-! ### Kurokawa canonical factors and multiple sine functions -/

/-- Kurokawa canonical Weierstrass factor
$\mathcal{P}_r(u) = (1 - u)\exp\!\left(\sum_{j=1}^r \frac{u^j}{j}\right)$. -/
noncomputable def kurokawaCanonicalFactor (r : ℕ) (u : ℂ) : ℂ :=
  (1 - u) * Complex.exp (∑ j ∈ Finset.Icc 1 r, u ^ j / (j : ℂ))

/-- Definitional unfolding of `kurokawaCanonicalFactor`. -/
lemma kurokawaCanonicalFactor_def (r : ℕ) (u : ℂ) :
    kurokawaCanonicalFactor r u =
      (1 - u) * Complex.exp (∑ j ∈ Finset.Icc 1 r, u ^ j / (j : ℂ)) := by
  rfl

/-- At $u = 0$, every Kurokawa canonical factor evaluates to $\mathcal{P}_r(0) = 1$. -/
@[simp, grind =]
lemma kurokawaCanonicalFactor_zero_right (r : ℕ) :
    kurokawaCanonicalFactor r 0 = 1 := by
  rw [kurokawaCanonicalFactor_def]
  have hsum : ∑ j ∈ Finset.Icc 1 r, (0 : ℂ) ^ j / (j : ℂ) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj0 : j ≠ 0 := by
      have := (Finset.mem_Icc.mp hj).1
      omega
    simp [zero_pow hj0]
  rw [hsum, Complex.exp_zero, sub_zero, mul_one]

/-- Comparison between Kurokawa's canonical factor and the one-sided regularised Wallis factor:
$\mathcal{P}_{m+1}(-z / n)^{n^m} = \mathrm{oneSidedWallisFactor}(m, n, z)$ for $n \ge 1$. -/
theorem kurokawaCanonicalFactor_neg_div_pow_eq (m : ℕ) {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    kurokawaCanonicalFactor (m + 1) (-z / (n : ℂ)) ^ (n ^ m) = oneSidedWallisFactor m n z := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [kurokawaCanonicalFactor_def, oneSidedWallisFactor_def, mul_pow, mul_comm]
  congr 1
  · rw [← Complex.exp_nat_mul, Nat.cast_pow, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hzpow : (n : ℂ) ^ ((m : ℤ) - (j : ℤ)) = (n : ℂ) ^ m / (n : ℂ) ^ j := by
      rw [zpow_sub₀ hn0, zpow_natCast, zpow_natCast]
    rw [neg_div, neg_eq_neg_one_mul, mul_pow, div_pow, hzpow]
    field
  · congr 1
    rw [neg_div, sub_neg_eq_add]

/-- Representation of the one-sided canonical product $\Phi_m(z)$ via Kurokawa canonical factors:
$\Phi_m(z) = \prod_{k=0}^{\infty} \mathcal{P}_{m+1}(-z / (k + 1))^{(k + 1)^m}$. -/
theorem oneSidedWallisProd_eq_tprod_kurokawaCanonicalFactor (m : ℕ) (z : ℂ) :
    oneSidedWallisProd m z =
      ∏' k : ℕ, kurokawaCanonicalFactor (m + 1) (-z / ((k + 1 : ℕ) : ℂ)) ^ ((k + 1) ^ m) := by
  rw [oneSidedWallisProd_def]
  refine tprod_congr fun k ↦ ?_
  exact (kurokawaCanonicalFactor_neg_div_pow_eq m (Nat.le_add_left 1 k) z).symm

/-- Kurokawa multiple sine function of order $r$:
$S_r(z) = \exp\!\left(\frac{z^{r-1}}{r-1}\right) \prod_{k=0}^{\infty}
  \left(\mathcal{P}_r\!\left(\frac{z}{k+1}\right)
    \mathcal{P}_r\!\left(-\frac{z}{k+1}\right)^{(-1)^{r-1}}\right)^{(k+1)^{r-1}}$. -/
noncomputable def kurokawaMultipleSine (r : ℕ) (z : ℂ) : ℂ :=
  Complex.exp (z ^ (r - 1) / ((r - 1 : ℕ) : ℂ)) *
    ∏' k : ℕ,
      (kurokawaCanonicalFactor r (z / ((k + 1 : ℕ) : ℂ)) *
        kurokawaCanonicalFactor r (-z / ((k + 1 : ℕ) : ℂ)) ^ ((-1 : ℤ) ^ (r - 1))) ^
        ((k + 1) ^ (r - 1))

/-- Definitional unfolding of `kurokawaMultipleSine`. -/
lemma kurokawaMultipleSine_def (r : ℕ) (z : ℂ) :
    kurokawaMultipleSine r z =
      Complex.exp (z ^ (r - 1) / ((r - 1 : ℕ) : ℂ)) *
        ∏' k : ℕ,
          (kurokawaCanonicalFactor r (z / ((k + 1 : ℕ) : ℂ)) *
            kurokawaCanonicalFactor r (-z / ((k + 1 : ℕ) : ℂ)) ^ ((-1 : ℤ) ^ (r - 1))) ^
            ((k + 1) ^ (r - 1)) := by
  rfl

/-- Factorization of $S_{m+1}(z)$ in terms of $\Phi_m$ for $m \ge 1$ away from the poles
$z = -n$ ($n \ge 1$) when $m$ is odd:
$S_{m+1}(z) = e^{z^m / m} \Phi_m(-z) \Phi_m(z)^{(-1)^m}$. -/
theorem kurokawaMultipleSine_succ {m : ℕ} (hm : 1 ≤ m) {z : ℂ}
    (hz : Even m ∨ ∀ n : ℕ, 1 ≤ n → z ≠ -(n : ℂ)) :
    kurokawaMultipleSine (m + 1) z =
      Complex.exp (z ^ m / (m : ℂ)) * oneSidedWallisProd m (-z) *
        oneSidedWallisProd m z ^ ((-1 : ℤ) ^ m) := by
  rcases m with _ | m'
  · exact absurd hm (by omega)
  have hm_sub : m' + 1 + 1 - 1 = m' + 1 := Nat.add_sub_cancel (m' + 1) 1
  rw [kurokawaMultipleSine_def, hm_sub]
  rcases Nat.even_or_odd (m' + 1) with hm_even | hm_odd
  · have hsign : (-1 : ℤ) ^ (m' + 1) = 1 := hm_even.neg_one_pow
    have hprod :=
      (hasProd_oneSidedWallisFactor (m' + 1) (-z)).mul
        (hasProd_oneSidedWallisFactor (m' + 1) z)
    have hcongr : (fun k : ℕ ↦
        (kurokawaCanonicalFactor (m' + 1 + 1) (z / ((k + 1 : ℕ) : ℂ)) *
          kurokawaCanonicalFactor (m' + 1 + 1) (-z / ((k + 1 : ℕ) : ℂ)) ^ (1 : ℤ)) ^
          ((k + 1) ^ (m' + 1))) =
        fun k : ℕ ↦
          oneSidedWallisFactor (m' + 1) (k + 1) (-z) *
            oneSidedWallisFactor (m' + 1) (k + 1) z := by
      ext k
      rw [zpow_one, mul_pow,
        ← kurokawaCanonicalFactor_neg_div_pow_eq (m' + 1) (Nat.le_add_left 1 k) (-z),
        neg_neg, kurokawaCanonicalFactor_neg_div_pow_eq (m' + 1) (Nat.le_add_left 1 k) z]
    rw [hsign, zpow_one, hcongr, hprod.tprod_eq, mul_assoc]
  · have hz_ne : ∀ n : ℕ, 1 ≤ n → z ≠ -(n : ℂ) := by
      rcases hz with hev | hne
      · exact absurd hev (Nat.not_even_iff_odd.mpr hm_odd)
      · exact hne
    have hphi_ne : oneSidedWallisProd (m' + 1) z ≠ 0 := by
      intro h0
      rw [oneSidedWallisProd_eq_zero_iff] at h0
      rcases h0 with ⟨n, hn, hzn⟩
      exact hz_ne n hn hzn
    have hinv : HasProd (fun k : ℕ ↦ (oneSidedWallisFactor (m' + 1) (k + 1) z)⁻¹)
        (oneSidedWallisProd (m' + 1) z)⁻¹ :=
      (hasProd_oneSidedWallisFactor (m' + 1) z).inv₀ hphi_ne
    have hprod := (hasProd_oneSidedWallisFactor (m' + 1) (-z)).mul hinv
    have hsign : (-1 : ℤ) ^ (m' + 1) = -1 := hm_odd.neg_one_pow
    have hcongr : (fun k : ℕ ↦
        (kurokawaCanonicalFactor (m' + 1 + 1) (z / ((k + 1 : ℕ) : ℂ)) *
          kurokawaCanonicalFactor (m' + 1 + 1) (-z / ((k + 1 : ℕ) : ℂ)) ^ (-1 : ℤ)) ^
          ((k + 1) ^ (m' + 1))) =
        fun k : ℕ ↦
          oneSidedWallisFactor (m' + 1) (k + 1) (-z) *
            (oneSidedWallisFactor (m' + 1) (k + 1) z)⁻¹ := by
      ext k
      rw [zpow_neg_one, mul_pow, inv_pow,
        ← kurokawaCanonicalFactor_neg_div_pow_eq (m' + 1) (Nat.le_add_left 1 k) (-z),
        neg_neg, kurokawaCanonicalFactor_neg_div_pow_eq (m' + 1) (Nat.le_add_left 1 k) z]
    rw [hsign, zpow_neg_one, hcongr, hprod.tprod_eq, mul_assoc]

/-! ### Even branch $m = 2a$ ($a \ge 1$) and Kurokawa odd multiple sine $S_{2a+1}$ -/

/-- For even weight $m = 2a$ ($a \ge 1$), Kurokawa's odd multiple sine factors as
$S_{2a+1}(z) = e^{z^{2a} / (2a)} \Phi_{2a}(-z) \Phi_{2a}(z)$. -/
theorem kurokawaMultipleSine_two_mul_add_one {a : ℕ} (ha : 1 ≤ a) (z : ℂ) :
    kurokawaMultipleSine (2 * a + 1) z =
      Complex.exp (z ^ (2 * a) / (2 * (a : ℂ))) *
        oneSidedWallisProd (2 * a) (-z) * oneSidedWallisProd (2 * a) z := by
  have hm : 1 ≤ 2 * a := by omega
  have h := kurokawaMultipleSine_succ hm (Or.inl (even_two_mul a)) (z := z)
  have hsign : (-1 : ℤ) ^ (2 * a) = 1 := (even_two_mul a).neg_one_pow
  rw [hsign, zpow_one] at h
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using h

/-- For $a \ge 1$, the even parameterized Wallis product relates to Kurokawa's odd multiple
sine by $F_{2a}(z) = e^{-z^{2a} / (2a)} S_{2a+1}(z)$. -/
theorem wallisParamProd_two_mul_eq_kurokawaMultipleSine {a : ℕ} (ha : 1 ≤ a) (z : ℂ) :
    wallisParamProd (2 * a) z =
      Complex.exp (-z ^ (2 * a) / (2 * (a : ℂ))) * kurokawaMultipleSine (2 * a + 1) z := by
  rw [kurokawaMultipleSine_two_mul_add_one ha z]
  have hmul : oneSidedWallisProd (2 * a) (-z) * oneSidedWallisProd (2 * a) z =
      wallisParamProd (2 * a) z := by
    rw [mul_comm, oneSidedWallisProd_mul_neg]
  symm
  calc Complex.exp (-z ^ (2 * a) / (2 * (a : ℂ))) *
        (Complex.exp (z ^ (2 * a) / (2 * (a : ℂ))) *
          oneSidedWallisProd (2 * a) (-z) * oneSidedWallisProd (2 * a) z)
      = (Complex.exp (-z ^ (2 * a) / (2 * (a : ℂ))) *
          Complex.exp (z ^ (2 * a) / (2 * (a : ℂ)))) *
          (oneSidedWallisProd (2 * a) (-z) * oneSidedWallisProd (2 * a) z) := by ring
    _ = Complex.exp (-z ^ (2 * a) / (2 * (a : ℂ)) + z ^ (2 * a) / (2 * (a : ℂ))) *
          wallisParamProd (2 * a) z := by rw [Complex.exp_add, hmul]
    _ = wallisParamProd (2 * a) z := by
        rw [neg_div, neg_add_cancel, Complex.exp_zero, one_mul]

/-- Inverse relation $S_{2a+1}(z) = e^{z^{2a} / (2a)} F_{2a}(z)$ for $a \ge 1$. -/
theorem kurokawaMultipleSine_two_mul_add_one_eq_exp_mul_wallisParamProd {a : ℕ} (ha : 1 ≤ a)
    (z : ℂ) :
    kurokawaMultipleSine (2 * a + 1) z =
      Complex.exp (z ^ (2 * a) / (2 * (a : ℂ))) * wallisParamProd (2 * a) z := by
  rw [kurokawaMultipleSine_two_mul_add_one ha z, mul_assoc,
    mul_comm (oneSidedWallisProd (2 * a) (-z)) (oneSidedWallisProd (2 * a) z),
    oneSidedWallisProd_mul_neg]

/-- For every $a \ge 1$, Kurokawa's odd multiple sine $S_{2a+1}$ is entire on $\mathbb{C}$. -/
theorem differentiable_kurokawaMultipleSine_two_mul_add_one {a : ℕ} (ha : 1 ≤ a) :
    Differentiable ℂ (kurokawaMultipleSine (2 * a + 1)) := by
  have hfun : kurokawaMultipleSine (2 * a + 1) =
      fun z : ℂ ↦ Complex.exp (z ^ (2 * a) / (2 * (a : ℂ))) * wallisParamProd (2 * a) z :=
    funext (kurokawaMultipleSine_two_mul_add_one_eq_exp_mul_wallisParamProd ha)
  rw [hfun]
  exact (((differentiable_id.pow (2 * a)).div_const _).cexp).mul
    (differentiable_wallisParamProd (2 * a))

/-- Zero of $S_{2a+1}$ at $z = 1$ for $a \ge 1$: $S_{2a+1}(1) = 0$. -/
theorem kurokawaMultipleSine_two_mul_add_one_one {a : ℕ} (ha : 1 ≤ a) :
    kurokawaMultipleSine (2 * a + 1) 1 = 0 := by
  rw [kurokawaMultipleSine_two_mul_add_one_eq_exp_mul_wallisParamProd ha 1,
    wallisParamProd_one, mul_zero]

/-- Derivative identity at $z = 1$: $F_{2a}'(1) = e^{-1 / (2a)} S_{2a+1}'(1)$ for $a \ge 1$. -/
theorem deriv_wallisParamProd_two_mul_one {a : ℕ} (ha : 1 ≤ a) :
    deriv (wallisParamProd (2 * a)) 1 =
      Complex.exp (-1 / (2 * (a : ℂ))) * deriv (kurokawaMultipleSine (2 * a + 1)) 1 := by
  let A : ℂ → ℂ := fun z ↦ Complex.exp (-z ^ (2 * a) / (2 * (a : ℂ)))
  let B : ℂ → ℂ := kurokawaMultipleSine (2 * a + 1)
  have hfun : wallisParamProd (2 * a) = fun z ↦ A z * B z :=
    funext (wallisParamProd_two_mul_eq_kurokawaMultipleSine ha)
  have hA : DifferentiableAt ℂ A 1 :=
    (((differentiable_id.pow (2 * a)).neg.div_const _).cexp).differentiableAt
  have hB : DifferentiableAt ℂ B 1 :=
    (differentiable_kurokawaMultipleSine_two_mul_add_one ha).differentiableAt
  have hmul : HasDerivAt (fun z ↦ A z * B z) (deriv A 1 * B 1 + A 1 * deriv B 1) 1 :=
    hA.hasDerivAt.mul hB.hasDerivAt
  have hB1 : B 1 = 0 := kurokawaMultipleSine_two_mul_add_one_one ha
  have hA1 : A 1 = Complex.exp (-1 / (2 * (a : ℂ))) := by
    simp [A]
  rw [hfun, hmul.deriv, hB1, mul_zero, zero_add, hA1]

/-- Relation between the derivative $S_{2a+1}'(1)$ and the even regularised Wallis product
$P_{2a}$ for $a \ge 1$: $S_{2a+1}'(1) = -2 \exp(H_a + 1 / (2a)) P_{2a}$. -/
theorem deriv_kurokawaMultipleSine_two_mul_add_one_one_eq_wallisProd {a : ℕ} (ha : 1 ≤ a) :
    deriv (kurokawaMultipleSine (2 * a + 1)) 1 =
      -2 * Complex.exp ((harmonic a : ℂ) + 1 / (2 * (a : ℂ))) * (wallisProd (2 * a) : ℂ) := by
  have hF := deriv_wallisParamProd_one (2 * a)
  rw [wallisCutoff_two_mul, deriv_wallisParamProd_two_mul_one ha] at hF
  have hmul := congr_arg (fun w : ℂ ↦ Complex.exp (1 / (2 * (a : ℂ))) * w) hF
  calc deriv (kurokawaMultipleSine (2 * a + 1)) 1
      = (Complex.exp (1 / (2 * (a : ℂ))) * Complex.exp (-1 / (2 * (a : ℂ)))) *
          deriv (kurokawaMultipleSine (2 * a + 1)) 1 := by
        rw [← Complex.exp_add, neg_div, add_neg_cancel, Complex.exp_zero, one_mul]
    _ = Complex.exp (1 / (2 * (a : ℂ))) *
          (-2 * Complex.exp (harmonic a : ℂ) * (wallisProd (2 * a) : ℂ)) := by
        rw [mul_assoc, hmul]
    _ = -2 * (Complex.exp (harmonic a : ℂ) * Complex.exp (1 / (2 * (a : ℂ)))) *
          (wallisProd (2 * a) : ℂ) := by ring
    _ = -2 * Complex.exp ((harmonic a : ℂ) + 1 / (2 * (a : ℂ))) * (wallisProd (2 * a) : ℂ) := by
        rw [← Complex.exp_add]

/-- For every integer $s \ge 2$, the Riemann zeta value $\zeta(s)$ is real, so
$(\mathrm{Re}\,\zeta(s) : \mathbb{C}) = \zeta(s)$. -/
lemma riemannZeta_nat_ofReal_re {s : ℕ} (hs : 2 ≤ s) :
    ((riemannZeta (s : ℂ)).re : ℂ) = riemannZeta (s : ℂ) := by
  have hs1 : 1 < (s : ℂ).re := by
    simp only [Complex.natCast_re]
    exact_mod_cast (by omega : 1 < s)
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs1]
  have hreal : (∑' n : ℕ, 1 / ((n : ℂ) + 1) ^ (s : ℂ)) =
      ((∑' n : ℕ, 1 / ((n + 1 : ℕ) : ℝ) ^ s : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun n ↦ ?_
    rw [Complex.cpow_natCast]
    push_cast
    rfl
  rw [hreal, Complex.ofReal_re]

/-- Closed-form evaluation of $S_{2a+1}'(1)$ for $a \ge 1$ in terms of $\pi$ and odd Riemann zeta
values $\zeta(2\ell + 1)$. -/
theorem deriv_kurokawaMultipleSine_two_mul_add_one_one {a : ℕ} (ha : 1 ≤ a) :
    deriv (kurokawaMultipleSine (2 * a + 1)) 1 =
      -2 * (Real.pi : ℂ) *
        Complex.exp
          (2 * (a : ℂ) *
            ∑ l ∈ Finset.Icc 1 (a - 1),
              (-1 : ℂ) ^ (l + 1) *
                ((Nat.factorial (2 * a - 1) : ℂ) / (Nat.factorial (2 * a - 2 * l) : ℂ)) *
                (riemannZeta (2 * (l : ℂ) + 1) / (2 * (Real.pi : ℂ)) ^ (2 * l))) := by
  rw [deriv_kurokawaMultipleSine_two_mul_add_one_one_eq_wallisProd ha, wallisProd_two_mul ha]
  push_cast
  have hsum_eq :
      (∑ l ∈ Finset.Icc 1 (a - 1),
          (-1 : ℂ) ^ (l + 1) *
            ((Nat.factorial (2 * a - 1) : ℂ) / (Nat.factorial (2 * a - 2 * l) : ℂ)) *
            (((riemannZeta (2 * (l : ℂ) + 1)).re : ℂ) / (2 * (Real.pi : ℂ)) ^ (2 * l))) =
        ∑ l ∈ Finset.Icc 1 (a - 1),
          (-1 : ℂ) ^ (l + 1) *
            ((Nat.factorial (2 * a - 1) : ℂ) / (Nat.factorial (2 * a - 2 * l) : ℂ)) *
            (riemannZeta (2 * (l : ℂ) + 1) / (2 * (Real.pi : ℂ)) ^ (2 * l)) := by
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
    have hzeta := riemannZeta_nat_ofReal_re (s := 2 * l + 1) (by omega)
    have hcast : ((2 * l + 1 : ℕ) : ℂ) = 2 * (l : ℂ) + 1 := by
      push_cast
      ring
    rw [hcast] at hzeta
    rw [hzeta]
  rw [hsum_eq]
  set S : ℂ := 2 * (a : ℂ) * ∑ l ∈ Finset.Icc 1 (a - 1),
    (-1 : ℂ) ^ (l + 1) *
      ((Nat.factorial (2 * a - 1) : ℂ) / (Nat.factorial (2 * a - 2 * l) : ℂ)) *
      (riemannZeta (2 * (l : ℂ) + 1) / (2 * (Real.pi : ℂ)) ^ (2 * l))
  have hexp :
      Complex.exp ((harmonic a : ℂ) + 1 / (2 * (a : ℂ))) *
          Complex.exp (-(harmonic a : ℂ) - 1 / (2 * (a : ℂ)) + S) =
        Complex.exp S := by
    rw [← Complex.exp_add]
    congr 1
    ring
  calc -2 * Complex.exp ((harmonic a : ℂ) + 1 / (2 * (a : ℂ))) *
        ((Real.pi : ℂ) * Complex.exp (-(harmonic a : ℂ) - 1 / (2 * (a : ℂ)) + S))
      = -2 * (Real.pi : ℂ) *
          (Complex.exp ((harmonic a : ℂ) + 1 / (2 * (a : ℂ))) *
            Complex.exp (-(harmonic a : ℂ) - 1 / (2 * (a : ℂ)) + S)) := by ring
    _ = -2 * (Real.pi : ℂ) * Complex.exp S := by rw [hexp]

/-- Evaluation $S_3'(1) = -2\pi$ for Kurokawa's triple sine function ($a = 1$). -/
theorem deriv_kurokawaMultipleSine_three_one :
    deriv (kurokawaMultipleSine 3) 1 = -2 * (Real.pi : ℂ) := by
  have h := deriv_kurokawaMultipleSine_two_mul_add_one_one (a := 1) le_rfl
  simpa using h

/-- Recovery of $P_2$ from $S_3'(1)$: $P_2 = -S_3'(1) / (2 \exp(H_1 + 1/2))$. -/
theorem wallisProd_two_eq_neg_deriv_kurokawaMultipleSine_three_one :
    (wallisProd 2 : ℂ) =
      -deriv (kurokawaMultipleSine 3) 1 / (2 * Complex.exp ((harmonic 1 : ℂ) + 1 / 2)) := by
  have h := deriv_kurokawaMultipleSine_two_mul_add_one_one_eq_wallisProd (a := 1) le_rfl
  have h21 : 2 * (1 : ℕ) = 2 := rfl
  have h3 : 2 * (1 : ℕ) + 1 = 3 := rfl
  have hden : (2 : ℂ) * Complex.exp ((harmonic 1 : ℂ) + 1 / 2) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.exp_ne_zero _)
  rw [h21, h3] at h
  simp only [Nat.cast_one, mul_one] at h
  rw [h]
  field

/-- Allouche's evaluation $P_2 = \pi / e^{3/2}$ via Kurokawa's triple sine function. -/
theorem wallisProd_two_eq_pi_div_exp_three_halves :
    (wallisProd 2 : ℂ) = (Real.pi : ℂ) / Complex.exp (3 / 2 : ℂ) := by
  rw [wallisProd_two_eq_neg_deriv_kurokawaMultipleSine_three_one,
    deriv_kurokawaMultipleSine_three_one]
  have hh1 : (harmonic 1 : ℂ) + 1 / 2 = (3 / 2 : ℂ) := by
    simp [harmonic]
    norm_num
  rw [hh1]
  have hexp : Complex.exp (3 / 2 : ℂ) ≠ 0 := Complex.exp_ne_zero _
  field

/-- Imaginary-point relation $F_{2a}(i) = e^{-(-1)^a / (2a)} S_{2a+1}(i)$ for $a \ge 1$. -/
theorem wallisParamProd_two_mul_I {a : ℕ} (ha : 1 ≤ a) :
    wallisParamProd (2 * a) Complex.I =
      Complex.exp (-(-1 : ℂ) ^ a / (2 * (a : ℂ))) *
        kurokawaMultipleSine (2 * a + 1) Complex.I := by
  rw [wallisParamProd_two_mul_eq_kurokawaMultipleSine ha Complex.I, pow_mul, Complex.I_sq]

/-- Value of Kurokawa's odd multiple sine at $z = i$ in terms of the even hyperbolic companion
$P_{2a}^+$ for $a \ge 1$:
$S_{2a+1}(i) = 2 \exp(E_{2a} + (-1)^a / (2a)) P_{2a}^+$. -/
theorem kurokawaMultipleSine_two_mul_add_one_I {a : ℕ} (ha : 1 ≤ a) :
    kurokawaMultipleSine (2 * a + 1) Complex.I =
      2 * Complex.exp ((altHarmonicCutoff (2 * a) : ℂ) + (-1 : ℂ) ^ a / (2 * (a : ℂ))) *
        (wallisHypProd (2 * a) : ℂ) := by
  rw [kurokawaMultipleSine_two_mul_add_one_eq_exp_mul_wallisParamProd ha Complex.I,
    pow_mul, Complex.I_sq, wallisParamProd_I_eq_two_mul_exp_mul_hyp (2 * a)]
  calc Complex.exp ((-1 : ℂ) ^ a / (2 * (a : ℂ))) *
        (2 * Complex.exp (altHarmonicCutoff (2 * a) : ℂ) * (wallisHypProd (2 * a) : ℂ))
      = 2 * (Complex.exp (altHarmonicCutoff (2 * a) : ℂ) *
          Complex.exp ((-1 : ℂ) ^ a / (2 * (a : ℂ)))) * (wallisHypProd (2 * a) : ℂ) := by ring
    _ = 2 * Complex.exp ((altHarmonicCutoff (2 * a) : ℂ) + (-1 : ℂ) ^ a / (2 * (a : ℂ))) *
          (wallisHypProd (2 * a) : ℂ) := by rw [← Complex.exp_add]

/-! ### Odd branch $m = 2a + 1$ and Kurokawa even multiple sine $S_{2a+2}$ -/

/-- For odd weight $m = 2a + 1$, Kurokawa's even multiple sine takes the quotient form
$S_{2a+2}(z) = e^{z^{2a+1} / (2a + 1)} \frac{\Phi_{2a+1}(-z)}{\Phi_{2a+1}(z)}$ away from the
poles $z = -n$ ($n \ge 1$). -/
theorem kurokawaMultipleSine_two_mul_add_two (a : ℕ) {z : ℂ}
    (hz : ∀ n : ℕ, 1 ≤ n → z ≠ -(n : ℂ)) :
    kurokawaMultipleSine (2 * a + 2) z =
      Complex.exp (z ^ (2 * a + 1) / (2 * (a : ℂ) + 1)) *
        (oneSidedWallisProd (2 * a + 1) (-z) / oneSidedWallisProd (2 * a + 1) z) := by
  have hm : 1 ≤ 2 * a + 1 := by omega
  have h := kurokawaMultipleSine_succ hm (Or.inr hz)
  have hodd : Odd (2 * a + 1) := ⟨a, rfl⟩
  have hsign : (-1 : ℤ) ^ (2 * a + 1) = -1 := hodd.neg_one_pow
  rw [show 2 * a + 1 + 1 = 2 * a + 2 by omega, hsign, zpow_neg_one, mul_assoc,
    ← div_eq_mul_inv] at h
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using h

/-- Odd-branch symmetric product representation at $z = 1$:
$F_{2a+1}(1) = \Phi_{2a+1}(1) \Phi_{2a+1}(-1)$. -/
theorem wallisParamProd_two_mul_add_one_one (a : ℕ) :
    wallisParamProd (2 * a + 1) 1 =
      oneSidedWallisProd (2 * a + 1) 1 * oneSidedWallisProd (2 * a + 1) (-1) :=
  (oneSidedWallisProd_mul_neg (2 * a + 1) 1).symm

/-- Odd-branch symmetric product representation at $z = i$:
$F_{2a+1}(i) = \Phi_{2a+1}(i) \Phi_{2a+1}(-i)$. -/
theorem wallisParamProd_two_mul_add_one_I (a : ℕ) :
    wallisParamProd (2 * a + 1) Complex.I =
      oneSidedWallisProd (2 * a + 1) Complex.I * oneSidedWallisProd (2 * a + 1) (-Complex.I) :=
  (oneSidedWallisProd_mul_neg (2 * a + 1) Complex.I).symm

end Papers.arxiv_2606_23973
