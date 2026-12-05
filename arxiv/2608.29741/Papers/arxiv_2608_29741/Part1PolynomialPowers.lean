module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua W. E. Farrell, "Wallis-type products
   with polynomial exponents and the Dirichlet beta function at negative integers",
   arXiv:2608.29741, https://arxiv.org/abs/2608.29741. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.MultipleGamma.Basic
public import Papers.arxiv_2608_29741.Part1Products

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Sum
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Part I: Type-$N$ Products and Polynomial Exponents

This module formalizes Sections 4 and 5 of Farrell's paper, covering the Vigneras multiple
gamma bridge identities, the Type-$N$ product theorem in both standard (`k ≥ 1`) and shifted
(`k ≥ 0`) forms together with signed-weight formulations, the binomial power-sum criterion, the
Type-$N$ analogue finder lifting any Type-1 product to every level (including the direct
identities `typeN_analogue_finder_eq_type1` and `typeN_analogue_finder_real_eq_type1`), Wallis
products at every level, the same-block multi-exponent evaluations, the shift lemma for difference
blocks, the $k^2$ and $k^3$ polynomial-exponent evaluations, and the general $\pi^{M!}$ family.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2608_29741

open Complex Filter Topology
open scoped Real

/-! ### Private utility lemmas -/

private lemma hasProd_of_ofReal {f : ℕ → ℝ} {L : ℝ}
    (h : HasProd (fun k : ℕ ↦ (f k : ℂ)) (L : ℂ)) : HasProd f L :=
  (Complex.continuous_re.continuousAt.tendsto.comp h).congr fun s ↦ by
    dsimp only [Function.comp_apply]; rw [← Complex.ofReal_prod, Complex.ofReal_re]

private lemma hasProd_zpow₀ {α K : Type*} [CommGroupWithZero K] [TopologicalSpace K]
    [ContinuousMul K] [ContinuousInv₀ K] {f : α → K} {a : K}
    (hf : HasProd f a) (ha : a ≠ 0) (m : ℤ) : HasProd (fun x ↦ f x ^ m) (a ^ m) := by
  rcases m with m | m
  · simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hf.pow m
  · simpa only [zpow_negSucc, ← inv_pow] using (hf.inv₀ ha).pow (m + 1)

private lemma prod_zpow_const {ι G : Type*} [CommGroupWithZero G] {c : G} (hc : c ≠ 0)
    (s : Finset ι) (w : ι → ℤ) : ∏ l ∈ s, c ^ w l = c ^ (∑ l ∈ s, w l) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hc]

private lemma nat_add_one_ne_zero (k : ℕ) : ((k : ℂ) + 1) ≠ 0 := by
  rw [show (k : ℂ) + 1 = (((k + 1 : ℕ) : ℂ)) by push_cast; rfl]
  exact Nat.cast_ne_zero.mpr (by omega)

private lemma norm_nat_add_one (k : ℕ) : ‖((k : ℂ) + 1)‖ = (k : ℝ) + 1 := by
  rw [show ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]

private lemma one_add_ne_zero_of_norm_le {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) : 1 + w ≠ 0 := fun h0 ↦ by
  have htri := norm_sub_norm_le (1 : ℂ) (-w)
  simp only [sub_neg_eq_add, norm_one, norm_neg, h0, norm_zero] at htri; linarith

private lemma ofReal_ne_neg_nat_add_one {ι : Type*} {s : Finset ι} {c : ι → ℝ}
    (hc : ∀ l ∈ s, ∀ m : ℕ, c l ≠ -((m + 1 : ℕ) : ℝ)) : ∀ l ∈ s, ∀ m : ℕ,
    (c l : ℂ) ≠ -((m + 1 : ℕ) : ℂ) := fun l hl m hm ↦ hc l hl m (by exact_mod_cast hm)

private lemma ofReal_ne_neg_nat {ι : Type*} {s : Finset ι} {c : ι → ℝ}
    (hc : ∀ l ∈ s, ∀ m : ℕ, c l ≠ -(m : ℝ)) : ∀ l ∈ s, ∀ m : ℕ,
    (c l : ℂ) ≠ -(m : ℂ) := fun l hl m hm ↦ hc l hl m (by exact_mod_cast hm)

private lemma ofReal_fin_ne_neg_nat_add_one {i : ℕ} {a : Fin i → ℝ}
    (ha : ∀ l (m : ℕ), a l ≠ -((m + 1 : ℕ) : ℝ)) : ∀ l (m : ℕ),
    (a l : ℂ) ≠ -((m + 1 : ℕ) : ℂ) := fun l m hm ↦ ha l m (by exact_mod_cast hm)

private lemma ofReal_fin_ne_neg_nat {i : ℕ} {a : Fin i → ℝ}
    (ha : ∀ l (m : ℕ), a l ≠ -(m : ℝ)) : ∀ l (m : ℕ),
    (a l : ℂ) ≠ -(m : ℂ) := fun l m hm ↦ ha l m (by exact_mod_cast hm)

private lemma ne_neg_nat_add_one_of_neg_one_lt (x : ℝ) (hx : -1 < x) (m : ℕ) :
    x ≠ -((m + 1 : ℕ) : ℝ) := fun hm ↦ by push_cast at hm; linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma choose_add_le_pow (m k : ℕ) : Nat.choose (m + k) m ≤ (k + 1) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hmul : (m + 1) * Nat.choose (m + 1 + k) (m + 1) =
        (m + 1 + k) * Nat.choose (m + k) m := by
      rw [show m + 1 + k = (m + k) + 1 by omega]
      linarith [Nat.add_one_mul_choose_eq (m + k) m]
    have hbound : m + 1 + k ≤ (m + 1) * (k + 1) := by nlinarith
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.succ_pos m)
    rw [hmul, pow_succ', Nat.succ_eq_add_one]
    exact (Nat.mul_le_mul hbound ih).trans_eq (by ring)

private lemma icc_one_eq_image_succ (n : ℕ) :
    Finset.Icc 1 n = (Finset.range n).image Nat.succ := by
  ext j; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨j - 1, by omega, by omega⟩, fun ⟨a, _, h⟩ ↦ by omega⟩

private lemma norm_log_one_add_sub_sum_le (n : ℕ) {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ‖Complex.log (1 + w) - ∑ j ∈ Finset.Icc 1 n, (-1 : ℂ) ^ (j - 1) * w ^ j / (j : ℂ)‖ ≤
      2 * ‖w‖ ^ (n + 1) := by
  have hsum : ∑ j ∈ Finset.Icc 1 n, (-1 : ℂ) ^ (j - 1) * w ^ j / (j : ℂ) =
      Complex.logTaylor (n + 1) w := by
    rw [Complex.logTaylor, Finset.sum_range_succ', pow_one, pow_zero, mul_one, Nat.cast_zero,
      div_zero, add_zero, icc_one_eq_image_succ,
      Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ.inj h)]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp [Nat.succ_eq_add_one, show i + 1 + 1 = i + 2 by omega, pow_add]
  have hinv : (1 - ‖w‖)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  calc _ ≤ ‖w‖ ^ (n + 1) * (1 - ‖w‖)⁻¹ / ((n : ℝ) + 1) :=
        hsum ▸ Complex.norm_log_sub_logTaylor_le n (hw.trans_lt (by norm_num))
    _ ≤ ‖w‖ ^ (n + 1) * 2 / 1 := by gcongr; linarith
    _ = 2 * ‖w‖ ^ (n + 1) := by ring

private lemma prod_pascal_telescope {G : Type*} [CommGroupWithZero G]
    {n : ℕ} (hn : 1 ≤ n) (f : ℕ → G) (hf : ∀ r, f r ≠ 0) :
    ∏ r ∈ Finset.range n, (f r * (f (r + 1))⁻¹) ^ ((-1 : ℤ) ^ r * (Nat.choose (n - 1) r : ℤ)) =
      ∏ r ∈ Finset.range (n + 1), f r ^ ((-1 : ℤ) ^ r * (Nat.choose n r : ℤ)) := by
  rcases n with _ | m; · omega
  simp only [Nat.add_sub_cancel]
  let e : ℕ → ℤ := fun r ↦ (-1 : ℤ) ^ r * (Nat.choose m r : ℤ)
  have hsplit : ∏ r ∈ Finset.range (m + 1), (f r * (f (r + 1))⁻¹) ^ e r =
      (∏ r ∈ Finset.range (m + 1), f r ^ e r) *
        ∏ r ∈ Finset.range (m + 1), f (r + 1) ^ (-e r) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun r _ ↦ by rw [mul_zpow, inv_zpow, zpow_neg]
  have hleft : ∏ r ∈ Finset.range (m + 1), f r ^ e r =
      (∏ r ∈ Finset.range m, f (r + 1) ^ e (r + 1)) * f 0 ^ (1 : ℤ) := by
    rw [Finset.prod_range_succ']; simp [e]
  have hright : ∏ r ∈ Finset.range (m + 1), f (r + 1) ^ (-e r) =
      (∏ r ∈ Finset.range m, f (r + 1) ^ (-e r)) *
        f (m + 1) ^ ((-1 : ℤ) ^ (m + 1) * (Nat.choose (m + 1) (m + 1) : ℤ)) := by
    rw [Finset.prod_range_succ]; congr 2; dsimp only [e]
    rw [Nat.choose_self, Nat.choose_self, Nat.cast_one, mul_one, mul_one, pow_succ]; ring
  have hmid : (∏ r ∈ Finset.range m, f (r + 1) ^ e (r + 1)) *
        (∏ r ∈ Finset.range m, f (r + 1) ^ (-e r)) = ∏ r ∈ Finset.range m,
        f (r + 1) ^ ((-1 : ℤ) ^ (r + 1) * (Nat.choose (m + 1) (r + 1) : ℤ)) := by
    rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [← zpow_add₀ (hf (r + 1))]; congr 1; dsimp only [e]
    rw [Nat.choose_succ_succ, pow_succ]; push_cast; ring
  rw [hsplit, hleft, hright, mul_mul_mul_comm, hmid]
  symm; rw [Finset.prod_range_succ, Finset.prod_range_succ']
  simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one]; ac_rfl

private lemma sum_weighted_poly_zero {ι : Type*} {n : ℕ} {s : Finset ι} {w : ι → ℤ} {c : ι → ℂ}
    (hsum : ∀ j ∈ Finset.Icc 1 n, ∑ l ∈ s, (w l : ℂ) * c l ^ j = 0) (f : ℕ → ℂ) :
    ∑ l ∈ s, (w l : ℂ) * ∑ j ∈ Finset.Icc 1 n, f j * c l ^ j = 0 := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _,
    Finset.sum_comm]
  exact Finset.sum_eq_zero fun j hj ↦ by rw [← Finset.mul_sum, hsum j hj, mul_zero]

private abbrev LiftIdx (i n : ℕ) := (Fin i × Fin n) ⊕ (Fin i × Fin n)

private def liftWt (n : ℕ) {i : ℕ} : LiftIdx i n → ℤ :=
  Sum.elim (fun p ↦ (-1 : ℤ) ^ p.2.1 * (Nat.choose (n - 1) p.2.1 : ℤ))
    (fun p ↦ -((-1 : ℤ) ^ p.2.1 * (Nat.choose (n - 1) p.2.1 : ℤ)))

private def liftSlot {R : Type*} [Ring R] {i n : ℕ} (a b : Fin i → R) : LiftIdx i n → R :=
  Sum.elim (fun p ↦ a p.1 + (p.2.1 : R)) (fun p ↦ b p.1 + (p.2.1 : R))

private lemma pair_slots_sum_zero {R : Type*} [Ring R] {i : ℕ} (a b : Fin i → R)
    {n : ℕ} (hsum : ∀ j ∈ Finset.Icc 1 n, ∑ l, a l ^ j = ∑ l, b l ^ j) :
    let s : Finset (Fin i ⊕ Fin i) := Finset.univ.disjSum Finset.univ
    let w : Fin i ⊕ Fin i → ℤ := Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)
    let c : Fin i ⊕ Fin i → R := Sum.elim a b
    (∑ x ∈ s, w x = 0) ∧ (∀ j ∈ Finset.Icc 1 n, ∑ x ∈ s, (w x : R) * c x ^ j = 0) :=
  ⟨by simp, fun j hj ↦ by
    simp only [Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr, Int.cast_one, one_mul,
      Int.cast_neg, neg_mul, Finset.sum_neg_distrib, ← sub_eq_add_neg, sub_eq_zero]
    exact hsum j hj⟩

private lemma pair_slots_prod {R : Type*} [Field R] {i : ℕ} (a b : Fin i → R) (k : ℕ) :
    ∏ x ∈ (Finset.univ : Finset (Fin i)).disjSum Finset.univ,
      ((k + 1 : R) + Sum.elim a b x) ^ Sum.elim (fun _ ↦ (1 : ℤ)) (fun _ ↦ -1) x =
      (∏ l, ((k + 1 : R) + a l)) / (∏ l, ((k + 1 : R) + b l)) := by
  simp [Finset.prod_inv_distrib, div_eq_mul_inv]

/-! ### Section 4: Multiple gamma functions and Type-$N$ products -/

/-- Identification at order $1$: $\Gamma_1(z) = \Gamma(z)$. -/
theorem multGamma_one (z : ℂ) : Complex.multGamma 1 z = Complex.Gamma z :=
  Complex.multGamma_one_eq_Gamma z

/-- Real identification at order $1$: $\Gamma_1(x) = \Gamma(x)$. -/
theorem multGamma_one_real (x : ℝ) : Real.multGamma 1 x = Real.Gamma x :=
  Real.multGamma_one x

/-- Identification at order $2$: $\Gamma_2(z) = G(z)^{-1}$. -/
theorem multGamma_two (z : ℂ) : Complex.multGamma 2 z = (AutomorphicForm.barnesG z)⁻¹ :=
  Complex.multGamma_two_eq_inv_barnesG z

/-- Real identification at order $2$: $\Gamma_2(x) = G(x)^{-1}$. -/
theorem multGamma_two_real (x : ℝ) : Real.multGamma 2 x = (Real.barnesG x)⁻¹ :=
  Real.multGamma_two x

/-- Normalization $\Gamma_n(1) = 1$. -/
theorem multGamma_eval_one (n : ℕ) : Complex.multGamma n 1 = 1 :=
  Complex.multGamma_eval_one n

/-- Real normalization $\Gamma_n(1) = 1$. -/
theorem multGamma_eval_one_real (n : ℕ) : Real.multGamma n 1 = 1 :=
  Real.multGamma_eval_one n

/-- Shift functional equation $\Gamma_{n+1}(z + 1) = \Gamma_{n+1}(z) / \Gamma_n(z)$
for $n \ge 1$ and $z \notin \mathbb{Z}_{\le 0}$. -/
theorem multGamma_succ_add_one {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : ∀ m : ℕ, z ≠ -(m : ℂ)) :
    Complex.multGamma (n + 1) (z + 1) = Complex.multGamma (n + 1) z / Complex.multGamma n z :=
  Complex.multGamma_succ_add_one hn hz

/-- Real shift functional equation $\Gamma_{n+1}(x + 1) = \Gamma_{n+1}(x) / \Gamma_n(x)$
for $n \ge 1$ and $x > 0$. -/
theorem multGamma_succ_add_one_real {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    Real.multGamma (n + 1) (x + 1) = Real.multGamma (n + 1) x / Real.multGamma n x :=
  Real.multGamma_succ_add_one hn hx

/-- **Signed-multiplicity Type-$N$ product** ($k \ge 1$ shifted form, Remark `rem:signed`):
if slots $c_\ell \notin \mathbb{Z}_{< 0}$ carry integer weights $w_\ell$ satisfying
$\sum_\ell w_\ell = 0$ and $\sum_\ell w_\ell c_\ell^j = 0$ for $1 \le j \le n$, then
$\prod_{k=1}^{\infty} \left(\prod_{\ell \in s} (k + c_\ell)^{w_\ell}\right)^{\binom{n+k-2}{n-1}}
= \prod_{\ell \in s} \Gamma_n(c_\ell + 1)^{-w_\ell}$. -/
theorem typeN_product_weighted {ι : Type*} {n : ℕ} (hn : 1 ≤ n)
    {s : Finset ι} {w : ι → ℤ} {c : ι → ℂ}
    (hc : ∀ l ∈ s, ∀ m : ℕ, c l ≠ -((m + 1 : ℕ) : ℂ))
    (hw0 : ∑ l ∈ s, w l = 0)
    (hsum : ∀ j ∈ Finset.Icc 1 n, ∑ l ∈ s, (w l : ℂ) * c l ^ j = 0) :
    HasProd
      (fun k : ℕ ↦ (∏ l ∈ s, ((k + 1 : ℂ) + c l) ^ w l) ^ Nat.choose (n + k - 1) (n - 1))
      (∏ l ∈ s, Complex.multGamma n (c l + 1) ^ (-w l)) := by
  have hw_ne (l : ι) (hl : l ∈ s) : Complex.invMultGammaWeierstrass n (c l) ≠ 0 := by
    rw [ne_eq, Complex.invMultGammaWeierstrass_eq_zero_iff hn]; push Not
    exact fun m ↦ by simpa using hc l hl m
  have hprod_all := hasProd_prod fun l hl ↦
    (hasProd_zpow₀ (Complex.hasProd_multGamma_weierstrass hn (hc l hl))
      (inv_ne_zero (hw_ne l hl)) (-w l)).congr_fun fun k ↦ by rw [inv_zpow, zpow_neg, inv_inv]
  have hterm (k : ℕ) : ∏ l ∈ s, Complex.multGammaFactor n k (c l) ^ w l =
      (∏ l ∈ s, ((k + 1 : ℂ) + c l) ^ w l) ^ Nat.choose (n + k - 1) (n - 1) := by
    have hk1 := nat_add_one_ne_zero k
    set e : ℕ := Nat.choose (n + k - 1) (n - 1)
    have hfac (l : ι) : Complex.multGammaFactor n k (c l) ^ w l =
        (((k + 1 : ℂ) + c l) ^ w l) ^ e * (((k : ℂ) + 1) ^ (-w l)) ^ e *
          Complex.exp ((w l : ℂ) * (-(e : ℂ) * ∑ j ∈ Finset.Icc 1 n,
            (-1 : ℂ) ^ (j - 1) * (c l / ((k : ℂ) + 1)) ^ j / (j : ℂ))) := by
      rw [Complex.multGammaFactor_of_pos hn, show n - 1 + k = n + k - 1 by omega]
      change (((1 + c l / ((k : ℂ) + 1)) ^ e) * Complex.exp (-(e : ℂ) * _)) ^ w l = _
      rw [mul_zpow, ← Complex.exp_int_mul, show 1 + c l / ((k : ℂ) + 1) =
        ((k + 1 : ℂ) + c l) * ((k : ℂ) + 1)⁻¹ by field_simp [hk1], ← zpow_natCast _ e,
        ← zpow_mul, mul_comm (e : ℤ), zpow_mul, zpow_natCast, mul_zpow, inv_zpow, ← zpow_neg,
        mul_pow]
    have hrew (l : ι) : -(e : ℂ) * ∑ j ∈ Finset.Icc 1 n,
        (-1 : ℂ) ^ (j - 1) * (c l / ((k : ℂ) + 1)) ^ j / (j : ℂ) = ∑ j ∈ Finset.Icc 1 n,
          (-(e : ℂ) * (-1 : ℂ) ^ (j - 1) / ((j : ℂ) * ((k : ℂ) + 1) ^ j)) * c l ^ j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [div_pow]; ring
    simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_pow, prod_zpow_const hk1,
      Finset.sum_neg_distrib, hw0, neg_zero, zpow_zero, one_pow, mul_one, ← Complex.exp_sum,
      hrew, sum_weighted_poly_zero hsum, Complex.exp_zero, mul_one]
  have hrhs : ∏ l ∈ s, (Complex.invMultGammaWeierstrass n (c l))⁻¹ ^ (-w l) =
      ∏ l ∈ s, Complex.multGamma n (c l + 1) ^ (-w l) := by
    let Q := Complex.multGammaPoly n
    have hQ : Q = ∑ j ∈ Finset.Icc 1 n, Polynomial.monomial j (Q.coeff j) := by
      conv_lhs => rw [Polynomial.as_sum_range' Q (n + 1)
        (Nat.lt_succ_of_le (Complex.multGammaPoly_natDegree_le n))]
      rw [Finset.sum_range_succ', Polynomial.coeff_zero_eq_eval_zero,
        Complex.multGammaPoly_eval_zero n, map_zero, add_zero, icc_one_eq_image_succ,
        Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ.inj h)]
    have hmG (l : ι) (hl : l ∈ s) : Complex.multGamma n (c l + 1) ^ (-w l) =
        Complex.exp (-((w l : ℂ) * ∑ j ∈ Finset.Icc 1 n, (Q.coeff j : ℂ) * c l ^ j)) *
          (Complex.invMultGammaWeierstrass n (c l))⁻¹ ^ (-w l) := by
      rw [Complex.multGamma_choi_weierstrass hn (hc l hl), mul_zpow, ← Complex.exp_int_mul]
      congr 2; simp only [Int.cast_neg, neg_mul, neg_inj]
      change (w l : ℂ) * (Polynomial.aeval (c l) Q : ℂ) = _; conv_lhs => rw [hQ]
      simp only [map_sum, Polynomial.aeval_monomial, Complex.coe_algebraMap, Finset.mul_sum]
    rw [Finset.prod_congr rfl hmG, Finset.prod_mul_distrib, ← Complex.exp_sum,
      Finset.sum_neg_distrib, sum_weighted_poly_zero hsum, neg_zero, Complex.exp_zero, one_mul]
  rw [hrhs] at hprod_all; exact hprod_all.congr_fun fun k ↦ (hterm k).symm

/-- Real specialization of `typeN_product_weighted`. -/
theorem typeN_product_weighted_real {ι : Type*} {n : ℕ} (hn : 1 ≤ n)
    {s : Finset ι} {w : ι → ℤ} {c : ι → ℝ}
    (hc : ∀ l ∈ s, ∀ m : ℕ, c l ≠ -((m + 1 : ℕ) : ℝ))
    (hw0 : ∑ l ∈ s, w l = 0)
    (hsum : ∀ j ∈ Finset.Icc 1 n, ∑ l ∈ s, (w l : ℝ) * c l ^ j = 0) :
    HasProd
      (fun k : ℕ ↦ (∏ l ∈ s, ((k + 1 : ℝ) + c l) ^ w l) ^ Nat.choose (n + k - 1) (n - 1))
      (∏ l ∈ s, Real.multGamma n (c l + 1) ^ (-w l)) := by
  refine hasProd_of_ofReal ?_
  convert typeN_product_weighted hn (ofReal_ne_neg_nat_add_one hc) hw0
    (fun j hj ↦ by exact_mod_cast hsum j hj) using 1
  · ext k; push_cast; rfl
  · push_cast; simp [Real.ofReal_multGamma]

/-- **Type-$N$ product** (Theorem `thm:typeN`, part (i), $k \ge 1$ shifted form): if $n \ge 1$,
$a_\ell, b_\ell \notin \mathbb{Z}_{< 0}$, and $\sum_\ell a_\ell^j = \sum_\ell b_\ell^j$ for
$1 \le j \le n$, then
$\prod_{k=1}^{\infty} \left(\frac{\prod_\ell (k + a_\ell)}{\prod_\ell (k + b_\ell)}
\right)^{\binom{n+k-2}{n-1}} =
\frac{\prod_\ell \Gamma_n(b_\ell + 1)}{\prod_\ell \Gamma_n(a_\ell + 1)}$. -/
theorem typeN_product {n : ℕ} (hn : 1 ≤ n) {i : ℕ} {a b : Fin i → ℂ}
    (ha : ∀ l (m : ℕ), a l ≠ -((m + 1 : ℕ) : ℂ))
    (hb : ∀ l (m : ℕ), b l ≠ -((m + 1 : ℕ) : ℂ))
    (hsum : ∀ j ∈ Finset.Icc 1 n, ∑ l, a l ^ j = ∑ l, b l ^ j) :
    HasProd
      (fun k : ℕ ↦ ((∏ l, ((k + 1 : ℂ) + a l)) / (∏ l, ((k + 1 : ℂ) + b l))) ^
        Nat.choose (n + k - 1) (n - 1))
      ((∏ l, Complex.multGamma n (b l + 1)) / (∏ l, Complex.multGamma n (a l + 1))) := by
  obtain ⟨hw0, hsumW⟩ := pair_slots_sum_zero a b hsum
  have hc : ∀ x ∈ (Finset.univ : Finset (Fin i)).disjSum Finset.univ, ∀ m : ℕ,
      Sum.elim a b x ≠ -((m + 1 : ℕ) : ℂ) :=
    fun x _ m ↦ by rcases x with l | l <;> [exact ha l m; exact hb l m]
  convert typeN_product_weighted hn hc hw0 hsumW using 1
  · ext k; rw [pair_slots_prod]
  · simp [Finset.prod_inv_distrib, div_eq_mul_inv, mul_comm]

/-- `tprod` form of `typeN_product`. -/
theorem typeN_product_tprod {n : ℕ} (hn : 1 ≤ n) {i : ℕ} {a b : Fin i → ℂ}
    (ha : ∀ l (m : ℕ), a l ≠ -((m + 1 : ℕ) : ℂ))
    (hb : ∀ l (m : ℕ), b l ≠ -((m + 1 : ℕ) : ℂ))
    (hsum : ∀ j ∈ Finset.Icc 1 n, ∑ l, a l ^ j = ∑ l, b l ^ j) :
    ∏' k : ℕ, ((∏ l, ((k + 1 : ℂ) + a l)) / (∏ l, ((k + 1 : ℂ) + b l))) ^
        Nat.choose (n + k - 1) (n - 1) =
      (∏ l, Complex.multGamma n (b l + 1)) / (∏ l, Complex.multGamma n (a l + 1)) :=
  (typeN_product hn ha hb hsum).tprod_eq

/-- Real specialization of `typeN_product`. -/
theorem typeN_product_real {n : ℕ} (hn : 1 ≤ n) {i : ℕ} {a b : Fin i → ℝ}
    (ha : ∀ l (m : ℕ), a l ≠ -((m + 1 : ℕ) : ℝ))
    (hb : ∀ l (m : ℕ), b l ≠ -((m + 1 : ℕ) : ℝ))
    (hsum : ∀ j ∈ Finset.Icc 1 n, ∑ l, a l ^ j = ∑ l, b l ^ j) :
    HasProd
      (fun k : ℕ ↦ ((∏ l, ((k + 1 : ℝ) + a l)) / (∏ l, ((k + 1 : ℝ) + b l))) ^
        Nat.choose (n + k - 1) (n - 1))
      ((∏ l, Real.multGamma n (b l + 1)) / (∏ l, Real.multGamma n (a l + 1))) := by
  refine hasProd_of_ofReal ?_
  convert typeN_product hn (ofReal_fin_ne_neg_nat_add_one ha) (ofReal_fin_ne_neg_nat_add_one hb)
    (fun j hj ↦ by exact_mod_cast hsum j hj) using 1
  · ext k; push_cast; rfl
  · push_cast; simp [Real.ofReal_multGamma]

/-- `tprod` form of `typeN_product_real`. -/
theorem typeN_product_real_tprod {n : ℕ} (hn : 1 ≤ n) {i : ℕ} {a b : Fin i → ℝ}
    (ha : ∀ l (m : ℕ), a l ≠ -((m + 1 : ℕ) : ℝ))
    (hb : ∀ l (m : ℕ), b l ≠ -((m + 1 : ℕ) : ℝ))
    (hsum : ∀ j ∈ Finset.Icc 1 n, ∑ l, a l ^ j = ∑ l, b l ^ j) :
    ∏' k : ℕ, ((∏ l, ((k + 1 : ℝ) + a l)) / (∏ l, ((k + 1 : ℝ) + b l))) ^
        Nat.choose (n + k - 1) (n - 1) =
      (∏ l, Real.multGamma n (b l + 1)) / (∏ l, Real.multGamma n (a l + 1)) :=
  (typeN_product_real hn ha hb hsum).tprod_eq

/-- **Shifted signed-multiplicity Type-$N$ product** ($k \ge 0$ form, Theorem `thm:typeN`(ii)
with Remark `rem:signed`): if $c_\ell \notin \mathbb{Z}_{\le 0}$ carry weights
$w_\ell \in \mathbb{Z}$ with $\sum_\ell w_\ell = 0$ and $\sum_\ell w_\ell c_\ell^j = 0$ for
$1 \le j \le n + 1$, then
$\prod_{k=0}^{\infty} \left(\prod_{\ell \in s} (k + c_\ell)^{w_\ell}\right)^{\binom{n+k}{n}}
= \prod_{\ell \in s} \Gamma_{n+1}(c_\ell)^{-w_\ell}$. -/
theorem typeN_product_shifted_weighted {ι : Type*} {n : ℕ}
    {s : Finset ι} {w : ι → ℤ} {c : ι → ℂ}
    (hc : ∀ l ∈ s, ∀ m : ℕ, c l ≠ -(m : ℂ))
    (hw0 : ∑ l ∈ s, w l = 0)
    (hsum : ∀ j ∈ Finset.Icc 1 (n + 1), ∑ l ∈ s, (w l : ℂ) * c l ^ j = 0) :
    HasProd
      (fun k : ℕ ↦ (∏ l ∈ s, ((k : ℂ) + c l) ^ w l) ^ Nat.choose (n + k) n)
      (∏ l ∈ s, Complex.multGamma (n + 1) (c l) ^ (-w l)) := by
  let c' : ι → ℂ := fun l ↦ c l - 1
  have hc' : ∀ l ∈ s, ∀ m : ℕ, c' l ≠ -((m + 1 : ℕ) : ℂ) := fun l hl m hm ↦
    hc l hl m (by push_cast at hm; dsimp only [c'] at hm; linear_combination hm)
  have hsum' : ∀ j ∈ Finset.Icc 1 (n + 1), ∑ l ∈ s, (w l : ℂ) * c' l ^ j = 0 := by
    intro j hj
    have hpow (l : ι) : (w l : ℂ) * c' l ^ j = ∑ t ∈ Finset.range (j + 1),
        (Nat.choose j t : ℂ) * (-1 : ℂ) ^ (j - t) * ((w l : ℂ) * c l ^ t) := by
      dsimp only [c']; rw [sub_eq_add_neg, add_pow, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ ↦ by ring
    simp_rw [hpow]; rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun t ht ↦ ?_
    rw [← Finset.mul_sum]
    rcases Nat.eq_zero_or_pos t with rfl | ht_pos
    · simp [← Int.cast_sum, hw0]
    · rw [hsum t (Finset.mem_Icc.mpr ⟨ht_pos, (Nat.lt_succ_iff.mp
        (Finset.mem_range.mp ht)).trans (Finset.mem_Icc.mp hj).2⟩), mul_zero]
  convert typeN_product_weighted (n := n + 1) (Nat.succ_pos n) hc' hw0 hsum' using 1
  · ext k; rw [show n + 1 + k - 1 = n + k by omega, Nat.add_sub_cancel]
    congr 1; exact Finset.prod_congr rfl fun l _ ↦ by
      dsimp only [c']; rw [show (k + 1 : ℂ) + (c l - 1) = (k : ℂ) + c l by ring]
  · exact Finset.prod_congr rfl fun l _ ↦ by dsimp only [c']; rw [sub_add_cancel]

/-- Real specialization of `typeN_product_shifted_weighted`. -/
theorem typeN_product_shifted_weighted_real {ι : Type*} {n : ℕ}
    {s : Finset ι} {w : ι → ℤ} {c : ι → ℝ}
    (hc : ∀ l ∈ s, ∀ m : ℕ, c l ≠ -(m : ℝ))
    (hw0 : ∑ l ∈ s, w l = 0)
    (hsum : ∀ j ∈ Finset.Icc 1 (n + 1), ∑ l ∈ s, (w l : ℝ) * c l ^ j = 0) :
    HasProd
      (fun k : ℕ ↦ (∏ l ∈ s, ((k : ℝ) + c l) ^ w l) ^ Nat.choose (n + k) n)
      (∏ l ∈ s, Real.multGamma (n + 1) (c l) ^ (-w l)) := by
  refine hasProd_of_ofReal ?_
  convert typeN_product_shifted_weighted (n := n) (ofReal_ne_neg_nat hc) hw0
    (fun j hj ↦ by exact_mod_cast hsum j hj) using 1
  · ext k; push_cast; rfl
  · push_cast; simp [Real.ofReal_multGamma]

/-- **Type-$N$ product** (Theorem `thm:typeN`, part (ii), $k \ge 0$ shifted form): for $n \ge 0$,
$a_\ell, b_\ell \notin \mathbb{Z}_{\le 0}$, and $\sum_\ell a_\ell^j = \sum_\ell b_\ell^j$ for
$1 \le j \le n + 1$,
$\prod_{k=0}^{\infty} \left(\frac{\prod_\ell (k + a_\ell)}{\prod_\ell (k + b_\ell)}
\right)^{\binom{n+k}{n}} =
\frac{\prod_\ell \Gamma_{n+1}(b_\ell)}{\prod_\ell \Gamma_{n+1}(a_\ell)}$. -/
theorem typeN_product_shifted {n : ℕ} {i : ℕ} {a b : Fin i → ℂ}
    (ha : ∀ l (m : ℕ), a l ≠ -(m : ℂ))
    (hb : ∀ l (m : ℕ), b l ≠ -(m : ℂ))
    (hsum : ∀ j ∈ Finset.Icc 1 (n + 1), ∑ l, a l ^ j = ∑ l, b l ^ j) :
    HasProd
      (fun k : ℕ ↦ ((∏ l, ((k : ℂ) + a l)) / (∏ l, ((k : ℂ) + b l))) ^ Nat.choose (n + k) n)
      ((∏ l, Complex.multGamma (n + 1) (b l)) / (∏ l, Complex.multGamma (n + 1) (a l))) := by
  obtain ⟨hw0, hsumW⟩ := pair_slots_sum_zero a b hsum
  have hc : ∀ x ∈ (Finset.univ : Finset (Fin i)).disjSum Finset.univ, ∀ m : ℕ,
      Sum.elim a b x ≠ -(m : ℂ) :=
    fun x _ m ↦ by rcases x with l | l <;> [exact ha l m; exact hb l m]
  convert typeN_product_shifted_weighted (n := n) hc hw0 hsumW using 1
  · ext k; congr 1; simp [Finset.prod_inv_distrib, div_eq_mul_inv]
  · simp [Finset.prod_inv_distrib, div_eq_mul_inv, mul_comm]

/-- `tprod` form of `typeN_product_shifted`. -/
theorem typeN_product_shifted_tprod {n : ℕ} {i : ℕ} {a b : Fin i → ℂ}
    (ha : ∀ l (m : ℕ), a l ≠ -(m : ℂ))
    (hb : ∀ l (m : ℕ), b l ≠ -(m : ℂ))
    (hsum : ∀ j ∈ Finset.Icc 1 (n + 1), ∑ l, a l ^ j = ∑ l, b l ^ j) :
    ∏' k : ℕ, ((∏ l, ((k : ℂ) + a l)) / (∏ l, ((k : ℂ) + b l))) ^ Nat.choose (n + k) n =
      (∏ l, Complex.multGamma (n + 1) (b l)) / (∏ l, Complex.multGamma (n + 1) (a l)) :=
  (typeN_product_shifted ha hb hsum).tprod_eq

/-- Real specialization of `typeN_product_shifted`. -/
theorem typeN_product_shifted_real {n : ℕ} {i : ℕ} {a b : Fin i → ℝ}
    (ha : ∀ l (m : ℕ), a l ≠ -(m : ℝ))
    (hb : ∀ l (m : ℕ), b l ≠ -(m : ℝ))
    (hsum : ∀ j ∈ Finset.Icc 1 (n + 1), ∑ l, a l ^ j = ∑ l, b l ^ j) :
    HasProd
      (fun k : ℕ ↦ ((∏ l, ((k : ℝ) + a l)) / (∏ l, ((k : ℝ) + b l))) ^ Nat.choose (n + k) n)
      ((∏ l, Real.multGamma (n + 1) (b l)) / (∏ l, Real.multGamma (n + 1) (a l))) := by
  refine hasProd_of_ofReal ?_
  convert typeN_product_shifted (ofReal_fin_ne_neg_nat ha) (ofReal_fin_ne_neg_nat hb)
    (fun j hj ↦ by exact_mod_cast hsum j hj) using 1
  · ext k; push_cast; rfl
  · push_cast; simp [Real.ofReal_multGamma]

/-- `tprod` form of `typeN_product_shifted_real`. -/
theorem typeN_product_shifted_real_tprod {n : ℕ} {i : ℕ} {a b : Fin i → ℝ}
    (ha : ∀ l (m : ℕ), a l ≠ -(m : ℝ))
    (hb : ∀ l (m : ℕ), b l ≠ -(m : ℝ))
    (hsum : ∀ j ∈ Finset.Icc 1 (n + 1), ∑ l, a l ^ j = ∑ l, b l ^ j) :
    ∏' k : ℕ, ((∏ l, ((k : ℝ) + a l)) / (∏ l, ((k : ℝ) + b l))) ^ Nat.choose (n + k) n =
      (∏ l, Real.multGamma (n + 1) (b l)) / (∏ l, Real.multGamma (n + 1) (a l)) :=
  (typeN_product_shifted_real ha hb hsum).tprod_eq

/-! ### Binomial power-sum criteria and Type-$N$ analogue finder -/

private lemma alt_sum_choose_pascal {R : Type*} [CommRing R] (n : ℕ) (f : ℕ → R) :
    ∑ r ∈ Finset.range (n + 2), (-1 : R) ^ r * (Nat.choose (n + 1) r : R) * f r =
      ∑ r ∈ Finset.range (n + 1), (-1 : R) ^ r * (Nat.choose n r : R) * (f r - f (r + 1)) := by
  rw [Finset.sum_range_succ', pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, one_mul]
  have hsplit (r : ℕ) : (-1 : R) ^ (r + 1) * (Nat.choose (n + 1) (r + 1) : R) * f (r + 1) =
      (-1 : R) ^ (r + 1) * (Nat.choose n (r + 1) : R) * f (r + 1) -
        (-1 : R) ^ r * (Nat.choose n r : R) * f (r + 1) := by
    rw [Nat.choose_succ_succ, add_comm (Nat.choose n r), Nat.cast_add, pow_succ]; ring
  have h0 := (Finset.sum_range_succ'
    (fun r ↦ (-1 : R) ^ r * (Nat.choose n r : R) * f r) (n + 1)).symm
  simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one] at h0
  simp_rw [hsplit, Finset.sum_sub_distrib]; rw [sub_add_eq_add_sub, h0, Finset.sum_range_succ,
    Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n), Nat.cast_zero, mul_zero, zero_mul, add_zero,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun r _ ↦ by ring

private lemma alt_sum_choose_add_pow_eq_zero {R : Type*} [CommRing R] :
    ∀ n : ℕ, ∀ d < n, ∀ x : R,
      ∑ r ∈ Finset.range (n + 1), (-1 : R) ^ r * (Nat.choose n r : R) * (x + r) ^ d = 0
  | 0, d, hd, _ => False.elim (Nat.not_lt_zero d hd)
  | n + 1, d, hd, x => by
    rw [alt_sum_choose_pascal]
    have hdiff (r : ℕ) : (x + (r : R)) ^ d - (x + ((r + 1 : ℕ) : R)) ^ d =
        -∑ t ∈ Finset.range d, (Nat.choose d t : R) * (x + (r : R)) ^ t := by
      conv_lhs =>
        rhs; rw [show x + ((r + 1 : ℕ) : R) = (x + (r : R)) + 1 by push_cast; ring, add_pow,
          Finset.sum_range_succ, Nat.choose_self, Nat.cast_one]
      simp only [one_pow, mul_one]; rw [sub_add_eq_sub_sub, sub_right_comm, sub_self, zero_sub]
      congr 1; exact Finset.sum_congr rfl fun t _ ↦ mul_comm _ _
    simp_rw [hdiff, mul_neg, Finset.sum_neg_distrib, neg_eq_zero, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun t ht ↦ ?_
    have htd : t < n := Nat.lt_of_lt_of_le (Finset.mem_range.mp ht) (Nat.lt_succ_iff.mp hd)
    rw [Finset.sum_congr rfl fun r _ ↦ mul_left_comm _ (Nat.choose d t : R) _,
      ← Finset.mul_sum, alt_sum_choose_add_pow_eq_zero n t htd x, mul_zero]

/-- **Binomial power-sum criterion** (Lemma `lem:pte`): if
$\sum_{\ell} a_\ell = \sum_{\ell} b_\ell$, then for every $m \in \{1, \dots, n + 1\}$,
$\sum_{r=0}^n \binom{n}{r} (-1)^r \sum_\ell (a_\ell + r)^m =
\sum_{r=0}^n \binom{n}{r} (-1)^r \sum_\ell (b_\ell + r)^m$. -/
theorem binomial_power_sum_criterion {R : Type*} [CommRing R] {n i : ℕ} {a b : Fin i → R}
    (hsum : ∑ l, a l = ∑ l, b l) {m : ℕ} (hm : m ∈ Finset.Icc 1 (n + 1)) :
    ∑ r ∈ Finset.range (n + 1),
        (-1 : R) ^ r * (Nat.choose n r : R) * ∑ l, (a l + (r : R)) ^ m =
      ∑ r ∈ Finset.range (n + 1),
        (-1 : R) ^ r * (Nat.choose n r : R) * ∑ l, (b l + (r : R)) ^ m := by
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  have hdiff (r : ℕ) : (-1 : R) ^ r * (Nat.choose n r : R) * ∑ l, (a l + (r : R)) ^ m -
        (-1 : R) ^ r * (Nat.choose n r : R) * ∑ l, (b l + (r : R)) ^ m =
      ∑ t ∈ Finset.range (m + 1),
        (Nat.choose m t : R) * (∑ l, a l ^ (m - t) - ∑ l, b l ^ (m - t)) *
          ((-1 : R) ^ r * (Nat.choose n r : R) * (r : R) ^ t) := by
    have hpow (l : Fin i) : (a l + (r : R)) ^ m - (b l + (r : R)) ^ m =
        ∑ t ∈ Finset.range (m + 1), (Nat.choose m t : R) * (a l ^ (m - t) - b l ^ (m - t)) *
          (r : R) ^ t := by
      rw [add_comm (a l), add_comm (b l), add_pow, add_pow, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun t _ ↦ by ring
    rw [← mul_sub, ← Finset.sum_sub_distrib]; simp_rw [hpow]; rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  simp_rw [hdiff]; rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun t ht ↦ ?_
  rw [← Finset.mul_sum]
  have htm : t ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  obtain ⟨hm1, hmn⟩ := Finset.mem_Icc.mp hm
  rcases eq_or_ne t m with rfl | htm_ne; · simp
  rcases eq_or_ne t (m - 1) with rfl | htm1; · simp [Nat.sub_sub_self hm1, hsum]
  have h0 := alt_sum_choose_add_pow_eq_zero n t (by omega) (0 : R)
  simp only [zero_add] at h0; rw [h0, mul_zero]

/-- Telescoping multiple-gamma identity for $\Gamma(z)$: for $n \ge 1$ and
$z \notin \mathbb{Z}_{\le 0}$,
$\Gamma(z) = \prod_{r=0}^{n-1} \Gamma_n(z + r)^{(-1)^r \binom{n-1}{r}}$. -/
theorem gamma_eq_prod_multGamma {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : ∀ m : ℕ, z ≠ -(m : ℂ)) :
    Complex.Gamma z = ∏ r ∈ Finset.range n,
      Complex.multGamma n (z + r) ^ ((-1 : ℤ) ^ r * (Nat.choose (n - 1) r : ℤ)) := by
  induction n, hn using Nat.le_induction with
  | base => simp [Complex.multGamma_one_eq_Gamma]
  | succ n hn ih =>
    have hzr (r : ℕ) : ∀ m : ℕ, z + (r : ℂ) ≠ -(m : ℂ) :=
      fun m hm ↦ hz (m + r) (by push_cast; linear_combination hm)
    have hne (r : ℕ) := Complex.multGamma_ne_zero (n := n + 1) (hzr r)
    have hstep (r : ℕ) : Complex.multGamma n (z + r) =
        Complex.multGamma (n + 1) (z + r) * (Complex.multGamma (n + 1) (z + (r + 1 : ℕ)))⁻¹ := by
      rw [show z + ((r + 1 : ℕ) : ℂ) = z + (r : ℂ) + 1 by push_cast; ring,
        Complex.multGamma_succ_add_one hn (hzr r)]
      field_simp [Complex.multGamma_ne_zero (n := n) (hzr r), hne r]
    rw [ih, Nat.add_sub_cancel]; simp_rw [hstep]
    exact prod_pascal_telescope hn (fun r ↦ Complex.multGamma (n + 1) (z + r)) hne

/-- Real specialization of `gamma_eq_prod_multGamma` for $x > 0$. -/
theorem gamma_eq_prod_multGamma_real {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    Real.Gamma x = ∏ r ∈ Finset.range n,
      Real.multGamma n (x + r) ^ ((-1 : ℤ) ^ r * (Nat.choose (n - 1) r : ℤ)) := by
  have hxC : ∀ m : ℕ, (x : ℂ) ≠ -(m : ℂ) := fun m hm ↦ by
    have hre := congrArg Complex.re hm; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hC := gamma_eq_prod_multGamma hn hxC
  exact Complex.ofReal_injective (by simpa [Complex.Gamma_ofReal, Real.ofReal_multGamma] using hC)

private lemma analogue_slots_sum_zero {R : Type*} [CommRing R] {n i : ℕ} (hn : 1 ≤ n)
    (a b : Fin i → R) (hsum : ∑ l, a l = ∑ l, b l) :
    (∑ x ∈ (Finset.univ : Finset (LiftIdx i n)), liftWt n x = 0) ∧
      (∀ j ∈ Finset.Icc 1 n, ∑ x ∈ (Finset.univ : Finset (LiftIdx i n)),
        (liftWt n x : R) * liftSlot a b x ^ j = 0) := by
  refine ⟨by simp [liftWt, Fintype.sum_sum_type], fun j hj ↦ ?_⟩
  rcases Finset.mem_Icc.mp hj with ⟨h1, h2⟩
  have hpte := binomial_power_sum_criterion (n := n - 1) hsum (Finset.mem_Icc.mpr ⟨h1, by omega⟩)
  rw [show n - 1 + 1 = n by omega] at hpte
  have hsplit (f : Fin i → R) :
      ∑ p : Fin i × Fin n, ((-1 : R) ^ p.2.1 * (Nat.choose (n - 1) p.2.1 : R)) *
          (f p.1 + (p.2.1 : R)) ^ j = ∑ r ∈ Finset.range n,
          (-1 : R) ^ r * (Nat.choose (n - 1) r : R) * ∑ l, (f l + (r : R)) ^ j := by
    rw [Fintype.sum_prod_type_right]; dsimp only
    rw [Fin.sum_univ_eq_sum_range (fun r ↦ ∑ x : Fin i,
      ((-1 : R) ^ r * (Nat.choose (n - 1) r : R)) * (f x + (r : R)) ^ j)]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [← Finset.mul_sum]
  change (∑ x : LiftIdx i n, (liftWt n x : R) * liftSlot a b x ^ j) = 0
  simp only [Fintype.sum_sum_type, liftWt, liftSlot, Sum.elim_inl, Sum.elim_inr,
    Int.cast_neg, neg_mul, Finset.sum_neg_distrib, ← sub_eq_add_neg]
  push_cast; rw [hsplit, hsplit, hpte, sub_self]

private lemma analogue_slots_prod {R : Type*} [Field R] {n i : ℕ} (a b : Fin i → R) (k : ℕ) :
    ∏ x ∈ (Finset.univ : Finset (LiftIdx i n)), ((k + 1 : R) + liftSlot a b x) ^ liftWt n x =
      ∏ r ∈ Finset.range n,
        ((∏ l, ((k + 1 : R) + a l + (r : R))) / (∏ l, ((k + 1 : R) + b l + (r : R)))) ^
          ((-1 : ℤ) ^ r * (Nat.choose (n - 1) r : ℤ)) := by
  have hp (f : Fin i → R) :
      ∏ p : Fin i × Fin n, ((k + 1 : R) + (f p.1 + (p.2.1 : R))) ^
          ((-1 : ℤ) ^ p.2.1 * (Nat.choose (n - 1) p.2.1 : ℤ)) = ∏ r ∈ Finset.range n,
          (∏ l, ((k + 1 : R) + f l + (r : R))) ^ ((-1 : ℤ) ^ r * (Nat.choose (n - 1) r : ℤ)) := by
    rw [Fintype.prod_prod_type_right]; dsimp only
    rw [Fin.prod_univ_eq_prod_range (fun r ↦ ∏ x : Fin i, ((k + 1 : R) + (f x + (r : R))) ^
      ((-1 : ℤ) ^ r * (Nat.choose (n - 1) r : ℤ)))]
    exact Finset.prod_congr rfl fun r _ ↦ by
      rw [Finset.prod_zpow]; congr 1; exact Finset.prod_congr rfl fun _ _ ↦ by ring
  change (∏ x : LiftIdx i n, ((k + 1 : R) + liftSlot a b x) ^ liftWt n x) = _
  simp only [Fintype.prod_sum_type, liftWt, liftSlot, Sum.elim_inl, Sum.elim_inr, zpow_neg,
    Finset.prod_inv_distrib, hp, ← div_eq_mul_inv, ← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun r _ ↦ by rw [← div_zpow, ← Finset.prod_div_distrib]

/-- **Type-$N$ analogue finder** (Theorem `thm:analogue-finder`): every Type-1 product with
$a_\ell, b_\ell \notin \mathbb{Z}_{< 0}$ and $\sum_\ell a_\ell = \sum_\ell b_\ell$ lifts to a
Type-$n$ product for every $n \ge 1$ with the same Gamma-ratio limit. -/
theorem typeN_analogue_finder {n : ℕ} (hn : 1 ≤ n) {i : ℕ} {a b : Fin i → ℂ}
    (ha : ∀ l (m : ℕ), a l ≠ -((m + 1 : ℕ) : ℂ))
    (hb : ∀ l (m : ℕ), b l ≠ -((m + 1 : ℕ) : ℂ))
    (hsum : ∑ l, a l = ∑ l, b l) :
    HasProd
      (fun k : ℕ ↦
        (∏ r ∈ Finset.range n,
          ((∏ l, ((k + 1 : ℂ) + a l + (r : ℂ))) / (∏ l, ((k + 1 : ℂ) + b l + (r : ℂ)))) ^
            ((-1 : ℤ) ^ r * (Nat.choose (n - 1) r : ℤ))) ^
          Nat.choose (n + k - 1) (n - 1))
      ((∏ l, Complex.Gamma (b l + 1)) / (∏ l, Complex.Gamma (a l + 1))) := by
  have hc : ∀ x ∈ (Finset.univ : Finset (LiftIdx i n)), ∀ m : ℕ,
      liftSlot a b x ≠ -((m + 1 : ℕ) : ℂ) := fun x _ m hm ↦ by
    rcases x with ⟨l, r⟩ | ⟨l, r⟩
    · exact ha l (m + r.1) (by dsimp [liftSlot] at hm; push_cast at hm ⊢; linear_combination hm)
    · exact hb l (m + r.1) (by dsimp [liftSlot] at hm; push_cast at hm ⊢; linear_combination hm)
  obtain ⟨hw0, hsumW⟩ := analogue_slots_sum_zero hn a b hsum
  have h := typeN_product_weighted hn hc hw0 hsumW
  have hrhs : ∏ x ∈ (Finset.univ : Finset (LiftIdx i n)),
        Complex.multGamma n (liftSlot a b x + 1) ^ (-liftWt n x) =
      (∏ l, Complex.Gamma (b l + 1)) / (∏ l, Complex.Gamma (a l + 1)) := by
    have hgam (f : Fin i → ℂ) (hf : ∀ l (m : ℕ), f l ≠ -((m + 1 : ℕ) : ℂ)) :
        ∏ p : Fin i × Fin n, Complex.multGamma n (f p.1 + (p.2.1 : ℂ) + 1) ^
            ((-1 : ℤ) ^ p.2.1 * (Nat.choose (n - 1) p.2.1 : ℤ)) =
          ∏ l, Complex.Gamma (f l + 1) := by
      rw [Fintype.prod_prod_type]; refine Finset.prod_congr rfl fun l _ ↦ ?_
      rw [Fin.prod_univ_eq_prod_range (fun r ↦ Complex.multGamma n (f l + (r : ℂ) + 1) ^
          ((-1 : ℤ) ^ r * (Nat.choose (n - 1) r : ℤ))),
        gamma_eq_prod_multGamma hn (fun m hm ↦ hf l m (by push_cast; linear_combination hm))]
      exact Finset.prod_congr rfl fun r _ ↦ by congr 2; ring
    change (∏ x : LiftIdx i n, Complex.multGamma n (liftSlot a b x + 1) ^ (-liftWt n x)) = _
    simp only [Fintype.prod_sum_type, liftWt, liftSlot, Sum.elim_inl, Sum.elim_inr, neg_neg]
    simp only [zpow_neg, Finset.prod_inv_distrib]
    rw [hgam a ha, hgam b hb, mul_comm, ← div_eq_mul_inv]
  rw [hrhs] at h; exact h.congr_fun fun k ↦ by rw [analogue_slots_prod]

/-- `tprod` form of `typeN_analogue_finder`. -/
theorem typeN_analogue_finder_tprod {n : ℕ} (hn : 1 ≤ n) {i : ℕ} {a b : Fin i → ℂ}
    (ha : ∀ l (m : ℕ), a l ≠ -((m + 1 : ℕ) : ℂ))
    (hb : ∀ l (m : ℕ), b l ≠ -((m + 1 : ℕ) : ℂ))
    (hsum : ∑ l, a l = ∑ l, b l) :
    ∏' k : ℕ,
        (∏ r ∈ Finset.range n,
          ((∏ l, ((k + 1 : ℂ) + a l + (r : ℂ))) / (∏ l, ((k + 1 : ℂ) + b l + (r : ℂ)))) ^
            ((-1 : ℤ) ^ r * (Nat.choose (n - 1) r : ℤ))) ^
          Nat.choose (n + k - 1) (n - 1) =
      (∏ l, Complex.Gamma (b l + 1)) / (∏ l, Complex.Gamma (a l + 1)) :=
  (typeN_analogue_finder hn ha hb hsum).tprod_eq

/-- Equality between the lifted Type-$n$ infinite product and the original Type-1 product. -/
theorem typeN_analogue_finder_eq_type1 {n : ℕ} (hn : 1 ≤ n) {i : ℕ} {a b : Fin i → ℂ}
    (ha : ∀ l (m : ℕ), a l ≠ -((m + 1 : ℕ) : ℂ))
    (hb : ∀ l (m : ℕ), b l ≠ -((m + 1 : ℕ) : ℂ))
    (hsum : ∑ l, a l = ∑ l, b l) :
    ∏' k : ℕ,
        (∏ r ∈ Finset.range n,
          ((∏ l, ((k + 1 : ℂ) + a l + (r : ℂ))) / (∏ l, ((k + 1 : ℂ) + b l + (r : ℂ)))) ^
            ((-1 : ℤ) ^ r * (Nat.choose (n - 1) r : ℤ))) ^
          Nat.choose (n + k - 1) (n - 1) =
      ∏' k : ℕ, (∏ l, ((k + 1 : ℂ) + a l)) / (∏ l, ((k + 1 : ℂ) + b l)) := by
  rw [typeN_analogue_finder_tprod hn ha hb hsum, type1_product_alt_tprod ha hb hsum]

/-- Real specialization of `typeN_analogue_finder`. -/
theorem typeN_analogue_finder_real {n : ℕ} (hn : 1 ≤ n) {i : ℕ} {a b : Fin i → ℝ}
    (ha : ∀ l (m : ℕ), a l ≠ -((m + 1 : ℕ) : ℝ))
    (hb : ∀ l (m : ℕ), b l ≠ -((m + 1 : ℕ) : ℝ))
    (hsum : ∑ l, a l = ∑ l, b l) :
    HasProd
      (fun k : ℕ ↦
        (∏ r ∈ Finset.range n,
          ((∏ l, ((k + 1 : ℝ) + a l + (r : ℝ))) / (∏ l, ((k + 1 : ℝ) + b l + (r : ℝ)))) ^
            ((-1 : ℤ) ^ r * (Nat.choose (n - 1) r : ℤ))) ^
          Nat.choose (n + k - 1) (n - 1))
      ((∏ l, Real.Gamma (b l + 1)) / (∏ l, Real.Gamma (a l + 1))) := by
  refine hasProd_of_ofReal ?_
  convert typeN_analogue_finder hn (ofReal_fin_ne_neg_nat_add_one ha)
    (ofReal_fin_ne_neg_nat_add_one hb) (by exact_mod_cast hsum) using 1
  · ext k; push_cast; rfl
  · push_cast; simp [← Complex.Gamma_ofReal]

/-- `tprod` form of `typeN_analogue_finder_real`. -/
theorem typeN_analogue_finder_real_tprod {n : ℕ} (hn : 1 ≤ n) {i : ℕ} {a b : Fin i → ℝ}
    (ha : ∀ l (m : ℕ), a l ≠ -((m + 1 : ℕ) : ℝ))
    (hb : ∀ l (m : ℕ), b l ≠ -((m + 1 : ℕ) : ℝ))
    (hsum : ∑ l, a l = ∑ l, b l) :
    ∏' k : ℕ,
        (∏ r ∈ Finset.range n,
          ((∏ l, ((k + 1 : ℝ) + a l + (r : ℝ))) / (∏ l, ((k + 1 : ℝ) + b l + (r : ℝ)))) ^
            ((-1 : ℤ) ^ r * (Nat.choose (n - 1) r : ℤ))) ^
          Nat.choose (n + k - 1) (n - 1) =
      (∏ l, Real.Gamma (b l + 1)) / (∏ l, Real.Gamma (a l + 1)) :=
  (typeN_analogue_finder_real hn ha hb hsum).tprod_eq

/-- Equality between the lifted real Type-$n$ infinite product and the original Type-1 product. -/
theorem typeN_analogue_finder_real_eq_type1 {n : ℕ} (hn : 1 ≤ n) {i : ℕ} {a b : Fin i → ℝ}
    (ha : ∀ l (m : ℕ), a l ≠ -((m + 1 : ℕ) : ℝ))
    (hb : ∀ l (m : ℕ), b l ≠ -((m + 1 : ℕ) : ℝ))
    (hsum : ∑ l, a l = ∑ l, b l) :
    ∏' k : ℕ,
        (∏ r ∈ Finset.range n,
          ((∏ l, ((k + 1 : ℝ) + a l + (r : ℝ))) / (∏ l, ((k + 1 : ℝ) + b l + (r : ℝ)))) ^
            ((-1 : ℤ) ^ r * (Nat.choose (n - 1) r : ℤ))) ^
          Nat.choose (n + k - 1) (n - 1) =
      ∏' k : ℕ, (∏ l, ((k + 1 : ℝ) + a l)) / (∏ l, ((k + 1 : ℝ) + b l)) := by
  rw [typeN_analogue_finder_real_tprod hn ha hb hsum, type1_product_alt_real_tprod ha hb hsum]

/-! ### Wallis at every level (`ex:typeN-wallis`) -/

/-- The level-$n$ Wallis block $W_n(k)$ from Example `ex:typeN-wallis` and
Theorem `thm:pi-powers`. -/
noncomputable def wallisBlock (n k : ℕ) : ℝ :=
  ∏ r ∈ Finset.range n,
    ((2 * (k : ℝ) + 2 * (r : ℝ)) ^ 2 /
      ((2 * (k : ℝ) + 2 * (r : ℝ) - 1) * (2 * (k : ℝ) + 2 * (r : ℝ) + 1))) ^
      ((-1 : ℤ) ^ r * (Nat.choose (n - 1) r : ℤ))

/-- Definitional unfolding of `wallisBlock`. -/
theorem wallisBlock_def :
    wallisBlock = fun n k : ℕ ↦ ∏ r ∈ Finset.range n,
      ((2 * (k : ℝ) + 2 * (r : ℝ)) ^ 2 /
        ((2 * (k : ℝ) + 2 * (r : ℝ) - 1) * (2 * (k : ℝ) + 2 * (r : ℝ) + 1))) ^
        ((-1 : ℤ) ^ r * (Nat.choose (n - 1) r : ℤ)) := by rfl

/-- Pointwise evaluation of `wallisBlock`. -/
@[simp]
theorem wallisBlock_apply (n k : ℕ) :
    wallisBlock n k = ∏ r ∈ Finset.range n,
      ((2 * (k : ℝ) + 2 * (r : ℝ)) ^ 2 /
        ((2 * (k : ℝ) + 2 * (r : ℝ) - 1) * (2 * (k : ℝ) + 2 * (r : ℝ) + 1))) ^
        ((-1 : ℤ) ^ r * (Nat.choose (n - 1) r : ℤ)) := by rfl

/-- Strict positivity of `wallisBlock n (k + 1)` for all $n, k \in \mathbb{N}$. -/
theorem wallisBlock_pos (n k : ℕ) : 0 < wallisBlock n (k + 1) := by
  rw [wallisBlock_apply]
  refine Finset.prod_pos fun r _ ↦ zpow_pos (div_pos (pow_pos (by positivity) 2)
    (mul_pos (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) r])
      (by positivity))) _

/-- **Wallis product at every level** (Example `ex:typeN-wallis`): for every $n \ge 1$,
$\prod_{k=1}^{\infty} W_n(k)^{\binom{n+k-2}{n-1}} = \frac{\pi}{2}$. -/
theorem wallis_typeN_product {n : ℕ} (hn : 1 ≤ n) :
    HasProd (fun k : ℕ ↦ wallisBlock n (k + 1) ^ Nat.choose (n + k - 1) (n - 1))
      (Real.pi / 2) := by
  let a : Fin 2 → ℝ := ![0, 0]
  let b : Fin 2 → ℝ := ![-1 / 2, 1 / 2]
  have ha (l : Fin 2) := ne_neg_nat_add_one_of_neg_one_lt (a l) (by fin_cases l <;> norm_num [a])
  have hb (l : Fin 2) := ne_neg_nat_add_one_of_neg_one_lt (b l) (by fin_cases l <;> norm_num [b])
  have h := typeN_analogue_finder_real hn ha hb
    (by simp only [Fin.sum_univ_two, a, b, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num)
  have hrhs : (∏ l : Fin 2, Real.Gamma (b l + 1)) / (∏ l : Fin 2, Real.Gamma (a l + 1)) =
      Real.pi / 2 := by
    simp only [Fin.prod_univ_two, a, b, Matrix.cons_val_zero, Matrix.cons_val_one, zero_add,
      Real.Gamma_one, mul_one, div_one]
    rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, show (1 / 2 : ℝ) + 1 = 1 / 2 + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq, mul_left_comm,
      Real.mul_self_sqrt Real.pi_pos.le]; ring
  rw [hrhs] at h; refine h.congr_fun fun k ↦ ?_
  congr 1; rw [wallisBlock_apply]; refine Finset.prod_congr rfl fun r _ ↦ ?_; congr 1
  simp only [Fin.prod_univ_two, a, b, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero]
  push_cast; field_simp; ring

/-- `tprod` form of `wallis_typeN_product`. -/
theorem wallis_typeN_product_tprod {n : ℕ} (hn : 1 ≤ n) :
    ∏' k : ℕ, wallisBlock n (k + 1) ^ Nat.choose (n + k - 1) (n - 1) = Real.pi / 2 :=
  (wallis_typeN_product hn).tprod_eq

private lemma wallisBlock_three (k : ℕ) :
    wallisBlock 3 (k + 1) =
      ((2 * (k + 1 : ℝ)) ^ 2 * (2 * (k + 1 : ℝ) + 1) * (2 * (k + 1 : ℝ) + 3) *
        (2 * (k + 1 : ℝ) + 4) ^ 2) /
        ((2 * (k + 1 : ℝ) - 1) * (2 * (k + 1 : ℝ) + 2) ^ 4 * (2 * (k + 1 : ℝ) + 5)) := by
  rw [wallisBlock_apply, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one]
  rw [show (-1 : ℤ) ^ 0 * (Nat.choose (3 - 1) 0 : ℤ) = 1 by decide,
    show (-1 : ℤ) ^ 1 * (Nat.choose (3 - 1) 1 : ℤ) = -2 by decide,
    show (-1 : ℤ) ^ 2 * (Nat.choose (3 - 1) 2 : ℤ) = 1 by decide,
    zpow_one, zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, div_pow, inv_div]
  push_cast; simp only [mul_zero, add_zero]
  rw [show 2 * ((k : ℝ) + 1) - 1 = 2 * (k : ℝ) + 1 by ring,
    show 2 * ((k : ℝ) + 1) + 2 * 1 - 1 = 2 * (k : ℝ) + 3 by ring,
    show 2 * ((k : ℝ) + 1) + 2 * 2 - 1 = 2 * (k : ℝ) + 5 by ring]; field_simp; ring

/-- Level-$1$ Wallis product recovered from `wallis_typeN_product`. -/
theorem wallis_typeN_one :
    HasProd (fun k : ℕ ↦
      (2 * (k + 1 : ℝ)) ^ 2 / ((2 * (k + 1 : ℝ) - 1) * (2 * (k + 1 : ℝ) + 1)))
      (Real.pi / 2) :=
  (wallis_typeN_product (n := 1) le_rfl).congr_fun fun k ↦ by simp [wallisBlock_apply]

/-- Level-$2$ Wallis product recovered from `wallis_typeN_product`. -/
theorem wallis_typeN_two :
    HasProd (fun k : ℕ ↦
      (((2 * (k + 1 : ℝ)) ^ 2 * (2 * (k + 1 : ℝ) + 3)) /
        ((2 * (k + 1 : ℝ) - 1) * (2 * (k + 1 : ℝ) + 2) ^ 2)) ^ (k + 1))
      (Real.pi / 2) := by
  refine (wallis_typeN_product (n := 2) (by omega)).congr_fun fun k ↦ ?_
  rw [wallisBlock_apply, show (2 : ℕ) + k - 1 = k + 1 by omega, show (2 : ℕ) - 1 = 1 by rfl,
    Nat.choose_one_right, Finset.prod_range_succ, Finset.prod_range_one]
  congr 1; norm_num [zpow_neg_one]; field_simp; ring

/-- Level-$3$ Wallis product recovered from `wallis_typeN_product`. -/
theorem wallis_typeN_three :
    HasProd (fun k : ℕ ↦
      (((2 * (k + 1 : ℝ)) ^ 2 * (2 * (k + 1 : ℝ) + 1) * (2 * (k + 1 : ℝ) + 3) *
          (2 * (k + 1 : ℝ) + 4) ^ 2) /
        ((2 * (k + 1 : ℝ) - 1) * (2 * (k + 1 : ℝ) + 2) ^ 4 * (2 * (k + 1 : ℝ) + 5))) ^
        ((k + 1) * (k + 2) / 2))
      (Real.pi / 2) := by
  refine (wallis_typeN_product (n := 3) (by omega)).congr_fun fun k ↦ ?_
  rw [show Nat.choose (3 + k - 1) (3 - 1) = (k + 1) * (k + 2) / 2 by
    rw [show 3 + k - 1 = k + 2 by omega, show (3 : ℕ) - 1 = 2 by rfl, Nat.choose_two_right,
      show k + 2 - 1 = k + 1 by omega, mul_comm], wallisBlock_three]

/-! ### Section 5: Polynomial exponents by design -/

/-- The level-$3$ Wallis block $W(k)$ from Example `ex:same-block`. -/
noncomputable def sameBlockW (k : ℕ) : ℝ :=
  ((2 * (k : ℝ)) ^ 2 * (2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 3) * (2 * (k : ℝ) + 4) ^ 2) /
    ((2 * (k : ℝ) - 1) * (2 * (k : ℝ) + 2) ^ 4 * (2 * (k : ℝ) + 5))

/-- Definitional unfolding of `sameBlockW`. -/
theorem sameBlockW_def :
    sameBlockW = fun k : ℕ ↦
      ((2 * (k : ℝ)) ^ 2 * (2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 3) * (2 * (k : ℝ) + 4) ^ 2) /
        ((2 * (k : ℝ) - 1) * (2 * (k : ℝ) + 2) ^ 4 * (2 * (k : ℝ) + 5)) := by rfl

/-- Pointwise evaluation of `sameBlockW`. -/
@[simp]
theorem sameBlockW_apply (k : ℕ) :
    sameBlockW k =
      ((2 * (k : ℝ)) ^ 2 * (2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 3) * (2 * (k : ℝ) + 4) ^ 2) /
        ((2 * (k : ℝ) - 1) * (2 * (k : ℝ) + 2) ^ 4 * (2 * (k : ℝ) + 5)) := by rfl

/-- Identification `sameBlockW (k + 1) = wallisBlock 3 (k + 1)`. -/
theorem sameBlockW_eq_wallisBlock (k : ℕ) :
    sameBlockW (k + 1) = wallisBlock 3 (k + 1) := by
  rw [sameBlockW_apply, wallisBlock_three]; push_cast; rfl

private lemma sameBlockW_pos (k : ℕ) : 0 < sameBlockW (k + 1) := by
  rw [sameBlockW_eq_wallisBlock]; exact wallisBlock_pos 3 k

private noncomputable def sameBlockA : Fin 6 → ℝ := ![0, 0, 1 / 2, 3 / 2, 2, 2]
private noncomputable def sameBlockB : Fin 6 → ℝ := ![-1 / 2, 1, 1, 1, 1, 5 / 2]

private lemma same_block_slots_ok :
    (∀ l (m : ℕ), sameBlockA l ≠ -((m + 1 : ℕ) : ℝ)) ∧
    (∀ l (m : ℕ), sameBlockB l ≠ -((m + 1 : ℕ) : ℝ)) ∧
    (∀ j ∈ Finset.Icc 1 3, ∑ l, sameBlockA l ^ j = ∑ l, sameBlockB l ^ j) := by
  refine ⟨fun l ↦ ne_neg_nat_add_one_of_neg_one_lt (sameBlockA l)
      (by fin_cases l <;> dsimp [sameBlockA] <;> norm_num),
    fun l ↦ ne_neg_nat_add_one_of_neg_one_lt (sameBlockB l)
      (by fin_cases l <;> dsimp [sameBlockB] <;> norm_num),
    fun j hj ↦ ?_⟩
  rcases Finset.mem_Icc.mp hj with ⟨h1, h2⟩
  interval_cases j <;> simp [Fin.sum_univ_six, sameBlockA, sameBlockB] <;> norm_num

private lemma same_block_slots_term (k : ℕ) :
    (∏ l, ((k + 1 : ℝ) + sameBlockA l)) / (∏ l, ((k + 1 : ℝ) + sameBlockB l)) =
      sameBlockW (k + 1) := by
  rw [sameBlockW_apply]
  simp only [Fin.prod_univ_six, sameBlockA, sameBlockB, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]; push_cast; field_simp; ring

/-- **Same block, exponent $1$** (Example `ex:same-block`): $\prod_{k=1}^\infty W(k) = 5/4$. -/
theorem same_block_exp1 : HasProd (fun k : ℕ ↦ sameBlockW (k + 1)) (5 / 4) := by
  obtain ⟨ha, hb, hsum⟩ := same_block_slots_ok
  have h := type1_product_alt_real ha hb (by simpa only [pow_one] using hsum 1 (by decide))
  have hrhs : (∏ l : Fin 6, Real.Gamma (sameBlockB l + 1)) /
      (∏ l : Fin 6, Real.Gamma (sameBlockA l + 1)) = 5 / 4 := by
    simp only [Fin.prod_univ_six, sameBlockA, sameBlockB, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]; norm_num
    rw [show (7 / 2 : ℝ) = 5 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
    field_simp [(Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).ne']; ring
  rw [hrhs] at h; exact h.congr_fun fun k ↦ (same_block_slots_term k).symm

/-- **Same block, exponent $k$** (Example `ex:same-block`): $\prod_{k=1}^\infty W(k)^k = 4/3$. -/
theorem same_block_exp_k : HasProd (fun k : ℕ ↦ sameBlockW (k + 1) ^ (k + 1)) (4 / 3) := by
  obtain ⟨ha, hb, hsum⟩ := same_block_slots_ok
  have h := type2_product_real ha hb (by simpa only [pow_one] using hsum 1 (by decide))
    (by simpa only using hsum 2 (by decide))
  have hrhs : (∏ l : Fin 6, Real.barnesG (sameBlockA l + 1)) /
      (∏ l : Fin 6, Real.barnesG (sameBlockB l + 1)) = 4 / 3 := by
    simp only [Fin.prod_univ_six, sameBlockA, sameBlockB, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]; norm_num
    rw [show (7 / 2 : ℝ) = 5 / 2 + 1 by norm_num, Real.barnesG_add_one (by norm_num),
      show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.barnesG_add_one (by norm_num),
      show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.barnesG_add_one (by norm_num),
      show (3 : ℝ) = 2 + 1 by norm_num, Real.barnesG_add_one (by norm_num),
      Real.barnesG_two, Real.Gamma_two, Real.Gamma_add_one (by norm_num : (1 / 2 + 1 : ℝ) ≠ 0),
      Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0)]
    have hB : Real.barnesG (1 / 2) ≠ 0 := (Real.barnesG_pos (by norm_num)).ne'
    field_simp [hB]; ring
  rw [hrhs] at h; exact h.congr_fun fun k ↦ by congr 1; exact (same_block_slots_term k).symm

/-- **Same block, quadratic exponent** (Example `ex:same-block`):
$\prod_{k=1}^\infty W(k)^{\frac{1}{2}k(k+1)} = \pi/2$. -/
theorem same_block_exp_quad :
    HasProd (fun k : ℕ ↦ sameBlockW (k + 1) ^ ((k + 1) * (k + 2) / 2)) (Real.pi / 2) :=
  wallis_typeN_three.congr_fun fun k ↦ by rw [sameBlockW_apply]; push_cast; rfl

/-! ### Shift lemma (`lem:shift-type`) -/

private lemma block_exp_asymptotic {ι : Type*} {m : ℕ} (hm : 2 ≤ m)
    {s : Finset ι} {w : ι → ℤ} {c : ι → ℂ} (hw0 : ∑ l ∈ s, w l = 0)
    (hsum : ∀ j ∈ Finset.Icc 1 (m - 1), ∑ l ∈ s, (w l : ℂ) * c l ^ j = 0) :
    let U : ℕ → ℂ := fun k ↦ ∏ l ∈ s, ((k + 1 : ℂ) + c l) ^ w l
    Tendsto (fun K : ℕ ↦ U K ^ (-((Nat.choose (m + K - 2) (m - 1) : ℕ) : ℤ))) atTop (𝓝 1) := by
  intro U
  let R : ℝ := ∑ l ∈ s, ‖c l‖ + ∑ l ∈ s, ‖(w l : ℂ)‖ * ‖c l‖ ^ m + 1
  have hch_mul (K : ℕ) (hK : 1 ≤ K) :
      (Nat.choose (m + K - 2) (m - 1) : ℝ) * (2 * R / ((K : ℝ) + 1) ^ m) ≤
        2 * R / ((K : ℝ) + 1) := by
    have h1 := (choose_add_le_pow (m - 1) (K - 1)).trans
      (Nat.pow_le_pow_left (by omega : K - 1 + 1 ≤ K + 1) _)
    rw [show m - 1 + (K - 1) = m + K - 2 by omega] at h1
    have hchR : (Nat.choose (m + K - 2) (m - 1) : ℝ) ≤ ((K : ℝ) + 1) ^ (m - 1) := by
      exact_mod_cast h1
    have hkpos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
    calc _ ≤ ((K : ℝ) + 1) ^ (m - 1) * (2 * R / ((K : ℝ) + 1) ^ m) := by gcongr
      _ = 2 * R / ((K : ℝ) + 1) := by
          rw [show ((K : ℝ) + 1) ^ m = ((K : ℝ) + 1) ^ (m - 1) * ((K : ℝ) + 1) by
            rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
          field_simp [hkpos.ne']
  have htail : Tendsto (fun K : ℕ ↦
      (Nat.choose (m + K - 2) (m - 1) : ℝ) * (2 * R / ((K : ℝ) + 1) ^ m)) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity)
      ((eventually_ge_atTop 1).mono hch_mul)
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  refine tendsto_sub_nhds_zero_iff.mp (tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa using htail.const_mul 2)))
  filter_upwards [eventually_ge_atTop (⌈2 * R⌉₊ + 1)] with K hK
  have hK1 : 1 ≤ K := le_trans (by omega) hK
  have hm_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hkC := nat_add_one_ne_zero K
  have hge_2R : 2 * R ≤ (K : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
  have hw_le (l : ι) (hl : l ∈ s) : ‖c l / ((K : ℂ) + 1)‖ ≤ 1 / 2 := by
    have hs1 := Finset.single_le_sum (f := fun l' ↦ ‖c l'‖) (fun _ _ ↦ norm_nonneg _) hl
    have hs2 : 0 ≤ ∑ l' ∈ s, ‖(w l' : ℂ)‖ * ‖c l'‖ ^ m :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    rw [norm_div, norm_nat_add_one, div_le_iff₀ hm_pos]; dsimp only [R] at hge_2R; linarith
  let err (l : ι) : ℂ := Complex.log (1 + c l / ((K : ℂ) + 1)) -
    ∑ j ∈ Finset.Icc 1 (m - 1), (-1 : ℂ) ^ (j - 1) * (c l / ((K : ℂ) + 1)) ^ j / (j : ℂ)
  let E : ℂ := ∑ l ∈ s, (w l : ℂ) * err l
  have hUE : U K = Complex.exp E := by
    have hterm (l : ι) (hl : l ∈ s) : ((K + 1 : ℂ) + c l) ^ w l = ((K : ℂ) + 1) ^ w l *
        Complex.exp ((w l : ℂ) * Complex.log (1 + c l / ((K : ℂ) + 1))) := by
      rw [show (K + 1 : ℂ) + c l = ((K : ℂ) + 1) * (1 + c l / ((K : ℂ) + 1)) by field_simp [hkC],
        mul_zpow, Complex.exp_int_mul, Complex.exp_log (one_add_ne_zero_of_norm_le (hw_le l hl))]
    have hrew (l : ι) : ∑ j ∈ Finset.Icc 1 (m - 1),
        (-1 : ℂ) ^ (j - 1) * (c l / ((K : ℂ) + 1)) ^ j / (j : ℂ) = ∑ j ∈ Finset.Icc 1 (m - 1),
          ((-1 : ℂ) ^ (j - 1) / ((j : ℂ) * ((K : ℂ) + 1) ^ j)) * c l ^ j :=
      Finset.sum_congr rfl fun j _ ↦ by rw [div_pow]; ring
    dsimp only [U]
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, prod_zpow_const hkC, hw0, zpow_zero,
      one_mul, ← Complex.exp_sum]
    congr 1; dsimp only [E, err]
    simp_rw [mul_sub, Finset.sum_sub_distrib, hrew, sum_weighted_poly_zero hsum, sub_zero]
  have hE : ‖E‖ ≤ 2 * R / ((K : ℝ) + 1) ^ m := calc
    ‖E‖ ≤ ∑ l ∈ s, ‖(w l : ℂ)‖ * ‖err l‖ :=
        (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ norm_mul _ _)
    _ ≤ 2 * (∑ l ∈ s, ‖(w l : ℂ)‖ * ‖c l‖ ^ m) / ((K : ℝ) + 1) ^ m := by
        rw [Finset.mul_sum, Finset.sum_div]; refine Finset.sum_le_sum fun l hl ↦ ?_
        have h := norm_log_one_add_sub_sum_le (m - 1) (hw_le l hl)
        rw [show m - 1 + 1 = m by omega, norm_div, norm_nat_add_one, div_pow] at h
        exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq (by ring)
    _ ≤ 2 * R / ((K : ℝ) + 1) ^ m := by
        gcongr; have : 0 ≤ ∑ l ∈ s, ‖c l‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
        dsimp only [R]; linarith
  let ch : ℕ := Nat.choose (m + K - 2) (m - 1)
  have hnormE : ‖-(ch : ℂ) * E‖ ≤ (ch : ℝ) * (2 * R / ((K : ℝ) + 1) ^ m) := by
    simpa [norm_mul, norm_neg, Complex.norm_natCast] using
      mul_le_mul_of_nonneg_left hE (by positivity)
  rw [hUE, ← Complex.exp_int_mul, Int.cast_neg, Int.cast_natCast]
  exact (Complex.norm_exp_sub_one_le
    (hnormE.trans ((hch_mul K hK1).trans ((div_le_one hm_pos).mpr (by linarith))))).trans
    (mul_le_mul_of_nonneg_left hnormE (by norm_num))

/-- Weighted power-sum upgrade for a difference block $V(k) = U(k) / U(k + 1)$
(first assertion of Lemma `lem:shift-type`): if $U$ matches weighted power sums through
order $m - 1$ ($m \ge 2$), then $V$ matches weighted power sums through order $m$. -/
theorem shift_type_power_sum_weighted {ι : Type*} {m : ℕ} (hm : 2 ≤ m)
    {s : Finset ι} {w : ι → ℤ} {c : ι → ℂ} (hw0 : ∑ l ∈ s, w l = 0)
    (hsum : ∀ j ∈ Finset.Icc 1 (m - 1), ∑ l ∈ s, (w l : ℂ) * c l ^ j = 0) :
    let w' : ι ⊕ ι → ℤ := Sum.elim w (fun l ↦ -w l)
    let c' : ι ⊕ ι → ℂ := Sum.elim c (fun l ↦ c l + 1)
    (∑ x ∈ s.disjSum s, w' x = 0) ∧
    (∀ j ∈ Finset.Icc 1 m, ∑ x ∈ s.disjSum s, (w' x : ℂ) * c' x ^ j = 0) := by
  intro w' c'; refine ⟨by simp [w'], fun j hj ↦ ?_⟩
  rcases Finset.mem_Icc.mp hj with ⟨hj1, hjm⟩
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0) with ⟨j', rfl⟩
  have hdiff (l : ι) : (w l : ℂ) * (c l + 1) ^ (j' + 1) = (w l : ℂ) * c l ^ (j' + 1) + (w l : ℂ) +
      ∑ t ∈ Finset.Icc 1 j', (Nat.choose (j' + 1) t : ℂ) * ((w l : ℂ) * c l ^ t) := by
    rw [add_pow]
    conv_lhs => rhs; rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_pow, mul_one]
    rw [Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one, pow_zero, one_pow, mul_one,
      one_mul, icc_one_eq_image_succ, Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ.inj h)]
    simp only [mul_add, Finset.mul_sum, one_pow, mul_one]
    rw [Finset.sum_congr rfl fun x _ ↦ show (w l : ℂ) * (c l ^ (x + 1) *
      (Nat.choose (j' + 1) (x + 1) : ℂ)) = (Nat.choose (j' + 1) (x + 1) : ℂ) *
        ((w l : ℂ) * c l ^ (x + 1)) by ring]; ring
  simp only [w', c', Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr, Int.cast_neg, neg_mul,
    Finset.sum_neg_distrib, ← sub_eq_add_neg, hdiff, Finset.sum_add_distrib]
  have hmid0 : ∑ l ∈ s, ∑ t ∈ Finset.Icc 1 j',
      (Nat.choose (j' + 1) t : ℂ) * ((w l : ℂ) * c l ^ t) = 0 := by
    rw [Finset.sum_comm]; exact Finset.sum_eq_zero fun t ht ↦ by
      rw [← Finset.mul_sum, hsum t (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht).1,
        (Finset.mem_Icc.mp ht).2.trans (by omega)⟩), mul_zero]
  rw [show ∑ l ∈ s, (w l : ℂ) = 0 by exact_mod_cast hw0, hmid0, add_zero, add_zero, sub_self]

/-- Unweighted power-sum upgrade for a difference block $V(k) = U(k) / U(k + 1)$
(Lemma `lem:shift-type`). -/
theorem shift_type_power_sum {m : ℕ} (hm : 2 ≤ m) {i : ℕ} {a b : Fin i → ℂ}
    (hsum : ∀ j ∈ Finset.Icc 1 (m - 1), ∑ l, a l ^ j = ∑ l, b l ^ j) :
    let a' : Fin (i + i) → ℂ := Fin.addCases a (fun l ↦ b l + 1)
    let b' : Fin (i + i) → ℂ := Fin.addCases (fun l ↦ a l + 1) b
    ∀ j ∈ Finset.Icc 1 m, ∑ l, a' l ^ j = ∑ l, b' l ^ j := by
  intro a' b' j hj
  obtain ⟨hw0, hsumW⟩ := pair_slots_sum_zero a b hsum
  have hup := (shift_type_power_sum_weighted hm hw0 hsumW).2 j hj
  simp only [Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr, Int.cast_one, one_mul,
    Int.cast_neg, neg_mul, Finset.sum_neg_distrib] at hup
  simp only [a', b', Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right]
  linear_combination hup

/-- **Shift lemma, weighted complex form** (Lemma `lem:shift-type`): for $m \ge 2$ and
$U(k) = \prod_{\ell \in s} (k + c_\ell)^{w_\ell}$ matching weighted power sums through $m - 1$,
$V(k) = U(k)/U(k+1)$ converges at Type-$m$ to the same limit as the Type-$(m-1)$ product
of $U$. -/
theorem shift_type_lemma_weighted {ι : Type*} {m : ℕ} (hm : 2 ≤ m)
    {s : Finset ι} {w : ι → ℤ} {c : ι → ℂ}
    (hc : ∀ l ∈ s, ∀ k : ℕ, c l ≠ -((k + 1 : ℕ) : ℂ))
    (hw0 : ∑ l ∈ s, w l = 0)
    (hsum : ∀ j ∈ Finset.Icc 1 (m - 1), ∑ l ∈ s, (w l : ℂ) * c l ^ j = 0) :
    let U : ℕ → ℂ := fun k ↦ ∏ l ∈ s, ((k + 1 : ℂ) + c l) ^ w l
    let V : ℕ → ℂ := fun k ↦ U k / U (k + 1)
    (Multipliable fun k : ℕ ↦ U k ^ Nat.choose (m + k - 2) (m - 2)) ∧
      (Multipliable fun k : ℕ ↦ V k ^ Nat.choose (m + k - 1) (m - 1)) ∧
      HasProd (fun k : ℕ ↦ V k ^ Nat.choose (m + k - 1) (m - 1))
        (∏' k : ℕ, U k ^ Nat.choose (m + k - 2) (m - 2)) := by
  intro U V
  have hU_has' : HasProd (fun k : ℕ ↦ U k ^ Nat.choose (m + k - 2) (m - 2))
      (∏ l ∈ s, Complex.multGamma (m - 1) (c l + 1) ^ (-w l)) :=
    (typeN_product_weighted (n := m - 1) (by omega) hc hw0 hsum).congr_fun fun k ↦ by
      rw [show m - 1 + k - 1 = m + k - 2 by omega, show m - 1 - 1 = m - 2 by omega]
  let w' : ι ⊕ ι → ℤ := Sum.elim w (fun l ↦ -w l)
  let c' : ι ⊕ ι → ℂ := Sum.elim c (fun l ↦ c l + 1)
  have hc' : ∀ x ∈ s.disjSum s, ∀ k : ℕ, c' x ≠ -((k + 1 : ℕ) : ℂ) := fun x hx k h0 ↦ by
    rcases Finset.mem_disjSum.mp hx with ⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩
    · exact hc l hl k h0
    · simp only [c', Sum.elim_inr] at h0
      exact hc l hl (k + 1) (by push_cast at h0 ⊢; linear_combination h0)
  obtain ⟨hw'0, hsum'⟩ := shift_type_power_sum_weighted hm hw0 hsum
  have hV_eq (k : ℕ) : ∏ x ∈ s.disjSum s, ((k + 1 : ℂ) + c' x) ^ w' x = V k := by
    dsimp only [V, U, w', c']; rw [Finset.prod_disjSum]
    simp only [Sum.elim_inl, Sum.elim_inr, zpow_neg, Finset.prod_inv_distrib, ← div_eq_mul_inv]
    congr 1; exact Finset.prod_congr rfl fun l _ ↦ by
      rw [show (k + 1 : ℂ) + (c l + 1) = (((k + 1 : ℕ) : ℂ) + 1) + c l by push_cast; ring]
  have hV_has := (typeN_product_weighted (n := m) (by omega) hc' hw'0 hsum').congr_fun
    fun k ↦ by rw [hV_eq k]
  have hU_ne (k : ℕ) : U k ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l hl ↦
    zpow_ne_zero _ fun h0 ↦ hc l hl k (by push_cast; linear_combination h0)
  have htele (K : ℕ) (hK : 1 ≤ K) : ∏ k ∈ Finset.range K, V k ^ Nat.choose (m + k - 1) (m - 1) =
      (∏ k ∈ Finset.range K, U k ^ Nat.choose (m + k - 2) (m - 2)) *
        U K ^ (-((Nat.choose (m + K - 2) (m - 1) : ℕ) : ℤ)) := by
    induction K, hK using Nat.le_induction with
    | base =>
      simp only [Finset.prod_range_one, Nat.add_zero, Nat.choose_self, pow_one,
        show m + 1 - 2 = m - 1 by omega]
      dsimp only [V]; rw [show -((1 : ℕ) : ℤ) = (-1 : ℤ) by rfl, zpow_neg_one, div_eq_mul_inv]
    | succ K hK ih =>
      rw [Finset.prod_range_succ, ih, Finset.prod_range_succ]
      have hpas : -((Nat.choose (m + K - 2) (m - 1) : ℕ) : ℤ) +
          (Nat.choose (m + K - 1) (m - 1) : ℤ) = (Nat.choose (m + K - 2) (m - 2) : ℤ) := by
        have hp : Nat.choose (m + K - 1) (m - 1) =
            Nat.choose (m + K - 2) (m - 1) + Nat.choose (m + K - 2) (m - 2) := by
          rw [show m + K - 1 = (m + K - 2) + 1 by omega, show m - 1 = (m - 2) + 1 by omega,
            Nat.choose_succ_succ, add_comm]
        omega
      have hLHS : V K ^ Nat.choose (m + K - 1) (m - 1) =
          U K ^ (Nat.choose (m + K - 1) (m - 1) : ℤ) *
            U (K + 1) ^ (-((Nat.choose (m + (K + 1) - 2) (m - 1) : ℕ) : ℤ)) := by
        dsimp only [V]; rw [div_pow, div_eq_mul_inv, zpow_neg, zpow_natCast, zpow_natCast,
          show m + (K + 1) - 2 = m + K - 1 by omega]
      rw [hLHS, ← mul_assoc, mul_assoc (∏ k ∈ Finset.range K, _), ← zpow_add₀ (hU_ne K), hpas,
        zpow_natCast]
  have hlim_V : Tendsto (fun K : ℕ ↦ ∏ k ∈ Finset.range K, V k ^ Nat.choose (m + k - 1) (m - 1))
      atTop (𝓝 (∏' k : ℕ, U k ^ Nat.choose (m + k - 2) (m - 2))) := by
    have hU_lim : Tendsto (fun K : ℕ ↦ ∏ k ∈ Finset.range K, U k ^ Nat.choose (m + k - 2) (m - 2))
        atTop (𝓝 (∏' k : ℕ, U k ^ Nat.choose (m + k - 2) (m - 2))) := by
      rw [hU_has'.tprod_eq]; exact hU_has'.tendsto_prod_nat
    have hp := hU_lim.mul (block_exp_asymptotic hm hw0 hsum); rw [mul_one] at hp
    exact hp.congr' <| (eventually_ge_atTop 1).mono fun K hK ↦ (htele K hK).symm
  rw [tendsto_nhds_unique hV_has.tendsto_prod_nat hlim_V] at hV_has
  exact ⟨hU_has'.multipliable, hV_has.multipliable, hV_has⟩

/-- Weighted real specialization of `shift_type_lemma_weighted`. -/
theorem shift_type_lemma_weighted_real {ι : Type*} {m : ℕ} (hm : 2 ≤ m)
    {s : Finset ι} {w : ι → ℤ} {c : ι → ℝ}
    (hc : ∀ l ∈ s, ∀ k : ℕ, c l ≠ -((k + 1 : ℕ) : ℝ))
    (hw0 : ∑ l ∈ s, w l = 0)
    (hsum : ∀ j ∈ Finset.Icc 1 (m - 1), ∑ l ∈ s, (w l : ℝ) * c l ^ j = 0) :
    let U : ℕ → ℝ := fun k ↦ ∏ l ∈ s, ((k + 1 : ℝ) + c l) ^ w l
    let V : ℕ → ℝ := fun k ↦ U k / U (k + 1)
    (Multipliable fun k : ℕ ↦ U k ^ Nat.choose (m + k - 2) (m - 2)) ∧
      (Multipliable fun k : ℕ ↦ V k ^ Nat.choose (m + k - 1) (m - 1)) ∧
      HasProd (fun k : ℕ ↦ V k ^ Nat.choose (m + k - 1) (m - 1))
        (∏' k : ℕ, U k ^ Nat.choose (m + k - 2) (m - 2)) := by
  intro U V
  obtain ⟨_, _, hV⟩ := shift_type_lemma_weighted hm (ofReal_ne_neg_nat_add_one hc) hw0
    (fun j hj ↦ by exact_mod_cast hsum j hj)
  have hU_real' : HasProd (fun k : ℕ ↦ U k ^ Nat.choose (m + k - 2) (m - 2))
      (∏ l ∈ s, Real.multGamma (m - 1) (c l + 1) ^ (-w l)) :=
    (typeN_product_weighted_real (n := m - 1) (by omega) hc hw0 hsum).congr_fun fun k ↦ by
      rw [show m - 1 + k - 1 = m + k - 2 by omega, show m - 1 - 1 = m - 2 by omega]
  have htprod_eq : ((∏' k : ℕ, U k ^ Nat.choose (m + k - 2) (m - 2) : ℝ) : ℂ) =
      ∏' k : ℕ, (∏ l ∈ s, ((k + 1 : ℂ) + (c l : ℂ)) ^ w l) ^ Nat.choose (m + k - 2) (m - 2) := by
    have hU_C := (typeN_product_weighted (n := m - 1) (by omega)
      (ofReal_ne_neg_nat_add_one hc) hw0 (fun j hj ↦ by exact_mod_cast hsum j hj)).tprod_eq
    simp_rw [show ∀ k, m - 1 + k - 1 = m + k - 2 by omega,
      show m - 1 - 1 = m - 2 by omega] at hU_C
    rw [hU_real'.tprod_eq, hU_C]; push_cast; simp [Real.ofReal_multGamma]
  rw [← htprod_eq] at hV
  have hV_real : HasProd (fun k : ℕ ↦ V k ^ Nat.choose (m + k - 1) (m - 1))
      (∏' k : ℕ, U k ^ Nat.choose (m + k - 2) (m - 2)) :=
    hasProd_of_ofReal (hV.congr_fun fun k ↦ by dsimp only [V, U]; push_cast; rfl)
  exact ⟨hU_real'.multipliable, hV_real.multipliable, hV_real⟩

/-- **Shift lemma** (Lemma `lem:shift-type`): for $m \ge 2$ and a block $U(k)$ matching power
sums through $m - 1$, $V(k) = U(k) / U(k + 1)$ converges at Type-$m$ to the same limit as
the Type-$(m - 1)$ product of $U$. -/
theorem shift_type_lemma {m : ℕ} (hm : 2 ≤ m) {i : ℕ} {a b : Fin i → ℂ}
    (ha : ∀ l (k : ℕ), a l ≠ -((k + 1 : ℕ) : ℂ))
    (hb : ∀ l (k : ℕ), b l ≠ -((k + 1 : ℕ) : ℂ))
    (hsum : ∀ j ∈ Finset.Icc 1 (m - 1), ∑ l, a l ^ j = ∑ l, b l ^ j) :
    let U : ℕ → ℂ := fun k ↦ (∏ l, ((k + 1 : ℂ) + a l)) / (∏ l, ((k + 1 : ℂ) + b l))
    let V : ℕ → ℂ := fun k ↦ U k / U (k + 1)
    (Multipliable fun k : ℕ ↦ U k ^ Nat.choose (m + k - 2) (m - 2)) ∧
      (Multipliable fun k : ℕ ↦ V k ^ Nat.choose (m + k - 1) (m - 1)) ∧
      HasProd (fun k : ℕ ↦ V k ^ Nat.choose (m + k - 1) (m - 1))
        (∏' k : ℕ, U k ^ Nat.choose (m + k - 2) (m - 2)) := by
  intro U V
  obtain ⟨hw0, hsumW⟩ := pair_slots_sum_zero a b hsum
  simpa only [pair_slots_prod] using shift_type_lemma_weighted hm (fun x _ k ↦ by
    rcases x with l | l <;> [exact ha l k; exact hb l k]) hw0 hsumW

/-- Real specialization of `shift_type_lemma`. -/
theorem shift_type_lemma_real {m : ℕ} (hm : 2 ≤ m) {i : ℕ} {a b : Fin i → ℝ}
    (ha : ∀ l (k : ℕ), a l ≠ -((k + 1 : ℕ) : ℝ))
    (hb : ∀ l (k : ℕ), b l ≠ -((k + 1 : ℕ) : ℝ))
    (hsum : ∀ j ∈ Finset.Icc 1 (m - 1), ∑ l, a l ^ j = ∑ l, b l ^ j) :
    let U : ℕ → ℝ := fun k ↦ (∏ l, ((k + 1 : ℝ) + a l)) / (∏ l, ((k + 1 : ℝ) + b l))
    let V : ℕ → ℝ := fun k ↦ U k / U (k + 1)
    (Multipliable fun k : ℕ ↦ U k ^ Nat.choose (m + k - 2) (m - 2)) ∧
      (Multipliable fun k : ℕ ↦ V k ^ Nat.choose (m + k - 1) (m - 1)) ∧
      HasProd (fun k : ℕ ↦ V k ^ Nat.choose (m + k - 1) (m - 1))
        (∏' k : ℕ, U k ^ Nat.choose (m + k - 2) (m - 2)) := by
  intro U V
  obtain ⟨hw0, hsumW⟩ := pair_slots_sum_zero a b hsum
  simpa only [pair_slots_prod] using shift_type_lemma_weighted_real hm (fun x _ k ↦ by
    rcases x with l | l <;> [exact ha l k; exact hb l k]) hw0 hsumW

/-! ### Explicit polynomial-exponent products (`ex:pi6`, `ex:k2`) -/

/-- **Quadratic-exponent product** (Example `ex:k2`):
$\prod_{k=1}^{\infty} \left[\frac{(2k)^2(2k+1)(2k+3)(2k+4)^2}{(2k-1)(2k+2)^4(2k+5)}
\right]^{k^2} = \frac{3\pi^2}{16}$. -/
theorem square_exponent_product :
    HasProd (fun k : ℕ ↦
      (((2 * (k + 1 : ℝ)) ^ 2 * (2 * (k + 1 : ℝ) + 1) * (2 * (k + 1 : ℝ) + 3) *
          (2 * (k + 1 : ℝ) + 4) ^ 2) /
        ((2 * (k + 1 : ℝ) - 1) * (2 * (k + 1 : ℝ) + 2) ^ 4 * (2 * (k + 1 : ℝ) + 5))) ^
        ((k + 1) ^ 2))
      (3 * Real.pi ^ 2 / 16) := by
  have hmul := (hasProd_zpow₀ same_block_exp_quad (div_ne_zero Real.pi_ne_zero two_ne_zero) 2).mul
    (hasProd_zpow₀ same_block_exp_k (by norm_num) (-1))
  rw [show (Real.pi / 2) ^ (2 : ℤ) * (4 / 3 : ℝ) ^ (-1 : ℤ) = 3 * Real.pi ^ 2 / 16 by
    norm_num [zpow_neg_one]; ring] at hmul
  refine hmul.congr_fun fun k ↦ ?_
  have hdivZ : 2 * (((k + 1) * (k + 2) / 2 : ℕ) : ℤ) = ((k + 1 : ℤ) * (k + 2)) := by
    exact_mod_cast Nat.mul_div_cancel' (Nat.even_mul_succ_self (k + 1)).two_dvd
  rw [← zpow_natCast (sameBlockW (k + 1)), ← zpow_natCast (sameBlockW (k + 1)),
    ← zpow_mul, ← zpow_mul, ← zpow_add₀ (sameBlockW_pos k).ne', mul_comm _ (2 : ℤ),
    mul_comm _ (-1 : ℤ), neg_one_mul,
    show 2 * (((k + 1) * (k + 2) / 2 : ℕ) : ℤ) + -((k + 1 : ℕ) : ℤ) =
      (((k + 1) ^ 2 : ℕ) : ℤ) by rw [hdivZ]; push_cast; ring,
    zpow_natCast, sameBlockW_apply]; push_cast; rfl

/-- `tprod` form of `square_exponent_product`. -/
theorem square_exponent_product_tprod :
    ∏' k : ℕ,
      (((2 * (k + 1 : ℝ)) ^ 2 * (2 * (k + 1 : ℝ) + 1) * (2 * (k + 1 : ℝ) + 3) *
          (2 * (k + 1 : ℝ) + 4) ^ 2) /
        ((2 * (k + 1 : ℝ) - 1) * (2 * (k + 1 : ℝ) + 2) ^ 4 * (2 * (k + 1 : ℝ) + 5))) ^
        ((k + 1) ^ 2) =
      3 * Real.pi ^ 2 / 16 :=
  square_exponent_product.tprod_eq

/-- **Cubic-exponent product** (Example `ex:pi6`):
$\prod_{k=1}^{\infty} \left[\frac{(2k)^2(2k+1)^2(2k+4)^6(2k+7)}
{(2k-1)(2k+2)^6(2k+5)^2(2k+6)^2}\right]^{k^3} = \frac{3645}{1048576}\pi^6$. -/
theorem cube_exponent_pi6_product :
    HasProd (fun k : ℕ ↦
      (((2 * (k + 1 : ℝ)) ^ 2 * (2 * (k + 1 : ℝ) + 1) ^ 2 * (2 * (k + 1 : ℝ) + 4) ^ 6 *
          (2 * (k + 1 : ℝ) + 7)) /
        ((2 * (k + 1 : ℝ) - 1) * (2 * (k + 1 : ℝ) + 2) ^ 6 * (2 * (k + 1 : ℝ) + 5) ^ 2 *
          (2 * (k + 1 : ℝ) + 6) ^ 2)) ^ ((k + 1) ^ 3))
      (3645 / 1048576 * Real.pi ^ 6) := by
  obtain ⟨ha, hb, hsum⟩ := same_block_slots_ok
  let V : ℕ → ℝ := fun k ↦ sameBlockW (k + 1) / sameBlockW (k + 2)
  have hshift (m : ℕ) (hm2 : 2 ≤ m) (hm4 : m ≤ 4) :=
    (shift_type_lemma_real (m := m) hm2 ha hb (fun j hj ↦ hsum j (Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hj).1, le_trans (Finset.mem_Icc.mp hj).2 (by omega)⟩))).2.2
  have hm2 : HasProd (fun k : ℕ ↦ V k ^ Nat.choose (k + 1) 1) (5 / 4) := by
    have hs := hshift 2 le_rfl (by omega)
    simp_rw [same_block_slots_term, show ∀ k, 2 + k - 2 = k by omega, Nat.sub_self,
      Nat.choose_zero_right, pow_one, show ∀ k, 2 + k - 1 = k + 1 by omega,
      show (2 : ℕ) - 1 = 1 by rfl, same_block_exp1.tprod_eq] at hs; exact hs
  have hm3 : HasProd (fun k : ℕ ↦ V k ^ Nat.choose (k + 2) 2) (4 / 3) := by
    have hs := hshift 3 (by omega) (by omega)
    simp_rw [same_block_slots_term, show ∀ k, 3 + k - 2 = k + 1 by omega,
      show (3 : ℕ) - 2 = 1 by rfl, Nat.choose_one_right, show ∀ k, 3 + k - 1 = k + 2 by omega,
      show (3 : ℕ) - 1 = 2 by rfl, same_block_exp_k.tprod_eq] at hs; exact hs
  have hm4 : HasProd (fun k : ℕ ↦ V k ^ Nat.choose (k + 3) 3) (Real.pi / 2) := by
    have hs := hshift 4 (by omega) le_rfl
    simp_rw [same_block_slots_term, show ∀ k, 4 + k - 2 = k + 2 by omega,
      show (4 : ℕ) - 2 = 2 by rfl, show ∀ k, Nat.choose (k + 2) 2 = (k + 1) * (k + 2) / 2 by
        intro k; rw [Nat.choose_two_right, show k + 2 - 1 = k + 1 by omega, mul_comm],
      show ∀ k, 4 + k - 1 = k + 3 by omega, show (4 : ℕ) - 1 = 3 by rfl,
      same_block_exp_quad.tprod_eq] at hs; exact hs
  have hcomb := ((hasProd_zpow₀ hm4 (div_ne_zero Real.pi_ne_zero two_ne_zero) 6).mul
    (hasProd_zpow₀ hm3 (by norm_num) (-6))).mul hm2
  rw [show (Real.pi / 2) ^ (6 : ℤ) * (4 / 3 : ℝ) ^ (-6 : ℤ) * (5 / 4 : ℝ) =
    3645 / 1048576 * Real.pi ^ 6 by norm_num; ring] at hcomb
  refine hcomb.congr_fun fun k ↦ ?_
  have hV_ne : V k ≠ 0 := (div_pos (sameBlockW_pos k) (sameBlockW_pos (k + 1))).ne'
  have h2 : 2 * Nat.choose (k + 2) 2 = (k + 1) * (k + 2) := by
    rw [Nat.choose_two_right, show k + 2 - 1 = k + 1 by omega, mul_comm (k + 2)]
    exact Nat.mul_div_cancel' (Nat.even_mul_succ_self (k + 1)).two_dvd
  have h3 : 6 * Nat.choose (k + 3) 3 = (k + 1) * (k + 2) * (k + 3) := by
    have h := Nat.descFactorial_eq_factorial_mul_choose (k + 3) 3
    rw [show (3 : ℕ).factorial = 6 by decide, Nat.descFactorial_succ, Nat.descFactorial_succ,
      Nat.descFactorial_one, show k + 3 - 2 = k + 1 by omega,
      show k + 3 - 1 = k + 2 by omega] at h; linarith
  have hexp : 6 * (Nat.choose (k + 3) 3 : ℤ) + -6 * (Nat.choose (k + 2) 2 : ℤ) +
      (Nat.choose (k + 1) 1 : ℤ) = (((k + 1) ^ 3 : ℕ) : ℤ) := by
    have h1' : (Nat.choose (k + 1) 1 : ℤ) = k + 1 := by exact_mod_cast Nat.choose_one_right _
    zify at h2 h3
    rw [show -6 * (Nat.choose (k + 2) 2 : ℤ) = -3 * (2 * (Nat.choose (k + 2) 2 : ℤ)) by ring,
      h3, h2, h1']; push_cast; ring
  have hpow_eq : (V k ^ Nat.choose (k + 3) 3) ^ (6 : ℤ) *
      (V k ^ Nat.choose (k + 2) 2) ^ (-6 : ℤ) * V k ^ Nat.choose (k + 1) 1 =
      V k ^ ((k + 1) ^ 3) := by
    conv_rhs => rw [← zpow_natCast (V k), ← hexp]
    rw [zpow_add₀ hV_ne, zpow_add₀ hV_ne, zpow_natCast, ← zpow_natCast (V k),
      ← zpow_natCast (V k), ← zpow_mul, ← zpow_mul, mul_comm _ (6 : ℤ), mul_comm _ (-6 : ℤ)]
  rw [hpow_eq]; congr 1
  dsimp only [V]; rw [sameBlockW_apply, sameBlockW_apply]; push_cast
  rw [show 2 * ((k : ℝ) + 1) - 1 = 2 * (k : ℝ) + 1 by ring,
    show 2 * ((k : ℝ) + 2) - 1 = 2 * (k : ℝ) + 3 by ring]; field_simp; ring

/-- `tprod` form of `cube_exponent_pi6_product`. -/
theorem cube_exponent_pi6_product_tprod :
    ∏' k : ℕ,
      (((2 * (k + 1 : ℝ)) ^ 2 * (2 * (k + 1 : ℝ) + 1) ^ 2 * (2 * (k + 1 : ℝ) + 4) ^ 6 *
          (2 * (k + 1 : ℝ) + 7)) /
        ((2 * (k + 1 : ℝ) - 1) * (2 * (k + 1 : ℝ) + 2) ^ 6 * (2 * (k + 1 : ℝ) + 5) ^ 2 *
          (2 * (k + 1 : ℝ) + 6) ^ 2)) ^ ((k + 1) ^ 3) =
      3645 / 1048576 * Real.pi ^ 6 :=
  cube_exponent_pi6_product.tprod_eq

/-! ### General $\pi^{M!}$ family (`thm:pi-powers`) -/

private lemma wallisBlock_step {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    wallisBlock (n + 1) (k + 1) = wallisBlock n (k + 1) / wallisBlock n (k + 2) := by
  let u : ℕ → ℝ := fun m ↦ (2 * (m : ℝ)) ^ 2 / ((2 * (m : ℝ) - 1) * (2 * (m : ℝ) + 1))
  have hw_eq (p m : ℕ) : wallisBlock p m =
      ∏ r ∈ Finset.range p, u (m + r) ^ ((-1 : ℤ) ^ r * (Nat.choose (p - 1) r : ℤ)) := by
    rw [wallisBlock_apply]
    exact Finset.prod_congr rfl fun r _ ↦ by congr 1; dsimp only [u]; push_cast; ring
  have hu_ne (r : ℕ) : u (k + 1 + r) ≠ 0 :=
    div_ne_zero (pow_ne_zero 2 (by positivity)) (mul_ne_zero (by
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) r])
      (by positivity))
  rw [hw_eq (n + 1) (k + 1), hw_eq n (k + 1), hw_eq n (k + 2), Nat.add_sub_cancel,
    div_eq_mul_inv, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  conv_rhs => rw [Finset.prod_congr rfl fun r _ ↦ by
    rw [show k + 2 + r = k + 1 + (r + 1) by omega, ← inv_zpow, ← mul_zpow]]
  exact (prod_pascal_telescope hn (fun r ↦ u (k + 1 + r)) hu_ne).symm

private lemma wallisBlock_slots {n : ℕ} (hn : 1 ≤ n) :
    let a : Fin 2 → ℝ := ![0, 0]
    let b : Fin 2 → ℝ := ![-1 / 2, 1 / 2]
    (∀ x ∈ (Finset.univ : Finset (LiftIdx 2 n)), ∀ m : ℕ,
      liftSlot a b x ≠ -((m + 1 : ℕ) : ℝ)) ∧
    (∑ x ∈ (Finset.univ : Finset (LiftIdx 2 n)), liftWt n x = 0) ∧
    (∀ j ∈ Finset.Icc 1 n,
      ∑ x ∈ (Finset.univ : Finset (LiftIdx 2 n)), (liftWt n x : ℝ) * liftSlot a b x ^ j = 0) ∧
    (∀ k : ℕ, ∏ x ∈ (Finset.univ : Finset (LiftIdx 2 n)),
      ((k + 1 : ℝ) + liftSlot a b x) ^ liftWt n x = wallisBlock n (k + 1)) := by
  intro a b
  have hsum : ∑ l : Fin 2, a l = ∑ l : Fin 2, b l := by simp [Fin.sum_univ_two, a, b]; norm_num
  obtain ⟨hw0, hsumW⟩ := analogue_slots_sum_zero hn a b hsum
  refine ⟨fun x _ m ↦ ?_, hw0, hsumW, fun k ↦ ?_⟩
  · rcases x with ⟨l, r⟩ | ⟨l, r⟩ <;> refine ne_neg_nat_add_one_of_neg_one_lt _ ?_ m
    · fin_cases l <;> dsimp [liftSlot, a] <;> linarith [Nat.cast_nonneg (α := ℝ) r.1]
    · fin_cases l <;> dsimp [liftSlot, b] <;> linarith [Nat.cast_nonneg (α := ℝ) r.1]
  · rw [analogue_slots_prod, wallisBlock_apply]
    refine Finset.prod_congr rfl fun r _ ↦ ?_; congr 1
    simp only [Fin.prod_univ_two, a, b, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero]
    push_cast; field_simp; ring

private lemma wallisBlock_rung_rational {m : ℕ} (hm : 2 ≤ m) :
    ∃ q : ℚ, 0 < q ∧ HasProd (fun k : ℕ ↦ wallisBlock m (k + 1)) (q : ℝ) := by
  obtain ⟨hc, hw0, hsum, hblock⟩ := wallisBlock_slots (by omega : 1 ≤ m)
  have h1 := typeN_product_weighted_real (n := 1) le_rfl hc hw0
    (fun j hj ↦ hsum j (Finset.Icc_subset_Icc_right (by omega) hj))
  have hL : HasProd (fun k : ℕ ↦ wallisBlock m (k + 1)) (∏ r ∈ Finset.range m,
      ((Real.Gamma ((r : ℝ) + 1 / 2) * Real.Gamma ((r : ℝ) + 3 / 2)) /
        Real.Gamma ((r : ℝ) + 1) ^ 2) ^ ((-1 : ℤ) ^ r * (Nat.choose (m - 1) r : ℤ))) := by
    convert h1 using 1
    · ext k; simp only [Nat.sub_self, Nat.choose_zero_right, pow_one, hblock k]
    · have hp (f : Fin 2 → ℝ) : ∏ p : Fin 2 × Fin m, Real.multGamma 1
          (f p.1 + (p.2.1 : ℝ) + 1) ^ ((-1 : ℤ) ^ p.2.1 * (Nat.choose (m - 1) p.2.1 : ℤ)) =
          ∏ r ∈ Finset.range m, (∏ l, Real.Gamma (f l + (r : ℝ) + 1)) ^
            ((-1 : ℤ) ^ r * (Nat.choose (m - 1) r : ℤ)) := by
        rw [Fintype.prod_prod_type_right]; dsimp only
        rw [Fin.prod_univ_eq_prod_range (fun r ↦ ∏ x : Fin 2, Real.multGamma 1
          (f x + (r : ℝ) + 1) ^ ((-1 : ℤ) ^ r * (Nat.choose (m - 1) r : ℤ)))]
        exact Finset.prod_congr rfl fun r _ ↦ by rw [Finset.prod_zpow]; simp [Real.multGamma_one]
      symm
      simp only [Fintype.prod_sum_type, liftWt, liftSlot, Sum.elim_inl, Sum.elim_inr, neg_neg]
      simp only [zpow_neg, Finset.prod_inv_distrib, hp]
      rw [mul_comm, ← div_eq_mul_inv, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun r _ ↦ ?_; rw [← div_zpow]; congr 1
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, zero_add]; ring_nf
  let q_r : ℕ → ℚ := fun r ↦ ((2 * (r : ℚ) + 1) / 2) *
    (((2 * r).factorial : ℚ) ^ 2 / ((4 ^ r * r.factorial : ℚ) ^ 2)) / (r.factorial : ℚ) ^ 2
  have hfac (r : ℕ) : (Real.Gamma ((r : ℝ) + 1 / 2) * Real.Gamma ((r : ℝ) + 3 / 2)) /
      Real.Gamma ((r : ℝ) + 1) ^ 2 = (q_r r : ℝ) * Real.pi := by
    rw [show (r : ℝ) + 3 / 2 = ((r : ℝ) + 1 / 2) + 1 by ring, Real.Gamma_add_one (by positivity),
      Real.Gamma_nat_add_half_eq_factorial r, Real.Gamma_nat_eq_factorial r]
    dsimp only [q_r]; push_cast
    linear_combination ((2 * (r : ℝ) + 1) / 2) * (((2 * r).factorial : ℝ) ^ 2 /
      ((4 ^ r * r.factorial : ℝ) ^ 2)) / (r.factorial : ℝ) ^ 2 * Real.sq_sqrt Real.pi_pos.le
  let Q : ℚ := ∏ r ∈ Finset.range m, q_r r ^ ((-1 : ℤ) ^ r * (Nat.choose (m - 1) r : ℤ))
  refine ⟨Q, Finset.prod_pos fun r _ ↦ zpow_pos (by dsimp only [q_r]; positivity) _, ?_⟩
  convert hL using 1
  simp_rw [hfac, mul_zpow, Finset.prod_mul_distrib, prod_zpow_const Real.pi_ne_zero]
  have halt : ∑ r ∈ Finset.range m, (-1 : ℤ) ^ r * (Nat.choose (m - 1) r : ℤ) = 0 := by
    have h0 := Int.alternating_sum_range_choose (n := m - 1)
    rw [show m - 1 + 1 = m by omega] at h0; simp [h0, show m - 1 ≠ 0 by omega]
  rw [halt, zpow_zero, mul_one]; push_cast [Q]; rfl

private lemma wallisBlock_ladder :
    ∀ j n : ℕ, 1 ≤ j → j ≤ n →
      HasProd (fun k : ℕ ↦ wallisBlock n (k + 1) ^ Nat.choose (j + k - 1) (j - 1))
        (∏' k : ℕ, wallisBlock (n + 1 - j) (k + 1))
  | 0, _, hj, _ => False.elim (Nat.not_succ_le_zero 0 hj)
  | 1, n, _, hjn => by
    obtain ⟨hc, hw0, hsum, hblock⟩ := wallisBlock_slots hjn
    have h := typeN_product_weighted_real (n := 1) le_rfl hc hw0
      (fun t ht ↦ hsum t (Finset.Icc_subset_Icc_right (by omega) ht))
    rw [show n + 1 - 1 = n by omega]
    exact (h.congr_fun fun k ↦ by rw [hblock k]; simp).multipliable.hasProd.congr_fun
      fun k ↦ by simp [show 1 + k - 1 = k by omega]
  | j + 2, n, _, hjn => by
    obtain ⟨hc, hw0, hsum, hblock⟩ := wallisBlock_slots (by omega : 1 ≤ n - 1)
    have hs := (shift_type_lemma_weighted_real (m := j + 2) (by omega) hc hw0
      (fun t ht ↦ hsum t (Finset.Icc_subset_Icc_right (by omega) ht))).2.2
    have h_ih := wallisBlock_ladder (j + 1) (n - 1) (by omega) (by omega)
    simp_rw [hblock, show ∀ k, j + 2 + k - 2 = j + 1 + k - 1 by omega,
      show j + 2 - 2 = j + 1 - 1 by omega, h_ih.tprod_eq,
      show n - 1 + 1 - (j + 1) = n + 1 - (j + 2) by omega] at hs
    exact hs.congr_fun fun k ↦ by
      rw [← wallisBlock_step (n := n - 1) (by omega) k, show n - 1 + 1 = n by omega]

private lemma pow_succ_eq_factorial_choose_add_sum (M : ℕ) :
    ∃ c : Fin M → ℤ, ∀ k : ℕ, ((k + 1 : ℕ) : ℤ) ^ M =
      (M.factorial : ℤ) * (Nat.choose (M + k) M : ℤ) +
        ∑ r : Fin M, c r * (Nat.choose (r.1 + k) r.1 : ℤ) := by
  induction M with
  | zero => exact ⟨Fin.elim0, fun k ↦ by simp⟩
  | succ M ih =>
    obtain ⟨c, hc⟩ := ih
    have hstep (d k : ℕ) : ((k + 1 : ℕ) : ℤ) * (Nat.choose (d + k) d : ℤ) =
        ((d + 1 : ℕ) : ℤ) * (Nat.choose (d + 1 + k) (d + 1) : ℤ) -
          (d : ℤ) * (Nat.choose (d + k) d : ℤ) := by
      have hN : (d + 1) * Nat.choose (d + 1 + k) (d + 1) =
          (d + 1 + k) * Nat.choose (d + k) d := by
        rw [show d + 1 + k = (d + k) + 1 by omega]
        linarith [Nat.add_one_mul_choose_eq (d + k) d]
      zify at hN; push_cast at hN ⊢; linarith
    let f1 : Fin (M + 1) → ℤ := fun s ↦ if h0 : s.1 = 0 then 0 else c ⟨s.1 - 1, by omega⟩ * s.1
    let f2 : Fin (M + 1) → ℤ := fun s ↦
      if hs : s.1 < M then c ⟨s.1, hs⟩ * s.1 else (M.factorial : ℤ) * (M : ℤ)
    refine ⟨fun s ↦ f1 s - f2 s, fun k ↦ ?_⟩
    have hmul : ((k + 1 : ℕ) : ℤ) ^ (M + 1) =
        ((k + 1 : ℕ) : ℤ) * ((M.factorial : ℤ) * (Nat.choose (M + k) M : ℤ)) +
          ∑ r : Fin M, c r * (((k + 1 : ℕ) : ℤ) * (Nat.choose (r.1 + k) r.1 : ℤ)) := by
      rw [pow_succ', hc k, mul_add, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun r _ ↦ by ring
    have hsum1 :
        ∑ r : Fin M, c r * (((r.1 + 1 : ℕ) : ℤ) * (Nat.choose (r.1 + 1 + k) (r.1 + 1) : ℤ)) =
          ∑ s : Fin (M + 1), f1 s * (Nat.choose (s.1 + k) s.1 : ℤ) := by
      rw [Fin.sum_univ_succ]; simp only [f1, Fin.val_zero, ↓reduceDIte, zero_mul, zero_add,
        Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel, Fin.eta]
      exact Finset.sum_congr rfl fun r _ ↦ by push_cast; ring
    have hsum2 : (M.factorial : ℤ) * (M : ℤ) * (Nat.choose (M + k) M : ℤ) +
          ∑ r : Fin M, c r * ((r.1 : ℤ) * (Nat.choose (r.1 + k) r.1 : ℤ)) =
        ∑ s : Fin (M + 1), f2 s * (Nat.choose (s.1 + k) s.1 : ℤ) := by
      rw [Fin.sum_univ_castSucc]; simp only [f2, Fin.val_castSucc, Fin.is_lt, ↓reduceDIte,
        Fin.eta, Fin.val_last, lt_self_iff_false]
      rw [add_comm]; congr 1; exact Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hmul, mul_left_comm, hstep M k]; simp_rw [hstep _ k, mul_sub, sub_mul,
      Finset.sum_sub_distrib, ← hsum1, ← hsum2, Nat.factorial_succ]; push_cast; ring

/-- **$\pi^{M!}$ polynomial-exponent product theorem** (Theorem `thm:pi-powers`):
for every $M \ge 1$, there exist positive integers $a, b \ge 1$ such that
$\prod_{k=1}^{\infty} W_{M+1}(k)^{k^M} = \frac{a\,\pi^{M!}}{b}$. -/
theorem pi_factorial_power_products {M : ℕ} (hM : 1 ≤ M) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
      HasProd (fun k : ℕ ↦ wallisBlock (M + 1) (k + 1) ^ ((k + 1) ^ M))
        ((a : ℝ) * Real.pi ^ M.factorial / (b : ℝ)) := by
  obtain ⟨c, hc⟩ := pow_succ_eq_factorial_choose_add_sum M
  have htop : HasProd (fun k : ℕ ↦ wallisBlock (M + 1) (k + 1) ^ Nat.choose (M + k) M)
      (Real.pi / 2) := by
    have hl := wallisBlock_ladder (M + 1) (M + 1) (by omega) le_rfl
    rw [show M + 1 + 1 - (M + 1) = 1 by omega,
      ((wallis_typeN_product (n := 1) le_rfl).congr_fun fun k ↦ by simp).tprod_eq] at hl
    exact hl.congr_fun fun k ↦ by rw [show M + 1 + k - 1 = M + k by omega, Nat.add_sub_cancel]
  have hrung (r : Fin M) : ∃ q : ℚ, 0 < q ∧
      HasProd (fun k : ℕ ↦ wallisBlock (M + 1) (k + 1) ^ Nat.choose (r.1 + k) r.1) (q : ℝ) := by
    have hl := wallisBlock_ladder (r.1 + 1) (M + 1) (by omega) (by omega)
    obtain ⟨q, hq_pos, hq_has⟩ :=
      wallisBlock_rung_rational (m := M + 1 + 1 - (r.1 + 1)) (by omega)
    refine ⟨q, hq_pos, ?_⟩; rw [hq_has.tprod_eq] at hl
    exact hl.congr_fun fun k ↦ by rw [show r.1 + 1 + k - 1 = r.1 + k by omega, Nat.add_sub_cancel]
  choose q hq_pos hq_has using hrung
  have hprod_all := (hasProd_zpow₀ htop (div_ne_zero Real.pi_ne_zero two_ne_zero)
    (M.factorial : ℤ)).mul (hasProd_prod (s := Finset.univ) fun r _ ↦
      hasProd_zpow₀ (hq_has r) (Rat.cast_ne_zero.mpr (hq_pos r).ne') (c r))
  let Q : ℚ := (1 / (2 : ℚ) ^ M.factorial) * ∏ r : Fin M, q r ^ c r
  have hQ_pos : 0 < Q := mul_pos (div_pos one_pos (pow_pos two_pos _))
    (Finset.prod_pos fun r _ ↦ zpow_pos (hq_pos r) _)
  refine ⟨Q.num.toNat, Q.den, Int.lt_toNat.mpr (by simpa using Rat.num_pos.mpr hQ_pos),
    Q.den_pos, ?_⟩
  have hrhs : (Real.pi / 2) ^ (M.factorial : ℤ) * ∏ r : Fin M, (q r : ℝ) ^ c r =
      (Q.num.toNat : ℝ) * Real.pi ^ M.factorial / (Q.den : ℝ) := by
    rw [show (Q.num.toNat : ℝ) = (Q.num : ℝ) by
        exact_mod_cast Int.toNat_of_nonneg (Rat.num_pos.mpr hQ_pos).le,
      mul_div_right_comm, show (Q.num : ℝ) / (Q.den : ℝ) = (Q : ℝ) by
        rw [← Rat.cast_intCast, ← Rat.cast_natCast, ← Rat.cast_div, Rat.num_div_den]]
    dsimp only [Q]
    rw [zpow_natCast, div_pow, div_eq_mul_inv, mul_comm (Real.pi ^ M.factorial)]; push_cast; ring
  rw [hrhs] at hprod_all; refine hprod_all.congr_fun fun k ↦ ?_
  have hw_ne : wallisBlock (M + 1) (k + 1) ≠ 0 := (wallisBlock_pos (M + 1) k).ne'
  have hprod_z : ∏ r : Fin M, (wallisBlock (M + 1) (k + 1) ^ Nat.choose (r.1 + k) r.1) ^ c r =
      wallisBlock (M + 1) (k + 1) ^ ∑ r : Fin M, c r * (Nat.choose (r.1 + k) r.1 : ℤ) := by
    simp_rw [← zpow_natCast (wallisBlock _ _), ← zpow_mul, mul_comm _ (c _)]
    exact prod_zpow_const hw_ne Finset.univ _
  rw [hprod_z]; conv_rhs =>
    rw [← zpow_natCast (wallisBlock _ _), ← zpow_mul, mul_comm _ (M.factorial : ℤ),
      ← zpow_add₀ hw_ne]
  rw [← hc k, ← Nat.cast_pow, zpow_natCast]

end Papers.arxiv_2608_29741
