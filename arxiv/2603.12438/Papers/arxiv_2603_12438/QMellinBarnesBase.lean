module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taro Kimura, "Determinantal formulas for
   Sklyanin-Whittaker integrals", arXiv:2603.12438 (v1), https://arxiv.org/abs/2603.12438.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_12438.RootData
public import Papers.arxiv_2603_12438.QSklyaninIntegral
public import Papers.arxiv_2603_12438.MellinBarnes
public import PaperLib.Analysis.QCalculus.Basic
public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Base-$q$ Logarithm, $q$-Pochhammer Shift Identities, and Basic Hypergeometric Convention

This module formalizes the base-$q$ logarithm, the $q$-Pochhammer negative-shift identities
(Eq. 4.7), and the Appendix A basic hypergeometric series convention (Eq. A.6) of Taro Kimura,
"Determinantal formulas for Sklyanin--Whittaker integrals" (`arXiv:2603.12438v1`).

## Main declarations

* `Papers.arxiv_2603_12438.logQ`, `Papers.arxiv_2603_12438.qPochhammerInf_zpow_neg_div_self`,
  `Papers.arxiv_2603_12438.qPochhammer_q_zpow_neg`,
  `Papers.arxiv_2603_12438.qPochhammerInf_mul_pow_div_self`: base-$q$ logarithm and
  $q$-Pochhammer shift identities (Eq. 4.7).
* `Papers.arxiv_2603_12438.kimuraBasicHypergeom`,
  `Papers.arxiv_2603_12438.kimuraBasicHypergeom_eq_basicHypergeom`: Appendix A basic
  hypergeometric series convention (Eq. A.6) and bridge to `QCalculus.basicHypergeom`.
* `Papers.arxiv_2603_12438.tsum_pi_det_row_eq_det_tsum`,
  `Papers.arxiv_2603_12438.phiSingleACoeff`,
  `Papers.arxiv_2603_12438.summable_norm_pow_mul_phiSingleACoeff`,
  `Papers.arxiv_2603_12438.ofReal_mul_zpow_cpow_logQ`,
  `Papers.arxiv_2603_12438.ofReal_mul_rpow_cpow_logQ`,
  `Papers.arxiv_2603_12438.choose_two_add_nat_eq_choose_two_succ`,
  `Papers.arxiv_2603_12438.cpow_zpow_eq`: multi-index determinant-sum commutation, positive-real
  branch laws, and absolute convergence bounds for $q$-Mellin--Barnes residue series.
-/

@[expose] public section

namespace Papers.arxiv_2603_12438

open Complex Finset
open scoped BigOperators

/-! ### Base-$q$ logarithm and $q$-Pochhammer shift identities (Eq. 4.7) -/

/-- Principal base-$q$ logarithm $\log_q x = \log x / \log q$. -/
noncomputable def logQ (q x : ℂ) : ℂ :=
  Complex.log x / Complex.log q

/-- Definitional unfolding of `logQ`. -/
theorem logQ_def (q x : ℂ) : logQ q x = Complex.log x / Complex.log q := rfl

/-- Fundamental identity $q^{\log_q x} = x$ for $x \neq 0$ and $\log q \neq 0$. -/
theorem cpow_logQ {q x : ℂ} (hq_log : Complex.log q ≠ 0) (hx : x ≠ 0) :
    q ^ (logQ q x) = x := by
  rw [logQ_def, Complex.cpow_def_of_ne_zero (fun h ↦ hq_log (by simp [h])),
    mul_div_cancel₀ _ hq_log, Complex.exp_log hx]

/-- Power identity $q^{c \log_q x} = x^c$ for $x \neq 0$ and $\log q \neq 0$. -/
theorem cpow_mul_logQ {q x : ℂ} (hq_log : Complex.log q ≠ 0) (hx : x ≠ 0) (c : ℂ) :
    q ^ (c * logQ q x) = x ^ c := by
  have hq0 : q ≠ 0 := fun h ↦ hq_log (by simp [h])
  rw [logQ_def, Complex.cpow_def_of_ne_zero hq0, Complex.cpow_def_of_ne_zero hx]
  congr 1; field_simp [hq_log]

/-- Integer power identity $q^{k \log_q x} = x^k$ for $k \in \mathbb{Z}$, $x \neq 0$, and
$\log q \neq 0$. -/
theorem cpow_int_mul_logQ {q x : ℂ} (hq_log : Complex.log q ≠ 0) (hx : x ≠ 0) (k : ℤ) :
    q ^ ((k : ℂ) * logQ q x) = x ^ k := by
  rw [cpow_mul_logQ hq_log hx (k : ℂ), Complex.cpow_intCast]

/-- Natural-number power identity $q^{m \log_q x} = x^m$ for $m \in \mathbb{N}$, $x \neq 0$, and
$\log q \neq 0$. -/
theorem cpow_nat_mul_logQ {q x : ℂ} (hq_log : Complex.log q ≠ 0) (hx : x ≠ 0) (m : ℕ) :
    q ^ ((m : ℂ) * logQ q x) = x ^ m := by
  simpa using cpow_int_mul_logQ hq_log hx (m : ℤ)

/-- Finite $q$-Pochhammer negative-shift identity:
$(w q^{-m}; q)_m = (-w)^m q^{-\binom{m+1}{2}} (q / w; q)_m$ for $q \neq 0$ and $w \neq 0$. -/
theorem qPochhammer_zpow_neg_eq {q w : ℂ} (hq₀ : q ≠ 0) (hw₀ : w ≠ 0) (m : ℕ) :
    TauCeti.qPochhammer (w * q ^ (-(m : ℤ))) q m =
      (-w) ^ m * q ^ (-(((m + 1).choose 2 : ℕ) : ℤ)) * TauCeti.qPochhammer (q / w) q m := by
  induction m generalizing w with
  | zero => simp
  | succ m ih =>
    have hsplit : w * q ^ (-((m + 1 : ℕ) : ℤ)) = (w * q⁻¹) * q ^ (-(m : ℤ)) := by
      rw [_root_.zpow_neg, zpow_natCast, _root_.zpow_neg, zpow_natCast, pow_succ, mul_inv]; ring
    rw [hsplit, TauCeti.qPochhammer_succ, ih (mul_ne_zero hw₀ (inv_ne_zero hq₀)),
      TauCeti.qPochhammer_succ_left (q / w) q m]
    have harg : q / (w * q⁻¹) = q / w * q := by field_simp [hq₀, hw₀]
    have hfac1 : (-(w * q⁻¹)) ^ m * (1 - w * q⁻¹ * q ^ (-(m : ℤ)) * q ^ m) =
        (-w) ^ (m + 1) * q ^ (-((m + 1 : ℕ) : ℤ)) * (1 - q / w) := by
      rw [_root_.zpow_neg, zpow_natCast, _root_.zpow_neg, zpow_natCast, mul_assoc (w * q⁻¹),
        inv_mul_cancel₀ (pow_ne_zero m hq₀), mul_one, neg_eq_neg_one_mul (w * q⁻¹), mul_pow,
        mul_pow, inv_pow, pow_succ (-w) m, pow_succ q m]
      field_simp [hq₀, hw₀]; ring
    have hcho : (((m + 1 + 1).choose 2 : ℕ) : ℤ) =
        (((m + 1).choose 2 : ℕ) : ℤ) + ((m + 1 : ℕ) : ℤ) := by
      rw [Nat.choose_succ_succ' (m + 1) 1, Nat.choose_one_right]; push_cast; ring
    rw [harg, hcho, neg_add, zpow_add₀ hq₀]
    calc ((-(w * q⁻¹)) ^ m * q ^ (-(((m + 1).choose 2 : ℕ) : ℤ)) *
            TauCeti.qPochhammer (q / w * q) q m) *
          (1 - w * q⁻¹ * q ^ (-(m : ℤ)) * q ^ m)
      _ = ((-(w * q⁻¹)) ^ m * (1 - w * q⁻¹ * q ^ (-(m : ℤ)) * q ^ m)) *
            q ^ (-(((m + 1).choose 2 : ℕ) : ℤ)) *
            TauCeti.qPochhammer (q / w * q) q m := by ring
      _ = _ := by rw [hfac1]; ring

/-- Quotient identity $(w q^{-m}; q)_\infty / (w; q)_\infty =
(-w)^m q^{-\binom{m+1}{2}} (q / w; q)_m$
for $\lVert q \rVert < 1$, $q \neq 0$, $w \neq 0$, and $(w; q)_\infty \neq 0$ (Eq. 4.7). -/
theorem qPochhammerInf_zpow_neg_div_self {q w : ℂ} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0) (hw₀ : w ≠ 0)
    (hw_inf : TauCeti.qPochhammerInf w q ≠ 0) (m : ℕ) :
    TauCeti.qPochhammerInf (w * q ^ (-(m : ℤ))) q / TauCeti.qPochhammerInf w q =
      (-w) ^ m * q ^ (-(((m + 1).choose 2 : ℕ) : ℤ)) * TauCeti.qPochhammer (q / w) q m := by
  have hshift := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (w * q ^ (-(m : ℤ))) m
  have hcancel : w * q ^ (-(m : ℤ)) * q ^ m = w := by
    rw [_root_.zpow_neg, zpow_natCast, mul_assoc, inv_mul_cancel₀ (pow_ne_zero m hq₀), mul_one]
  rw [hcancel] at hshift
  rw [hshift, mul_div_cancel_right₀ _ hw_inf, qPochhammer_zpow_neg_eq hq₀ hw₀ m]

/-- Residue denominator identity $(q^{-m}; q)_m = (-1)^m q^{-\binom{m+1}{2}} (q; q)_m$ for
$q \neq 0$ and $m \in \mathbb{N}$. -/
theorem qPochhammer_q_zpow_neg {q : ℂ} (hq₀ : q ≠ 0) (m : ℕ) :
    TauCeti.qPochhammer (q ^ (-(m : ℤ))) q m =
      (-1 : ℂ) ^ m * q ^ (-(((m + 1).choose 2 : ℕ) : ℤ)) * TauCeti.qPochhammer q q m := by
  simpa [div_self hq₀] using qPochhammer_zpow_neg_eq hq₀ one_ne_zero m

/-- Forward $q$-Pochhammer shift quotient $(w q^m; q)_\infty / (w; q)_\infty = ((w; q)_m)^{-1}$
for $\lVert q \rVert < 1$ and $(w; q)_\infty \neq 0$. -/
theorem qPochhammerInf_mul_pow_div_self {q w : ℂ} (hq : ‖q‖ < 1) {m : ℕ}
    (hw_inf : TauCeti.qPochhammerInf w q ≠ 0) :
    TauCeti.qPochhammerInf (w * q ^ m) q / TauCeti.qPochhammerInf w q =
      (TauCeti.qPochhammer w q m)⁻¹ := by
  have hshift := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq w m
  rw [hshift] at hw_inf ⊢
  have h1 := left_ne_zero_of_mul hw_inf
  have h2 := right_ne_zero_of_mul hw_inf
  field_simp [h1, h2]

/-! ### Appendix A Eq. (A.6): Basic hypergeometric series -/

/-- Kimura's Eq. (A.6) basic hypergeometric convention (without $(q; q)_m$ in the denominator),
related to Gasper--Rahman `QCalculus.basicHypergeom` by prepending `q` to upper parameters and
`0` to lower parameters. -/
noncomputable def kimuraBasicHypergeom {r s : ℕ} (a : Fin r → ℂ) (b : Fin s → ℂ)
    (q z : ℂ) : ℂ :=
  ∑' m : ℕ,
    ((-1 : ℂ) ^ m * q ^ (m.choose 2)) ^ ((s : ℤ) - r + 1) *
      ((∏ i : Fin r, TauCeti.qPochhammer (a i) q m) /
        (∏ j : Fin s, TauCeti.qPochhammer (b j) q m)) * z ^ m

/-- Bridge between `kimuraBasicHypergeom` (Eq. A.6) and standard Gasper--Rahman
`QCalculus.basicHypergeom` (which includes $(q; q)_m$ in the denominator, as used in Eqs. 4.6
and 4.16), obtained by prepending `q` to upper parameters and `0` to lower parameters when
$\lVert q \rVert < 1$. -/
theorem kimuraBasicHypergeom_eq_basicHypergeom {r s : ℕ} (a : Fin r → ℂ) (b : Fin s → ℂ)
    {q : ℂ} (hq : ‖q‖ < 1) (z : ℂ) :
    kimuraBasicHypergeom a b q z =
      QCalculus.basicHypergeom (Fin.cons q a) (Fin.cons (0 : ℂ) b) q z := by
  rw [kimuraBasicHypergeom, QCalculus.basicHypergeom_def]
  refine tsum_congr fun m ↦ ?_
  have hq_fin : TauCeti.qPochhammer q q m ≠ 0 := by
    rw [TauCeti.qPochhammer_ne_zero_iff]
    intro k _ hk
    have hlt := pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero k)
    rw [Nat.succ_eq_add_one] at hlt
    have h1 : ‖q * q ^ k‖ = ‖q‖ ^ (k + 1) := by
      rw [norm_mul, norm_pow, pow_succ']
    rw [hk, norm_one] at h1
    linarith
  rw [QCalculus.basicHypergeomTerm_def, Fin.prod_univ_succ, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, TauCeti.qPochhammer_zero_left, one_mul]
  have hexp : ((1 : ℤ) + ((s + 1 : ℕ) : ℤ) - ((r + 1 : ℕ) : ℤ)) = (s : ℤ) - r + 1 := by
    push_cast; ring
  rw [hexp, mul_div_mul_left _ _ hq_fin]; ring

/-! ### Determinant commutation, convergence bounds, and positive-real branch laws -/

/-- Product identity $(w q^{-m}; q)_\infty = (w; q)_\infty (-w)^m q^{-\binom{m+1}{2}} (q / w; q)_m$
for $\lVert q \rVert < 1$, $q \neq 0$, and $w \neq 0$. -/
theorem qPochhammerInf_zpow_neg_eq {q w : ℂ} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0) (hw₀ : w ≠ 0)
    (m : ℕ) :
    TauCeti.qPochhammerInf (w * q ^ (-(m : ℤ))) q =
      TauCeti.qPochhammerInf w q *
        ((-w) ^ m * q ^ (-(((m + 1).choose 2 : ℕ) : ℤ)) * TauCeti.qPochhammer (q / w) q m) := by
  have hshift := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (w * q ^ (-(m : ℤ))) m
  have hcancel : w * q ^ (-(m : ℤ)) * q ^ m = w := by
    rw [_root_.zpow_neg, zpow_natCast, mul_assoc, inv_mul_cancel₀ (pow_ne_zero m hq₀), mul_one]
  rw [hcancel] at hshift
  rw [hshift, qPochhammer_zpow_neg_eq hq₀ hw₀ m]; ring

/-- Commutation of multi-index `tsum` and determinant when row entries are absolutely
summable. -/
theorem tsum_pi_det_row_eq_det_tsum {n : ℕ} (f : Fin n → Fin n → ℕ → ℂ)
    (hf : ∀ i j : Fin n, Summable (fun k : ℕ ↦ ‖f i j k‖)) :
    (∑' m : Fin n → ℕ, (Matrix.of fun i j : Fin n ↦ f i j (m i)).det) =
      (Matrix.of fun i j : Fin n ↦ ∑' k : ℕ, f i j k).det := by
  have h1 : ∀ m : Fin n → ℕ,
      (Matrix.of fun i j : Fin n ↦ f i j (m i)).det =
        (Matrix.of fun j i : Fin n ↦ f i j (m i)).det := fun m ↦ by
    rw [← Matrix.det_transpose]; rfl
  have h2 :
      (Matrix.of fun i j : Fin n ↦ ∑' k : ℕ, f i j k).det =
        (Matrix.of fun j i : Fin n ↦ ∑' k : ℕ, f i j k).det := by
    rw [← Matrix.det_transpose]; rfl
  simp_rw [h1, h2]
  exact tsum_pi_det_eq_det_tsum (fun j i k ↦ f i j k) (fun j i ↦ hf i j)

/-- Absolute summability of a sequence eventually bounded in norm by $C R^m$ with
$0 \le R < 1$. -/
theorem summable_norm_of_eventually_le_geom {f : ℕ → ℂ} {C R : ℝ}
    (hR0 : 0 ≤ R) (hR1 : R < 1)
    (hev : ∀ᶠ m in Filter.atTop, ‖f m‖ ≤ C * R ^ m) :
    Summable (fun m : ℕ ↦ ‖f m‖) := by
  rw [Filter.eventually_atTop] at hev
  obtain ⟨M, hM⟩ := hev
  rw [← summable_nat_add_iff M]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    ((summable_geometric_of_lt_one hR0 hR1).mul_left (C * R ^ M))
  calc ‖f (k + M)‖ ≤ C * R ^ (k + M) := hM (k + M) (Nat.le_add_left M k)
    _ = C * R ^ M * R ^ k := by rw [pow_add]; ring

/-- Super-exponential quadratic $q$-factor bound $R^m \rho^{d \binom{m}{2}} \le (1/2)^m$ for
sufficiently large $m$ when $0 < \rho < 1$, $0 \le R$, and $1 \le d$. -/
theorem eventually_pow_mul_zpow_choose_two_le {ρ R : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hR0 : 0 ≤ R) {d : ℤ} (hd : 1 ≤ d) :
    ∀ᶠ m : ℕ in Filter.atTop, R ^ m * ρ ^ (d * (m.choose 2 : ℤ)) ≤ (1 / 2 : ℝ) ^ m := by
  have hε : 0 < 1 / (2 * (R + 1)) := by positivity
  have hρ_norm : ‖ρ‖ < 1 := by rwa [Real.norm_of_nonneg hρ0.le]
  have ht : Filter.Tendsto (fun K : ℕ ↦ ρ ^ K) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hρ_norm
  obtain ⟨K, hK⟩ := (ht.eventually (Iio_mem_nhds hε)).exists
  let p : ℕ := (d - 1).toNat
  have hd_eq : d = ((p + 1 : ℕ) : ℤ) := by omega
  rw [Filter.eventually_atTop]
  refine ⟨2 * K + 1, fun m hm ↦ ?_⟩
  have hcho : 2 * m.choose 2 = m * (m - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd
  have hm_mul : 2 * (K * m) ≤ m * (m - 1) := by
    calc 2 * (K * m) = m * (2 * K) := by ring
      _ ≤ m * (m - 1) := Nat.mul_le_mul_left m (by omega)
  have hKm : K * m ≤ m.choose 2 := by omega
  have hKm_p : K * m ≤ (p + 1) * m.choose 2 :=
    hKm.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos p))
  have hpow_le : ρ ^ (d * (m.choose 2 : ℤ)) ≤ (ρ ^ K) ^ m := by
    rw [hd_eq, ← Nat.cast_mul, zpow_natCast, ← pow_mul]
    exact pow_le_pow_of_le_one hρ0.le hρ1.le hKm_p
  have hRρ0 : 0 ≤ R * ρ ^ K := by positivity
  have hRρ_le : R * ρ ^ K ≤ 1 / 2 := by
    have h1 : R * ρ ^ K ≤ (R + 1) * ρ ^ K :=
      mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hρ0.le K)
    have h2 : (R + 1) * ρ ^ K ≤ (R + 1) * (1 / (2 * (R + 1))) :=
      mul_le_mul_of_nonneg_left hK.le (by positivity)
    have h3 : (R + 1) * (1 / (2 * (R + 1))) = (1 / 2 : ℝ) := by
      field_simp [(by positivity : R + 1 ≠ 0)]
    linarith
  calc R ^ m * ρ ^ (d * (m.choose 2 : ℤ))
    _ ≤ R ^ m * (ρ ^ K) ^ m := mul_le_mul_of_nonneg_left hpow_le (pow_nonneg hR0 m)
    _ = (R * ρ ^ K) ^ m := (mul_pow R (ρ ^ K) m).symm
    _ ≤ (1 / 2 : ℝ) ^ m := by gcongr

/-- Multiplicativity of principal-branch complex powers on positive real factors. -/
theorem ofReal_mul_cpow_of_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (s : ℂ) :
    (((x * y : ℝ) : ℂ)) ^ s = (x : ℂ) ^ s * (y : ℂ) ^ s := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (mul_pos hx hy).ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'),
    ← Complex.ofReal_log (mul_pos hx hy).le, ← Complex.ofReal_log hx.le,
    ← Complex.ofReal_log hy.le, Real.log_mul hx.ne' hy.ne', Complex.ofReal_add, add_mul,
    Complex.exp_add]

/-- Natural-power law $((x : \mathbb{C})^k)^s = ((x : \mathbb{C})^s)^k$ for $0 < x$. -/
theorem ofReal_pow_cpow_of_pos {x : ℝ} (hx : 0 < x) (k : ℕ) (s : ℂ) :
    (((x : ℂ) ^ k) ^ s) = ((x : ℂ) ^ s) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hcast : ((x : ℂ) ^ (k + 1)) = (((x ^ k * x : ℝ) : ℂ)) := by
      push_cast; rw [pow_succ]
    have hcast2 : (((x ^ k : ℝ) : ℂ)) = (x : ℂ) ^ k := by push_cast; rfl
    rw [hcast, ofReal_mul_cpow_of_pos (pow_pos hx k) hx, hcast2, ih, pow_succ]

/-- Integer-power law $((x : \mathbb{C})^e)^s = ((x : \mathbb{C})^s)^e$ for $0 < x$. -/
theorem ofReal_zpow_cpow_of_pos {x : ℝ} (hx : 0 < x) (e : ℤ) (s : ℂ) :
    (((x : ℂ) ^ e) ^ s) = ((x : ℂ) ^ s) ^ e := by
  rcases e with k | k
  · simpa using ofReal_pow_cpow_of_pos hx k s
  · have hpk : 0 < x ^ (k + 1) := pow_pos hx (k + 1)
    have hinv_pos : 0 < (x ^ (k + 1))⁻¹ := inv_pos.mpr hpk
    have hprod : ((((x ^ (k + 1))⁻¹ : ℝ) : ℂ) ^ s) * ((((x ^ (k + 1) : ℝ) : ℂ)) ^ s) = 1 := by
      rw [← ofReal_mul_cpow_of_pos hinv_pos hpk s, inv_mul_cancel₀ hpk.ne',
        Complex.ofReal_one, Complex.one_cpow]
    have hcast_inv : ((x : ℂ) ^ Int.negSucc k) = ((((x ^ (k + 1))⁻¹ : ℝ) : ℂ)) := by
      rw [zpow_negSucc]; push_cast; rfl
    have hcast_pow : ((((x ^ (k + 1) : ℝ) : ℂ))) = (x : ℂ) ^ (k + 1) := by push_cast; rfl
    have hne : (((x : ℂ) ^ s) ^ (k + 1)) ≠ 0 :=
      pow_ne_zero (k + 1)
        ((Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne') s).symm ▸
          Complex.exp_ne_zero _)
    rw [hcast_inv, zpow_negSucc]
    rw [hcast_pow, ofReal_pow_cpow_of_pos hx (k + 1) s] at hprod
    exact mul_right_cancel₀ hne (hprod.trans (inv_mul_cancel₀ hne).symm)

/-- For $0 < q < 1$, the principal logarithm $\log(q : \mathbb{C})$ is nonzero. -/
theorem log_ofReal_ne_zero_of_lt_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Complex.log (q : ℂ) ≠ 0 := by
  rw [← Complex.ofReal_log hq0.le]
  exact Complex.ofReal_ne_zero.mpr (Real.log_neg hq0 hq1).ne

/-- Positive-real branch law $((z q^e)^{\log_q a} = z^{\log_q a} a^e)$ for $0 < q < 1$,
$0 < a$, $0 < z$, and $e \in \mathbb{Z}$. -/
theorem ofReal_mul_zpow_cpow_logQ {q a z : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a)
    (hz0 : 0 < z) (e : ℤ) :
    ((z : ℂ) * (q : ℂ) ^ e) ^ (logQ (q : ℂ) (a : ℂ)) =
      (z : ℂ) ^ (logQ (q : ℂ) (a : ℂ)) * (a : ℂ) ^ e := by
  have hqe_pos : 0 < q ^ e := by
    rcases e with k | k
    · exact pow_pos hq0 k
    · exact zpow_negSucc q k ▸ inv_pos.mpr (pow_pos hq0 (k + 1))
  have hcast : ((z : ℂ) * (q : ℂ) ^ e) = (((z * q ^ e : ℝ) : ℂ)) := by
    rcases e with k | k <;> simp [zpow_negSucc]
  have hcast_q : (((q ^ e : ℝ) : ℂ)) = (q : ℂ) ^ e := by
    rcases e with k | k <;> simp [zpow_negSucc]
  rw [hcast, ofReal_mul_cpow_of_pos hz0 hqe_pos, hcast_q,
    ofReal_zpow_cpow_of_pos hq0 e,
    cpow_logQ (log_ofReal_ne_zero_of_lt_one hq0 hq1) (Complex.ofReal_ne_zero.mpr ha0.ne')]

/-- Real-exponent branch law $((z q^r)^{\log_q a} = z^{\log_q a} a^r)$ for $0 < q < 1$,
$0 < a$, $0 < z$, and $r \in \mathbb{R}$. -/
theorem ofReal_mul_rpow_cpow_logQ {q a z : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a)
    (hz0 : 0 < z) (r_exp : ℝ) :
    ((z : ℂ) * (q : ℂ) ^ (r_exp : ℂ)) ^ (logQ (q : ℂ) (a : ℂ)) =
      (z : ℂ) ^ (logQ (q : ℂ) (a : ℂ)) * (a : ℂ) ^ (r_exp : ℂ) := by
  have hqr_pos : 0 < q ^ r_exp := Real.rpow_pos_of_pos hq0 r_exp
  have hq_log : Complex.log (q : ℂ) ≠ 0 := log_ofReal_ne_zero_of_lt_one hq0 hq1
  have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha0.ne'
  rw [← Complex.ofReal_cpow hq0.le r_exp, ← Complex.ofReal_mul,
    ofReal_mul_cpow_of_pos hz0 hqr_pos]
  congr 1
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hqr_pos.ne'),
    ← Complex.ofReal_log hqr_pos.le, Real.log_rpow hq0 r_exp, Complex.ofReal_mul,
    Complex.ofReal_log hq0.le]
  have hexp : (r_exp : ℂ) * Complex.log (q : ℂ) * logQ (q : ℂ) (a : ℂ) =
      Complex.log (q : ℂ) * ((r_exp : ℂ) * logQ (q : ℂ) (a : ℂ)) := by ring
  rw [hexp, ← Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hq0.ne'),
    cpow_mul_logQ hq_log ha_ne (r_exp : ℂ)]

/-- Positive-real half-integer branch law $(a q^k)^{-1/2} = a^{-1/2} (q^{1/2})^{-k}$ for
$0 < q$, $0 < a$, and $k \in \mathbb{N}$. -/
theorem ofReal_mul_pow_cpow_neg_half {q a : ℝ} (hq0 : 0 < q) (ha0 : 0 < a) (k : ℕ) :
    ((a : ℂ) * (q : ℂ) ^ k) ^ (-(1 / 2 : ℂ)) =
      (a : ℂ) ^ (-(1 / 2 : ℂ)) * ((q : ℂ) ^ ((1 : ℂ) / 2)) ^ (-(k : ℤ)) := by
  have hcast : ((a : ℂ) * (q : ℂ) ^ k) = (((a * q ^ k : ℝ) : ℂ)) := by push_cast; rfl
  have hcast_q : (((q ^ k : ℝ) : ℂ)) = (q : ℂ) ^ k := by push_cast; rfl
  rw [hcast, ofReal_mul_cpow_of_pos ha0 (pow_pos hq0 k), hcast_q,
    ofReal_pow_cpow_of_pos hq0 k, _root_.zpow_neg, zpow_natCast, ← inv_pow]
  congr 1; congr 1
  rw [Complex.cpow_neg, one_div]

/-- Elementary exponential bound $\lVert (u; q)_m \rVert \le (1 + \lVert u \rVert)^m$ for
$\lVert q \rVert < 1$. -/
theorem norm_qPochhammer_le_pow {u q : ℂ} (hq : ‖q‖ < 1) (m : ℕ) :
    ‖TauCeti.qPochhammer u q m‖ ≤ (1 + ‖u‖) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [TauCeti.qPochhammer_succ, norm_mul, pow_succ]
    refine mul_le_mul ih ?_ (norm_nonneg _) (by positivity)
    calc ‖1 - u * q ^ m‖ ≤ ‖(1 : ℂ)‖ + ‖u * q ^ m‖ := norm_sub_le 1 _
      _ = 1 + ‖u‖ * ‖q‖ ^ m := by rw [norm_one, norm_mul, norm_pow]
      _ ≤ 1 + ‖u‖ * 1 := by
          gcongr; exact pow_le_one₀ (norm_nonneg q) hq.le
      _ = 1 + ‖u‖ := by ring

/-- Uniform norm bound on finite products of negatively shifted infinite $q$-Pochhammer
factors $\prod_{\beta \in S} (w_\beta q^{-m}; q)_\infty$. -/
theorem norm_prod_qPochhammerInf_zpow_neg_le {ι : Type*} (S : Finset ι) {q : ℂ}
    (hq : ‖q‖ < 1) (hq₀ : q ≠ 0) (w : ι → ℂ) (m : ℕ) :
    ‖∏ β ∈ S, TauCeti.qPochhammerInf (w β * q ^ (-(m : ℤ))) q‖ ≤
      (∏ β ∈ S, max 1 ‖TauCeti.qPochhammerInf (w β) q‖) *
        (∏ β ∈ S, max 1 (‖w β‖ * (1 + ‖q / w β‖))) ^ m *
        ‖q‖ ^ (-((S.card : ℤ) * (((m + 1).choose 2 : ℕ) : ℤ))) := by
  have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq₀
  have hfactor : ∀ β ∈ S,
      ‖TauCeti.qPochhammerInf (w β * q ^ (-(m : ℤ))) q‖ ≤
        max 1 ‖TauCeti.qPochhammerInf (w β) q‖ *
          (max 1 (‖w β‖ * (1 + ‖q / w β‖))) ^ m *
          ‖q‖ ^ (-(((m + 1).choose 2 : ℕ) : ℤ)) := by
    intro β _
    by_cases hw : w β = 0
    · have hL : ‖TauCeti.qPochhammerInf (w β * q ^ (-(m : ℤ))) q‖ = 1 := by
        rw [hw, zero_mul, TauCeti.qPochhammerInf_zero_left, norm_one]
      rw [hL]
      have h1 : (1 : ℝ) ≤ max 1 ‖TauCeti.qPochhammerInf (w β) q‖ := le_max_left _ _
      have h2 : (1 : ℝ) ≤ (max 1 (‖w β‖ * (1 + ‖q / w β‖))) ^ m :=
        one_le_pow₀ (le_max_left _ _)
      have h3 : (1 : ℝ) ≤ ‖q‖ ^ (-(((m + 1).choose 2 : ℕ) : ℤ)) := by
        rw [_root_.zpow_neg, zpow_natCast, ← one_div,
          le_div_iff₀ (pow_pos hq_pos _), one_mul]
        exact pow_le_one₀ hq_pos.le hq.le
      calc (1 : ℝ) = 1 * 1 * 1 := by ring
        _ ≤ _ := mul_le_mul (mul_le_mul h1 h2 zero_le_one (by positivity))
            h3 zero_le_one (by positivity)
    · rw [qPochhammerInf_zpow_neg_eq hq hq₀ hw m, norm_mul, norm_mul, norm_mul,
        norm_pow, norm_neg, norm_zpow]
      have hp := norm_qPochhammer_le_pow (u := q / w β) hq m
      have hbase_le : ‖w β‖ ^ m * ‖TauCeti.qPochhammer (q / w β) q m‖ ≤
          (max 1 (‖w β‖ * (1 + ‖q / w β‖))) ^ m := by
        calc ‖w β‖ ^ m * ‖TauCeti.qPochhammer (q / w β) q m‖
          _ ≤ ‖w β‖ ^ m * (1 + ‖q / w β‖) ^ m :=
              mul_le_mul_of_nonneg_left hp (pow_nonneg (norm_nonneg _) m)
          _ = (‖w β‖ * (1 + ‖q / w β‖)) ^ m := (mul_pow _ _ m).symm
          _ ≤ (max 1 (‖w β‖ * (1 + ‖q / w β‖))) ^ m := by
              have h0 : 0 ≤ ‖w β‖ * (1 + ‖q / w β‖) := by positivity
              have hle : ‖w β‖ * (1 + ‖q / w β‖) ≤ max 1 (‖w β‖ * (1 + ‖q / w β‖)) :=
                le_max_right _ _
              gcongr
      have hinf_le : ‖TauCeti.qPochhammerInf (w β) q‖ ≤
          max 1 ‖TauCeti.qPochhammerInf (w β) q‖ := le_max_right _ _
      have hzpow_nn : 0 ≤ ‖q‖ ^ (-(((m + 1).choose 2 : ℕ) : ℤ)) := zpow_nonneg hq_pos.le _
      calc ‖TauCeti.qPochhammerInf (w β) q‖ *
            (‖w β‖ ^ m * ‖q‖ ^ (-(((m + 1).choose 2 : ℕ) : ℤ)) *
              ‖TauCeti.qPochhammer (q / w β) q m‖)
        _ = ‖TauCeti.qPochhammerInf (w β) q‖ *
              (‖w β‖ ^ m * ‖TauCeti.qPochhammer (q / w β) q m‖) *
              ‖q‖ ^ (-(((m + 1).choose 2 : ℕ) : ℤ)) := by ring
        _ ≤ _ := mul_le_mul
            (mul_le_mul hinf_le hbase_le (by positivity) (by positivity))
            le_rfl hzpow_nn (by positivity)
  have hprod_le :
      (∏ β ∈ S, ‖TauCeti.qPochhammerInf (w β * q ^ (-(m : ℤ))) q‖) ≤
        ∏ β ∈ S, (max 1 ‖TauCeti.qPochhammerInf (w β) q‖ *
          (max 1 (‖w β‖ * (1 + ‖q / w β‖))) ^ m *
          ‖q‖ ^ (-(((m + 1).choose 2 : ℕ) : ℤ))) := by
    gcongr with β hβ
    exact hfactor β hβ
  calc ‖∏ β ∈ S, TauCeti.qPochhammerInf (w β * q ^ (-(m : ℤ))) q‖
    _ = ∏ β ∈ S, ‖TauCeti.qPochhammerInf (w β * q ^ (-(m : ℤ))) q‖ := Complex.norm_prod _ _
    _ ≤ ∏ β ∈ S, (max 1 ‖TauCeti.qPochhammerInf (w β) q‖ *
          (max 1 (‖w β‖ * (1 + ‖q / w β‖))) ^ m *
          ‖q‖ ^ (-(((m + 1).choose 2 : ℕ) : ℤ))) := hprod_le
    _ = (∏ β ∈ S, max 1 ‖TauCeti.qPochhammerInf (w β) q‖) *
          (∏ β ∈ S, max 1 (‖w β‖ * (1 + ‖q / w β‖))) ^ m *
          ‖q‖ ^ (-((S.card : ℤ) * (((m + 1).choose 2 : ℕ) : ℤ))) := by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_const,
          ← zpow_natCast (‖q‖ ^ (-(((m + 1).choose 2 : ℕ) : ℤ))) S.card, ← _root_.zpow_mul]
        congr 2; ring

/-- Finite-product continuity along `Filter.atTop` on $\mathbb{C}$. -/
theorem tendsto_finset_prod_nat {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℂ) (l : ι → ℂ)
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (l i))) :
    Filter.Tendsto (fun N : ℕ ↦ ∏ i ∈ s, f i N) Filter.atTop (nhds (∏ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### Single-variable $q$-Mellin--Barnes residue coefficients and absolute convergence -/

/-- $m$-th residue coefficient in the single-variable $q$-Mellin--Barnes integral
$\varphi^{(\kappa)}_\alpha(z)$ at $x = a_\alpha q^m$ (Eqs. 4.4 & 4.8). -/
noncomputable def phiSingleACoeff {r s : ℕ} (q : ℂ) (a : Fin r → ℂ) (b : Fin s → ℂ)
    (α : Fin r) (κ : ℤ) (m : ℕ) : ℂ :=
  (q ^ ((κ : ℤ) * (m.choose 2 : ℤ)) * (a α * q ^ ((1 : ℂ) / 2)) ^ ((κ : ℤ) * (m : ℤ))) /
      (TauCeti.qPochhammer (q ^ (-(m : ℤ))) q m * TauCeti.qPochhammerInf q q) *
    ((∏ β : Fin s, TauCeti.qPochhammerInf (b β * (a α)⁻¹ * q ^ (-(m : ℤ))) q) /
      (∏ β ∈ Finset.univ.erase α,
        TauCeti.qPochhammerInf (a β * (a α)⁻¹ * q ^ (-(m : ℤ))) q))

/-- Definitional unfolding of `phiSingleACoeff`. -/
theorem phiSingleACoeff_def {r s : ℕ} (q : ℂ) (a : Fin r → ℂ) (b : Fin s → ℂ)
    (α : Fin r) (κ : ℤ) (m : ℕ) :
    phiSingleACoeff q a b α κ m =
      (q ^ ((κ : ℤ) * (m.choose 2 : ℤ)) * (a α * q ^ ((1 : ℂ) / 2)) ^ ((κ : ℤ) * (m : ℤ))) /
          (TauCeti.qPochhammer (q ^ (-(m : ℤ))) q m * TauCeti.qPochhammerInf q q) *
        ((∏ β : Fin s, TauCeti.qPochhammerInf (b β * (a α)⁻¹ * q ^ (-(m : ℤ))) q) /
          (∏ β ∈ Finset.univ.erase α,
            TauCeti.qPochhammerInf (a β * (a α)⁻¹ * q ^ (-(m : ℤ))) q)) := rfl

/-- Canonical order-preserving embedding `Fin (r - 1) ↪ Fin r` skipping `α`. -/
def finEraseEmbQ {r : ℕ} (α : Fin r) : Fin (r - 1) ↪ Fin r :=
  (Fin.succAboveEmb (α.cast (Nat.succ_pred_eq_of_pos α.pos).symm)).trans
    (Fin.castOrderIso (Nat.succ_pred_eq_of_pos α.pos)).toEquiv.toEmbedding

/-- Definitional unfolding of `finEraseEmbQ`. -/
theorem finEraseEmbQ_def {r : ℕ} (α : Fin r) :
    finEraseEmbQ α =
      (Fin.succAboveEmb (α.cast (Nat.succ_pred_eq_of_pos α.pos).symm)).trans
        (Fin.castOrderIso (Nat.succ_pred_eq_of_pos α.pos)).toEquiv.toEmbedding := rfl

/-- `finEraseEmbQ α j` never hits `α`. -/
theorem finEraseEmbQ_ne {r : ℕ} (α : Fin r) (j : Fin (r - 1)) : finEraseEmbQ α j ≠ α := by
  intro h
  have h1 := congrArg (Fin.cast (Nat.succ_pred_eq_of_pos α.pos).symm) h
  have h2 : (α.cast (Nat.succ_pred_eq_of_pos α.pos).symm).succAbove j =
      α.cast (Nat.succ_pred_eq_of_pos α.pos).symm := by
    simp [finEraseEmbQ] at h1
  exact Fin.succAbove_ne _ j h2

/-- Product over `Fin (r - 1)` along `finEraseEmbQ α` equals product over `Finset.univ.erase α`. -/
theorem prod_finEraseEmbQ_eq_prod_erase {r : ℕ} (α : Fin r) (f : Fin r → ℂ) :
    (∏ j : Fin (r - 1), f (finEraseEmbQ α j)) = ∏ β ∈ Finset.univ.erase α, f β := by
  rw [← Finset.prod_map Finset.univ (finEraseEmbQ α) f]
  refine Finset.prod_congr ?_ (fun _ _ ↦ rfl)
  ext β
  simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨finEraseEmbQ_ne α j, trivial⟩
  · rintro ⟨hne, _⟩
    let β' : Fin ((r - 1) + 1) := β.cast (Nat.succ_pred_eq_of_pos α.pos).symm
    let α' : Fin ((r - 1) + 1) := α.cast (Nat.succ_pred_eq_of_pos α.pos).symm
    have hne' : β' ≠ α' := fun h ↦ hne (by
      have := congrArg (Fin.cast (Nat.succ_pred_eq_of_pos α.pos)) h
      simpa [β', α'] using this)
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hne'
    refine ⟨j, ?_⟩
    simp only [finEraseEmbQ, Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
    change (α'.succAbove j).cast (Nat.succ_pred_eq_of_pos α.pos) = β
    rw [hj]
    simp [β']

/-- Pascal identity $\binom{m}{2} + m = \binom{m+1}{2}$ in $\mathbb{Z}$. -/
theorem choose_two_add_nat_eq_choose_two_succ (m : ℕ) :
    ((m.choose 2 : ℕ) : ℤ) + (m : ℤ) = (((m + 1).choose 2 : ℕ) : ℤ) := by
  rw [Nat.choose_succ_succ' m 1, Nat.choose_one_right]; push_cast; ring

/-- Integer power of a complex power $(x^y)^k = x^{y k}$ for $x \neq 0$ and $k \in \mathbb{Z}$. -/
theorem cpow_zpow_eq (x : ℂ) (hx : x ≠ 0) (y : ℂ) (k : ℤ) :
    (x ^ y) ^ k = x ^ (y * (k : ℂ)) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [zpow_add₀ ((Complex.cpow_def_of_ne_zero hx _).symm ▸ Complex.exp_ne_zero _),
      ih, zpow_one, ← Complex.cpow_add _ _ hx]
    congr 1; push_cast; ring
  | pred k ih =>
    rw [zpow_sub₀ ((Complex.cpow_def_of_ne_zero hx _).symm ▸ Complex.exp_ne_zero _),
      ih, zpow_one, ← Complex.cpow_sub _ _ hx]
    congr 1; push_cast; ring

private lemma prod_erase_qPochhammerInf_zpow_neg_eq {r : ℕ} {q : ℂ} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0)
    (a : Fin r → ℂ) (α : Fin r) (ha₀ : ∀ β : Fin r, a β ≠ 0) (m : ℕ) :
    (∏ β ∈ Finset.univ.erase α,
        TauCeti.qPochhammerInf (a β * (a α)⁻¹ * q ^ (-(m : ℤ))) q) =
      (∏ β ∈ Finset.univ.erase α, TauCeti.qPochhammerInf (a β / a α) q) *
        (-1 : ℂ) ^ ((r - 1) * m) *
        ((∏ β : Fin r, a β) / (a α) ^ r) ^ m *
        (q ^ (-(((m + 1).choose 2 : ℕ) : ℤ))) ^ (r - 1) *
        ∏ j : Fin (r - 1), TauCeti.qPochhammer (q * a α / a (finEraseEmbQ α j)) q m := by
  have haα : a α ≠ 0 := ha₀ α
  have h1_le_r : 1 ≤ r := Nat.succ_le_of_lt α.pos
  have hstep : ∀ β ∈ Finset.univ.erase α,
      TauCeti.qPochhammerInf (a β * (a α)⁻¹ * q ^ (-(m : ℤ))) q =
        TauCeti.qPochhammerInf (a β / a α) q *
          ((-(a β * (a α)⁻¹)) ^ m * q ^ (-(((m + 1).choose 2 : ℕ) : ℤ)) *
            TauCeti.qPochhammer (q * a α / a β) q m) := by
    intro β _
    have haw : a β * (a α)⁻¹ ≠ 0 := mul_ne_zero (ha₀ β) (inv_ne_zero haα)
    have hq_step := qPochhammerInf_zpow_neg_eq hq hq₀ haw m
    have harg1 : a β * (a α)⁻¹ = a β / a α := (div_eq_mul_inv _ _).symm
    have harg2 : q / (a β / a α) = q * a α / a β := by field_simp [haα, ha₀ β]
    rw [harg1] at hq_step
    rw [harg2] at hq_step
    simp only [harg1]
    rw [hq_step]
  rw [Finset.prod_congr rfl hstep]
  simp only [Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ α), Finset.card_univ, Fintype.card_fin]
  have herase_prod : (∏ β ∈ Finset.univ.erase α, a β) * a α = ∏ β : Fin r, a β :=
    Finset.prod_erase_mul Finset.univ a (Finset.mem_univ α)
  have hneg_prod : (∏ β ∈ Finset.univ.erase α, (-(a β * (a α)⁻¹)) ^ m) =
      (-1 : ℂ) ^ ((r - 1) * m) * ((∏ β : Fin r, a β) / (a α) ^ r) ^ m := by
    have h1 : ∀ β ∈ Finset.univ.erase α,
        (-(a β * (a α)⁻¹)) ^ m = (-1 : ℂ) ^ m * (a β * (a α)⁻¹) ^ m :=
      fun β _ ↦ by rw [neg_eq_neg_one_mul, mul_pow]
    rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ α), Finset.card_univ, Fintype.card_fin,
      Finset.prod_pow, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ α), Finset.card_univ, Fintype.card_fin,
      ← pow_mul, mul_comm m (r - 1)]
    have hratio : (∏ β ∈ Finset.univ.erase α, a β) * ((a α)⁻¹) ^ (r - 1) =
        (∏ β : Fin r, a β) / (a α) ^ r := by
      rw [← herase_prod]
      field_simp [haα]
      have hr_pow : a α ^ r = a α ^ (r - 1) * a α := by
        conv_lhs => rw [show r = (r - 1) + 1 by omega]
        rw [pow_succ]
      rw [hr_pow, one_div, ← mul_assoc, mul_assoc _ ((a α)⁻¹ ^ (r - 1)),
        ← mul_pow, inv_mul_cancel₀ haα, one_pow, mul_one]
    rw [hratio]
  rw [hneg_prod,
    prod_finEraseEmbQ_eq_prod_erase α (fun β ↦ TauCeti.qPochhammer (q * a α / a β) q m)]
  ring

/-- Factoring `phiSingleACoeff` into infinite prefactor times finite $q$-Pochhammer ratios
without requiring $(b_\beta / a_\alpha; q)_\infty \neq 0$. -/
theorem phiSingleACoeff_eq_pochhammer_of_ne_zero {r s : ℕ} {q : ℂ} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0)
    (a : Fin r → ℂ) (b : Fin s → ℂ) (α : Fin r) (κ : ℤ)
    (ha₀ : ∀ β : Fin r, a β ≠ 0) (hb₀ : ∀ β : Fin s, b β ≠ 0)
    (ha_inf : ∀ β ∈ Finset.univ.erase α, TauCeti.qPochhammerInf (a β * (a α)⁻¹) q ≠ 0)
    (ha_inf_opp : ∀ β ∈ Finset.univ.erase α, TauCeti.qPochhammerInf (q * a α / a β) q ≠ 0)
    (m : ℕ) :
    phiSingleACoeff q a b α κ m =
      ((∏ β : Fin s, TauCeti.qPochhammerInf (b β / a α) q) /
          (TauCeti.qPochhammerInf q q *
            ∏ β ∈ Finset.univ.erase α, TauCeti.qPochhammerInf (a β / a α) q)) *
        ((-1 : ℂ) ^ m * q ^ (m.choose 2)) ^ (κ + (r : ℤ) - s) *
        (((-1 : ℂ) ^ κ * ((∏ β : Fin s, b β) / (∏ β : Fin r, a β)) *
            (a α) ^ (κ + (r : ℤ) - s) * q ^ ((κ : ℂ) / 2 + ((r : ℤ) - s : ℤ))) ^ m) *
        ((∏ β : Fin s, TauCeti.qPochhammer (q * a α / b β) q m) /
          (TauCeti.qPochhammer q q m *
            ∏ j : Fin (r - 1), TauCeti.qPochhammer (q * a α / a (finEraseEmbQ α j)) q m)) := by
  have haα : a α ≠ 0 := ha₀ α
  have h1_le_r : 1 ≤ r := Nat.succ_le_of_lt α.pos
  have hq_euler : TauCeti.qPochhammerInf q q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hq_fin : TauCeti.qPochhammer q q m ≠ 0 :=
    QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq m
  have hnum_b :
      (∏ β : Fin s, TauCeti.qPochhammerInf (b β * (a α)⁻¹ * q ^ (-(m : ℤ))) q) =
        (∏ β : Fin s, TauCeti.qPochhammerInf (b β / a α) q) *
          (-1 : ℂ) ^ (s * m) *
          ((∏ β : Fin s, b β) / (a α) ^ s) ^ m *
          (q ^ (-(((m + 1).choose 2 : ℕ) : ℤ))) ^ s *
          ∏ β : Fin s, TauCeti.qPochhammer (q * a α / b β) q m := by
    have hstep : ∀ β : Fin s,
        TauCeti.qPochhammerInf (b β * (a α)⁻¹ * q ^ (-(m : ℤ))) q =
          TauCeti.qPochhammerInf (b β / a α) q *
            ((-(b β * (a α)⁻¹)) ^ m * q ^ (-(((m + 1).choose 2 : ℕ) : ℤ)) *
              TauCeti.qPochhammer (q * a α / b β) q m) := by
      intro β
      have hbw : b β * (a α)⁻¹ ≠ 0 := mul_ne_zero (hb₀ β) (inv_ne_zero haα)
      have hq_step := qPochhammerInf_zpow_neg_eq hq hq₀ hbw m
      have harg1 : b β * (a α)⁻¹ = b β / a α := (div_eq_mul_inv _ _).symm
      have harg2 : q / (b β / a α) = q * a α / b β := by field_simp [haα, hb₀ β]
      rw [harg1] at hq_step
      rw [harg2] at hq_step
      simp only [harg1]
      rw [hq_step]
    rw [Finset.prod_congr rfl fun β _ ↦ hstep β]
    simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hneg_prod : (∏ β : Fin s, (-(b β * (a α)⁻¹)) ^ m) =
        (-1 : ℂ) ^ (s * m) * ((∏ β : Fin s, b β) / (a α) ^ s) ^ m := by
      have h1 : ∀ β : Fin s, (-(b β * (a α)⁻¹)) ^ m = (-1 : ℂ) ^ m * (b β * (a α)⁻¹) ^ m :=
        fun β ↦ by rw [neg_eq_neg_one_mul, mul_pow]
      rw [Finset.prod_congr rfl fun β _ ↦ h1 β, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, Finset.prod_pow, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm m s,
        div_eq_mul_inv, inv_pow]
    rw [hneg_prod]; ring
  have hden_a := prod_erase_qPochhammerInf_zpow_neg_eq hq hq₀ a α ha₀ m
  have hden_q : TauCeti.qPochhammer (q ^ (-(m : ℤ))) q m =
      (-1 : ℂ) ^ m * q ^ (-(((m + 1).choose 2 : ℕ) : ℤ)) * TauCeti.qPochhammer q q m :=
    qPochhammer_q_zpow_neg hq₀ m
  have ha_inf_prod :
      (∏ β ∈ Finset.univ.erase α, TauCeti.qPochhammerInf (a β / a α) q) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun β hβ ↦ by
      rw [div_eq_mul_inv]; exact ha_inf β hβ
  have ha_fin_prod :
      (∏ j : Fin (r - 1), TauCeti.qPochhammer (q * a α / a (finEraseEmbQ α j)) q m) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ h0 ↦ by
      apply ha_inf_opp (finEraseEmbQ α j)
        (Finset.mem_erase.mpr ⟨finEraseEmbQ_ne α j, Finset.mem_univ _⟩)
      rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq _ m, h0, zero_mul]
  have hA_prod : (∏ β : Fin r, a β) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun β _ ↦ ha₀ β
  have hq_half : (q ^ ((1 : ℂ) / 2)) ^ ((κ : ℤ) * (m : ℤ)) = (q ^ ((κ : ℂ) / 2)) ^ m := by
    rw [← zpow_natCast (q ^ ((κ : ℂ) / 2)), cpow_zpow_eq q hq₀, cpow_zpow_eq q hq₀]
    congr 1; push_cast; ring
  have ha_pow : (a α) ^ ((κ : ℤ) * (m : ℤ)) = ((a α) ^ κ) ^ m := by
    rw [← zpow_natCast, _root_.zpow_mul]
  rw [phiSingleACoeff, hnum_b, hden_a, hden_q]
  have hq_choose : q ^ ((κ : ℤ) * (m.choose 2 : ℤ)) *
      ((q ^ (-(((m + 1).choose 2 : ℕ) : ℤ))) ^ s /
        ((q ^ (-(((m + 1).choose 2 : ℕ) : ℤ))) ^ (r - 1) *
          q ^ (-(((m + 1).choose 2 : ℕ) : ℤ)))) *
      (q ^ ((κ : ℂ) / 2)) ^ m =
      (q ^ (m.choose 2)) ^ (κ + (r : ℤ) - s) *
        (q ^ ((κ : ℂ) / 2 + ((r : ℤ) - s : ℤ))) ^ m := by
    have hq_zpow : ((q ^ (-(((m + 1).choose 2 : ℕ) : ℤ))) ^ s /
        ((q ^ (-(((m + 1).choose 2 : ℕ) : ℤ))) ^ (r - 1) *
          q ^ (-(((m + 1).choose 2 : ℕ) : ℤ)))) =
        q ^ (((r : ℤ) - s) * (((m + 1).choose 2 : ℕ) : ℤ)) := by
      rw [← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul,
        ← zpow_add₀ hq₀, ← zpow_sub₀ hq₀]
      congr 1
      have hr1 : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
      rw [hr1]; ring
    have hq_c1 : q ^ ((κ : ℤ) * (m.choose 2 : ℤ)) *
        q ^ (((r : ℤ) - s) * (((m + 1).choose 2 : ℕ) : ℤ)) =
        q ^ ((κ + (r : ℤ) - s) * (m.choose 2 : ℤ)) * (q ^ ((r : ℤ) - s)) ^ m := by
      rw [← choose_two_add_nat_eq_choose_two_succ m, mul_add, zpow_add₀ hq₀, ← mul_assoc,
        ← zpow_add₀ hq₀, ← zpow_natCast (q ^ ((r : ℤ) - s)) m, ← _root_.zpow_mul]
      congr 2; ring
    have hq_c2 : (q ^ ((κ : ℂ) / 2)) ^ m * (q ^ (((r : ℤ) - s : ℤ))) ^ m =
        (q ^ ((κ : ℂ) / 2 + ((r : ℤ) - s : ℤ))) ^ m := by
      rw [← mul_pow, ← Complex.cpow_intCast q ((r : ℤ) - s),
        ← Complex.cpow_add _ _ hq₀]
    calc q ^ ((κ : ℤ) * (m.choose 2 : ℤ)) *
          ((q ^ (-(((m + 1).choose 2 : ℕ) : ℤ))) ^ s /
            ((q ^ (-(((m + 1).choose 2 : ℕ) : ℤ))) ^ (r - 1) *
              q ^ (-(((m + 1).choose 2 : ℕ) : ℤ)))) *
          (q ^ ((κ : ℂ) / 2)) ^ m
      _ = (q ^ ((κ : ℤ) * (m.choose 2 : ℤ)) *
            q ^ (((r : ℤ) - s) * (((m + 1).choose 2 : ℕ) : ℤ))) *
            (q ^ ((κ : ℂ) / 2)) ^ m := by rw [hq_zpow]
      _ = q ^ ((κ + (r : ℤ) - s) * (m.choose 2 : ℤ)) *
            ((q ^ ((κ : ℂ) / 2)) ^ m * (q ^ (((r : ℤ) - s : ℤ))) ^ m) := by rw [hq_c1]; ring
      _ = (q ^ (m.choose 2)) ^ (κ + (r : ℤ) - s) *
            (q ^ ((κ : ℂ) / 2 + ((r : ℤ) - s : ℤ))) ^ m := by
          rw [hq_c2, mul_comm (κ + (r : ℤ) - s), _root_.zpow_mul, zpow_natCast]
  have hsign : (-1 : ℂ) ^ (s * m) / ((-1 : ℂ) ^ ((r - 1) * m) * (-1 : ℂ) ^ m) *
      ((-1 : ℂ) ^ κ) ^ m = ((-1 : ℂ) ^ m) ^ (κ + (r : ℤ) - s) := by
    have hneg1 : (-1 : ℂ) ≠ 0 := by norm_num
    have hden_s : (-1 : ℂ) ^ ((r - 1) * m) * (-1 : ℂ) ^ m = (-1 : ℂ) ^ (r * m) := by
      rw [← pow_add]; congr 1
      calc (r - 1) * m + m = ((r - 1) + 1) * m := by ring
        _ = r * m := by rw [Nat.sub_add_cancel h1_le_r]
    rw [hden_s, ← zpow_natCast (-1 : ℂ) (s * m), ← zpow_natCast (-1 : ℂ) (r * m),
      ← zpow_sub₀ hneg1, ← zpow_natCast ((-1 : ℂ) ^ κ) m, ← _root_.zpow_mul,
      ← zpow_add₀ hneg1, ← zpow_natCast (-1 : ℂ) m, ← _root_.zpow_mul]
    have heven : (-1 : ℂ) ^ (2 * ((r * m - s * m : ℤ))) = 1 := by
      rw [_root_.zpow_mul]; norm_num
    calc (-1 : ℂ) ^ (((s * m : ℕ) : ℤ) - ((r * m : ℕ) : ℤ) + κ * (m : ℤ))
      _ = (-1 : ℂ) ^ ((((r * m : ℕ) : ℤ) - ((s * m : ℕ) : ℤ) + κ * (m : ℤ)) +
            (-(2 * ((r * m - s * m : ℤ))))) := by congr 1; push_cast; ring
      _ = (-1 : ℂ) ^ (((r * m : ℕ) : ℤ) - ((s * m : ℕ) : ℤ) + κ * (m : ℤ)) *
            ((-1 : ℂ) ^ (2 * ((r * m - s * m : ℤ))))⁻¹ := by
          rw [zpow_add₀ hneg1, _root_.zpow_neg]
      _ = (-1 : ℂ) ^ ((m : ℤ) * (κ + (r : ℤ) - s)) := by
          rw [heven, inv_one, mul_one]; congr 1; push_cast; ring
  have ha_ratio : (((∏ β : Fin s, b β) / (a α) ^ s) ^ m /
      ((∏ β : Fin r, a β) / (a α) ^ r) ^ m) * ((a α) ^ κ) ^ m =
      (((∏ β : Fin s, b β) / (∏ β : Fin r, a β)) * (a α) ^ (κ + (r : ℤ) - s)) ^ m := by
    rw [← div_pow, ← mul_pow]
    congr 1
    rw [zpow_sub₀ haα, zpow_add₀ haα, zpow_natCast, zpow_natCast]
    field_simp [haα, hA_prod]
  have hneg1_m_ne : ((-1 : ℂ) ^ κ) ^ m ≠ 0 := pow_ne_zero m (zpow_ne_zero κ (by norm_num))
  have hsign' : (-1 : ℂ) ^ (s * m) / ((-1 : ℂ) ^ ((r - 1) * m) * (-1 : ℂ) ^ m) =
      ((-1 : ℂ) ^ m) ^ (κ + (r : ℤ) - s) * (((-1 : ℂ) ^ κ) ^ m)⁻¹ := by
    rw [← hsign, mul_inv_cancel_right₀ hneg1_m_ne]
  have hneg1_inv : (((-1 : ℂ) ^ κ) ^ m)⁻¹ = ((-1 : ℂ) ^ κ) ^ m := by
    rw [← inv_pow]; congr 1
    rcases Int.even_or_odd κ with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [← two_mul, _root_.zpow_mul]; norm_num
    · rw [zpow_add₀ (by norm_num), zpow_one, _root_.zpow_mul]; norm_num
  rw [mul_zpow]
  calc (q ^ ((κ : ℤ) * (m.choose 2 : ℤ)) *
          ((a α) ^ ((κ : ℤ) * (m : ℤ)) * (q ^ ((1 : ℂ) / 2)) ^ ((κ : ℤ) * (m : ℤ)))) /
        ((-1 : ℂ) ^ m * q ^ (-(((m + 1).choose 2 : ℕ) : ℤ)) * TauCeti.qPochhammer q q m *
          TauCeti.qPochhammerInf q q) *
        (((∏ β : Fin s, TauCeti.qPochhammerInf (b β / a α) q) *
            (-1 : ℂ) ^ (s * m) * ((∏ β : Fin s, b β) / (a α) ^ s) ^ m *
            (q ^ (-(((m + 1).choose 2 : ℕ) : ℤ))) ^ s *
            ∏ β : Fin s, TauCeti.qPochhammer (q * a α / b β) q m) /
          ((∏ β ∈ Finset.univ.erase α, TauCeti.qPochhammerInf (a β / a α) q) *
            (-1 : ℂ) ^ ((r - 1) * m) * ((∏ β : Fin r, a β) / (a α) ^ r) ^ m *
            (q ^ (-(((m + 1).choose 2 : ℕ) : ℤ))) ^ (r - 1) *
            ∏ j : Fin (r - 1), TauCeti.qPochhammer (q * a α / a (finEraseEmbQ α j)) q m))
    _ = ((∏ β : Fin s, TauCeti.qPochhammerInf (b β / a α) q) /
          (TauCeti.qPochhammerInf q q *
            ∏ β ∈ Finset.univ.erase α, TauCeti.qPochhammerInf (a β / a α) q)) *
        ((-1 : ℂ) ^ (s * m) / ((-1 : ℂ) ^ ((r - 1) * m) * (-1 : ℂ) ^ m)) *
        ((((∏ β : Fin s, b β) / (a α) ^ s) ^ m /
          ((∏ β : Fin r, a β) / (a α) ^ r) ^ m) * ((a α) ^ κ) ^ m) *
        (q ^ ((κ : ℤ) * (m.choose 2 : ℤ)) *
          ((q ^ (-(((m + 1).choose 2 : ℕ) : ℤ))) ^ s /
            ((q ^ (-(((m + 1).choose 2 : ℕ) : ℤ))) ^ (r - 1) *
              q ^ (-(((m + 1).choose 2 : ℕ) : ℤ)))) *
          (q ^ ((κ : ℂ) / 2)) ^ m) *
        ((∏ β : Fin s, TauCeti.qPochhammer (q * a α / b β) q m) /
          (TauCeti.qPochhammer q q m *
            ∏ j : Fin (r - 1), TauCeti.qPochhammer (q * a α / a (finEraseEmbQ α j)) q m)) := by
        rw [hq_half, ha_pow]
        field_simp [hq_euler, hq_fin, ha_inf_prod, ha_fin_prod, hq₀, haα, hA_prod]
    _ = _ := by
        rw [hsign', hneg1_inv, ha_ratio, hq_choose, mul_pow, mul_pow,
          mul_zpow ((-1 : ℂ) ^ m) (q ^ m.choose 2) (κ + (r : ℤ) - s)]
        simp only [div_eq_mul_inv]
        ring

/-- Factoring `phiSingleACoeff` into infinite prefactor times finite $q$-Pochhammer ratios. -/
theorem phiSingleACoeff_eq_pochhammer {r s : ℕ} {q : ℂ} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0)
    (a : Fin r → ℂ) (b : Fin s → ℂ) (α : Fin r) (κ : ℤ)
    (ha₀ : ∀ β : Fin r, a β ≠ 0) (hb₀ : ∀ β : Fin s, b β ≠ 0)
    (ha_inf : ∀ β ∈ Finset.univ.erase α, TauCeti.qPochhammerInf (a β * (a α)⁻¹) q ≠ 0)
    (ha_inf_opp : ∀ β ∈ Finset.univ.erase α, TauCeti.qPochhammerInf (q * a α / a β) q ≠ 0)
    (_hb_inf : ∀ β : Fin s, TauCeti.qPochhammerInf (b β * (a α)⁻¹) q ≠ 0)
    (m : ℕ) :
    phiSingleACoeff q a b α κ m =
      ((∏ β : Fin s, TauCeti.qPochhammerInf (b β / a α) q) /
          (TauCeti.qPochhammerInf q q *
            ∏ β ∈ Finset.univ.erase α, TauCeti.qPochhammerInf (a β / a α) q)) *
        ((-1 : ℂ) ^ m * q ^ (m.choose 2)) ^ (κ + (r : ℤ) - s) *
        (((-1 : ℂ) ^ κ * ((∏ β : Fin s, b β) / (∏ β : Fin r, a β)) *
            (a α) ^ (κ + (r : ℤ) - s) * q ^ ((κ : ℂ) / 2 + ((r : ℤ) - s : ℤ))) ^ m) *
        ((∏ β : Fin s, TauCeti.qPochhammer (q * a α / b β) q m) /
          (TauCeti.qPochhammer q q m *
            ∏ j : Fin (r - 1), TauCeti.qPochhammer (q * a α / a (finEraseEmbQ α j)) q m)) :=
  phiSingleACoeff_eq_pochhammer_of_ne_zero hq hq₀ a b α κ ha₀ hb₀ ha_inf ha_inf_opp m

/-- Genuine absolute summability of $v^m \varphi^{(\kappa')}_{\alpha, m}$ under the
convergence condition $s - r < \kappa'$ (all $v \in \mathbb{C}$) or $\kappa' = s - r$ inside
the basic hypergeometric convergence disk. -/
theorem summable_norm_pow_mul_phiSingleACoeff {r s : ℕ} {q : ℂ}
    (hq : ‖q‖ < 1) (hq₀ : q ≠ 0)
    (a : Fin r → ℂ) (b : Fin s → ℂ) (α : Fin r) (κ' : ℤ) (v : ℂ)
    (ha₀ : ∀ β : Fin r, a β ≠ 0)
    (hconv : (s : ℤ) - r < κ' ∨
      (κ' = (s : ℤ) - r ∧
        ‖((∏ β : Fin s, b β) / (∏ β : Fin r, a β)) *
          q ^ (((r : ℂ) - s) / 2) * v‖ < 1)) :
    Summable fun m : ℕ ↦ ‖v ^ m * phiSingleACoeff q a b α κ' m‖ := by
  have haα : a α ≠ 0 := ha₀ α
  have h1_le_r : 1 ≤ r := Nat.succ_le_of_lt α.pos
  have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq₀
  by_cases ha_inf : ∀ β ∈ Finset.univ.erase α, TauCeti.qPochhammerInf (a β * (a α)⁻¹) q ≠ 0
  swap
  · push Not at ha_inf
    obtain ⟨β₀, hβ₀, h0⟩ := ha_inf
    have hzero : ∀ m : ℕ, ‖v ^ m * phiSingleACoeff q a b α κ' m‖ = 0 := fun m ↦ by
      have hfac0 : TauCeti.qPochhammerInf (a β₀ * (a α)⁻¹ * q ^ (-(m : ℤ))) q = 0 := by
        have hshift := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq
          (a β₀ * (a α)⁻¹ * q ^ (-(m : ℤ))) m
        have hc : a β₀ * (a α)⁻¹ * q ^ (-(m : ℤ)) * q ^ m = a β₀ * (a α)⁻¹ := by
          rw [_root_.zpow_neg, zpow_natCast, mul_assoc,
            inv_mul_cancel₀ (pow_ne_zero m hq₀), mul_one]
        rw [hc, h0, mul_zero] at hshift
        exact hshift
      rw [phiSingleACoeff_def, Finset.prod_eq_zero hβ₀ hfac0, div_zero, mul_zero, mul_zero,
        norm_zero]
    simp_rw [hzero]
    exact summable_zero
  by_cases ha_inf_opp : ∀ β ∈ Finset.univ.erase α, TauCeti.qPochhammerInf (q * a α / a β) q ≠ 0
  swap
  · push Not at ha_inf_opp
    obtain ⟨β₀, hβ₀, h0⟩ := ha_inf_opp
    have hex_k : ∃ k₀ : ℕ, (q * a α / a β₀) * q ^ k₀ = 1 := by
      by_contra hno
      push Not at hno
      exact TauCeti.qPochhammerInf_ne_zero hq hno h0
    obtain ⟨k₀, hk₀⟩ := hex_k
    refine summable_norm_of_eventually_le_geom (C := 0) (R := 0) le_rfl zero_lt_one ?_
    rw [Filter.eventually_atTop]
    refine ⟨k₀ + 1, fun m hm ↦ ?_⟩
    have hp0 : TauCeti.qPochhammer (q * a α / a β₀) q m = 0 :=
      TauCeti.qPochhammer_eq_zero_iff.mpr ⟨k₀, by omega, hk₀⟩
    have hfac0 : TauCeti.qPochhammerInf (a β₀ * (a α)⁻¹ * q ^ (-(m : ℤ))) q = 0 := by
      have haw : a β₀ * (a α)⁻¹ ≠ 0 := mul_ne_zero (ha₀ β₀) (inv_ne_zero haα)
      rw [qPochhammerInf_zpow_neg_eq hq hq₀ haw m,
        show q / (a β₀ * (a α)⁻¹) = q * a α / a β₀ by field_simp [haα, ha₀ β₀],
        hp0, mul_zero, mul_zero]
    rw [phiSingleACoeff_def, Finset.prod_eq_zero hβ₀ hfac0, div_zero, mul_zero, mul_zero,
      norm_zero]
    positivity
  let D_fin : ℕ → ℂ := fun m ↦
    TauCeti.qPochhammer q q m *
      ∏ j : Fin (r - 1), TauCeti.qPochhammer (q * a α / a (finEraseEmbQ α j)) q m
  let L_den : ℂ :=
    TauCeti.qPochhammerInf q q *
      ∏ j : Fin (r - 1), TauCeti.qPochhammerInf (q * a α / a (finEraseEmbQ α j)) q
  have hq_euler : TauCeti.qPochhammerInf q q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hL_den_ne : L_den ≠ 0 := by
    refine mul_ne_zero hq_euler ?_
    rw [prod_finEraseEmbQ_eq_prod_erase α
      (fun β ↦ TauCeti.qPochhammerInf (q * a α / a β) q)]
    exact Finset.prod_ne_zero_iff.mpr ha_inf_opp
  have ht_den : Filter.Tendsto D_fin Filter.atTop (nhds L_den) :=
    (TauCeti.tendsto_qPochhammer hq q).mul
      (tendsto_finset_prod_nat Finset.univ _ _ fun j _ ↦
        TauCeti.tendsto_qPochhammer hq _)
  have hL_pos : 0 < ‖L_den‖ := norm_pos_iff.mpr hL_den_ne
  have hev_den : ∀ᶠ m in Filter.atTop, ‖L_den‖ / 2 ≤ ‖D_fin m‖ :=
    ht_den.norm.eventually (le_mem_nhds (half_lt_self hL_pos))
  by_cases hb₀ : ∀ β : Fin s, b β ≠ 0
  · let N_fin : ℕ → ℂ := fun m ↦
      ∏ β : Fin s, TauCeti.qPochhammer (q * a α / b β) q m
    let L_num : ℂ :=
      ∏ β : Fin s, TauCeti.qPochhammerInf (q * a α / b β) q
    have ht_num : Filter.Tendsto N_fin Filter.atTop (nhds L_num) :=
      tendsto_finset_prod_nat Finset.univ _ _ fun β _ ↦
        TauCeti.tendsto_qPochhammer hq _
    have hev_num : ∀ᶠ m in Filter.atTop, ‖N_fin m‖ < ‖L_num‖ + 1 :=
      ht_num.norm.eventually (Iio_mem_nhds (by linarith))
    let C_inf : ℂ :=
      (∏ β : Fin s, TauCeti.qPochhammerInf (b β / a α) q) /
        (TauCeti.qPochhammerInf q q *
          ∏ β ∈ Finset.univ.erase α, TauCeti.qPochhammerInf (a β / a α) q)
    let Z_base : ℂ :=
      (-1 : ℂ) ^ κ' * ((∏ β : Fin s, b β) / (∏ β : Fin r, a β)) *
        (a α) ^ (κ' + (r : ℤ) - s) * q ^ ((κ' : ℂ) / 2 + ((r : ℤ) - s : ℤ))
    let M₀ : ℝ := ‖C_inf‖ * ((‖L_num‖ + 1) / (‖L_den‖ / 2))
    have hev_poch : ∀ᶠ m in Filter.atTop,
        ‖v ^ m * phiSingleACoeff q a b α κ' m‖ ≤
          M₀ * (‖Z_base * v‖ ^ m * ‖q‖ ^ ((κ' + (r : ℤ) - s) * (m.choose 2 : ℤ))) := by
      filter_upwards [hev_num, hev_den] with m hm_num hm_den
      rw [phiSingleACoeff_eq_pochhammer_of_ne_zero hq hq₀ a b α κ' ha₀ hb₀ ha_inf ha_inf_opp m]
      change ‖v ^ m * (C_inf * ((-1 : ℂ) ^ m * q ^ (m.choose 2)) ^ (κ' + (r : ℤ) - s) *
        Z_base ^ m * (N_fin m / D_fin m))‖ ≤ _
      have hrearr : v ^ m * (C_inf * ((-1 : ℂ) ^ m * q ^ (m.choose 2)) ^ (κ' + (r : ℤ) - s) *
          Z_base ^ m * (N_fin m / D_fin m)) =
          C_inf * (N_fin m / D_fin m) * ((Z_base * v) ^ m *
            ((-1 : ℂ) ^ m * q ^ (m.choose 2)) ^ (κ' + (r : ℤ) - s)) := by
        rw [mul_pow]; ring
      have hquad_norm : ‖((-1 : ℂ) ^ m * q ^ (m.choose 2)) ^ (κ' + (r : ℤ) - s)‖ =
          ‖q‖ ^ ((κ' + (r : ℤ) - s) * (m.choose 2 : ℤ)) := by
        rw [mul_zpow, norm_mul, norm_zpow, norm_pow, norm_neg, norm_one, one_pow, one_zpow,
          one_mul, norm_zpow, norm_pow, ← zpow_natCast ‖q‖ (m.choose 2), ← _root_.zpow_mul,
          mul_comm]
      have hdiv_le : ‖N_fin m / D_fin m‖ ≤ (‖L_num‖ + 1) / (‖L_den‖ / 2) := by
        rw [norm_div]
        calc ‖N_fin m‖ / ‖D_fin m‖
          _ ≤ (‖L_num‖ + 1) / ‖D_fin m‖ :=
              div_le_div_of_nonneg_right hm_num.le (norm_nonneg _)
          _ ≤ (‖L_num‖ + 1) / (‖L_den‖ / 2) :=
              div_le_div_of_nonneg_left (by positivity) (half_pos hL_pos) hm_den
      rw [hrearr, norm_mul, norm_mul, norm_mul, norm_pow, hquad_norm]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hdiv_le (norm_nonneg C_inf)) (by positivity)
    rcases hconv with hgt | ⟨heq, hlt⟩
    · refine summable_norm_of_eventually_le_geom (C := M₀) (R := 1 / 2)
        (by norm_num) (by norm_num) ?_
      have hev_q := eventually_pow_mul_zpow_choose_two_le hq_pos hq
        (norm_nonneg (Z_base * v)) (by omega : 1 ≤ κ' + (r : ℤ) - s)
      filter_upwards [hev_poch, hev_q] with m hm1 hm2
      exact hm1.trans (mul_le_mul_of_nonneg_left hm2 (by positivity))
    · have hZv_eq : ‖Z_base * v‖ =
          ‖((∏ β : Fin s, b β) / (∏ β : Fin r, a β)) *
            q ^ (((r : ℂ) - s) / 2) * v‖ := by
        dsimp only [Z_base]
        have hexp0 : κ' + (r : ℤ) - s = 0 := by omega
        have hq_exp : (κ' : ℂ) / 2 + (((r : ℤ) - s : ℤ) : ℂ) = (((r : ℂ) - s) / 2) := by
          rw [heq]; push_cast; ring
        rw [hexp0, zpow_zero, mul_one, hq_exp,
          show (-1 : ℂ) ^ κ' * ((∏ β : Fin s, b β) / (∏ β : Fin r, a β)) *
              q ^ (((r : ℂ) - s) / 2) * v =
            (-1 : ℂ) ^ κ' * (((∏ β : Fin s, b β) / (∏ β : Fin r, a β)) *
              q ^ (((r : ℂ) - s) / 2) * v) by ring,
          norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
      refine summable_norm_of_eventually_le_geom (C := M₀) (R := ‖Z_base * v‖)
        (norm_nonneg _) (hZv_eq.trans_lt hlt) ?_
      filter_upwards [hev_poch] with m hm1
      have hexp0 : (κ' + (r : ℤ) - s) * (m.choose 2 : ℤ) = 0 := by
        rw [show κ' + (r : ℤ) - s = 0 by omega, zero_mul]
      rw [hexp0, zpow_zero, mul_one] at hm1
      exact hm1
  · push Not at hb₀
    obtain ⟨β₀, hβ₀_zero⟩ := hb₀
    have h1_le_s : 1 ≤ s := Nat.succ_le_of_lt β₀.pos
    have hd1 : 1 ≤ κ' + (r : ℤ) - s + 1 := by
      rcases hconv with h | ⟨h, _⟩ <;> omega
    let S_b : Finset (Fin s) := Finset.univ.erase β₀
    have hSb_card : S_b.card = s - 1 := by
      simp [S_b, Finset.card_erase_of_mem (Finset.mem_univ β₀)]
    let C_B : ℝ := ∏ β ∈ S_b, max 1 ‖TauCeti.qPochhammerInf (b β * (a α)⁻¹) q‖
    let R_B : ℝ := ∏ β ∈ S_b, max 1 (‖b β * (a α)⁻¹‖ * (1 + ‖q / (b β * (a α)⁻¹)‖))
    have hC_B_nn : 0 ≤ C_B := Finset.prod_nonneg fun _ _ ↦ by positivity
    have hR_B_nn : 0 ≤ R_B := Finset.prod_nonneg fun _ _ ↦ by positivity
    have hC_A_ne :
        TauCeti.qPochhammerInf q q *
          (∏ β ∈ Finset.univ.erase α, TauCeti.qPochhammerInf (a β / a α) q) ≠ 0 :=
      mul_ne_zero hq_euler (Finset.prod_ne_zero_iff.mpr fun β hβ ↦ by
        rw [div_eq_mul_inv]; exact ha_inf β hβ)
    let C_A : ℝ := ‖TauCeti.qPochhammerInf q q *
      ∏ β ∈ Finset.univ.erase α, TauCeti.qPochhammerInf (a β / a α) q‖
    have hC_A_pos : 0 < C_A := norm_pos_iff.mpr hC_A_ne
    have hR_A_ne : (∏ β : Fin r, a β) / (a α) ^ r ≠ 0 :=
      div_ne_zero (Finset.prod_ne_zero_iff.mpr fun β _ ↦ ha₀ β) (pow_ne_zero r haα)
    let R_A : ℝ := ‖(∏ β : Fin r, a β) / (a α) ^ r‖
    have hR_A_pos : 0 < R_A := norm_pos_iff.mpr hR_A_ne
    let R_tot : ℝ :=
      ‖v‖ * ‖(a α * q ^ ((1 : ℂ) / 2)) ^ κ'‖ * R_B / R_A * ‖q‖ ^ ((r : ℤ) - s + 1)
    let C_tot : ℝ := C_B / (C_A * (‖L_den‖ / 2))
    have hR_tot_nn : 0 ≤ R_tot :=
      mul_nonneg
        (div_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hR_B_nn) hR_A_pos.le)
        (zpow_nonneg hq_pos.le _)
    have hC_tot_nn : 0 ≤ C_tot := div_nonneg hC_B_nn (mul_pos hC_A_pos (half_pos hL_pos)).le
    have hev_q := eventually_pow_mul_zpow_choose_two_le hq_pos hq hR_tot_nn hd1
    refine summable_norm_of_eventually_le_geom (C := C_tot) (R := 1 / 2)
      (by norm_num) (by norm_num) ?_
    filter_upwards [hev_den, hev_q] with m hm_den hm_q
    have hnum_eq :
        (∏ β : Fin s, TauCeti.qPochhammerInf (b β * (a α)⁻¹ * q ^ (-(m : ℤ))) q) =
          ∏ β ∈ S_b, TauCeti.qPochhammerInf ((b β * (a α)⁻¹) * q ^ (-(m : ℤ))) q := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ β₀),
        hβ₀_zero, zero_mul, zero_mul, TauCeti.qPochhammerInf_zero_left, one_mul]
    have hnum_le :
        ‖∏ β : Fin s, TauCeti.qPochhammerInf (b β * (a α)⁻¹ * q ^ (-(m : ℤ))) q‖ ≤
          C_B * R_B ^ m * ‖q‖ ^ (-(((s - 1 : ℕ) : ℤ) * (((m + 1).choose 2 : ℕ) : ℤ))) := by
      rw [hnum_eq]
      simpa only [hSb_card] using
        norm_prod_qPochhammerInf_zpow_neg_le S_b hq hq₀ (fun β ↦ b β * (a α)⁻¹) m
    have hden_a := prod_erase_qPochhammerInf_zpow_neg_eq hq hq₀ a α ha₀ m
    have hden_norm :
        ‖(TauCeti.qPochhammer (q ^ (-(m : ℤ))) q m * TauCeti.qPochhammerInf q q) *
            ∏ β ∈ Finset.univ.erase α,
              TauCeti.qPochhammerInf (a β * (a α)⁻¹ * q ^ (-(m : ℤ))) q‖ =
          C_A * R_A ^ m * ‖q‖ ^ (-((r : ℤ) * (((m + 1).choose 2 : ℕ) : ℤ))) * ‖D_fin m‖ := by
      have h_eq :
          (TauCeti.qPochhammer (q ^ (-(m : ℤ))) q m * TauCeti.qPochhammerInf q q) *
              (∏ β ∈ Finset.univ.erase α,
                TauCeti.qPochhammerInf (a β * (a α)⁻¹ * q ^ (-(m : ℤ))) q) =
            (TauCeti.qPochhammerInf q q *
                ∏ β ∈ Finset.univ.erase α, TauCeti.qPochhammerInf (a β / a α) q) *
              ((-1 : ℂ) ^ (m + (r - 1) * m)) *
              (((∏ β : Fin r, a β) / (a α) ^ r) ^ m) *
              (q ^ (-((r : ℤ) * (((m + 1).choose 2 : ℕ) : ℤ)))) *
              D_fin m := by
        rw [qPochhammer_q_zpow_neg hq₀ m, hden_a]
        dsimp only [D_fin]
        have hq_r : q ^ (-(((m + 1).choose 2 : ℕ) : ℤ)) *
            (q ^ (-(((m + 1).choose 2 : ℕ) : ℤ))) ^ (r - 1) =
            q ^ (-((r : ℤ) * (((m + 1).choose 2 : ℕ) : ℤ))) := by
          rw [← zpow_natCast (q ^ _), ← _root_.zpow_mul, ← zpow_add₀ hq₀]
          congr 1; rw [Nat.cast_sub h1_le_r, Nat.cast_one]; ring
        have hs_r : (-1 : ℂ) ^ m * (-1 : ℂ) ^ ((r - 1) * m) =
            (-1 : ℂ) ^ (m + (r - 1) * m) :=
          (pow_add (-1 : ℂ) m ((r - 1) * m)).symm
        calc ((-1 : ℂ) ^ m * q ^ (-(((m + 1).choose 2 : ℕ) : ℤ)) * TauCeti.qPochhammer q q m *
                TauCeti.qPochhammerInf q q) *
              ((∏ β ∈ Finset.univ.erase α, TauCeti.qPochhammerInf (a β / a α) q) *
                (-1 : ℂ) ^ ((r - 1) * m) * ((∏ β : Fin r, a β) / (a α) ^ r) ^ m *
                (q ^ (-(((m + 1).choose 2 : ℕ) : ℤ))) ^ (r - 1) *
                ∏ j : Fin (r - 1), TauCeti.qPochhammer (q * a α / a (finEraseEmbQ α j)) q m)
          _ = (TauCeti.qPochhammerInf q q *
                ∏ β ∈ Finset.univ.erase α, TauCeti.qPochhammerInf (a β / a α) q) *
              ((-1 : ℂ) ^ m * (-1 : ℂ) ^ ((r - 1) * m)) *
              (((∏ β : Fin r, a β) / (a α) ^ r) ^ m) *
              (q ^ (-(((m + 1).choose 2 : ℕ) : ℤ)) *
                (q ^ (-(((m + 1).choose 2 : ℕ) : ℤ))) ^ (r - 1)) *
              (TauCeti.qPochhammer q q m *
                ∏ j : Fin (r - 1),
                  TauCeti.qPochhammer (q * a α / a (finEraseEmbQ α j)) q m) := by
            ring
          _ = _ := by rw [hs_r, hq_r]
      rw [h_eq, norm_mul, norm_mul, norm_mul, norm_mul,
        norm_pow, norm_neg, norm_one, one_pow, mul_one, norm_pow, norm_zpow]
    have hpre_norm :
        ‖q ^ (κ' * (m.choose 2 : ℤ)) * (a α * q ^ ((1 : ℂ) / 2)) ^ (κ' * (m : ℤ))‖ =
          ‖q‖ ^ (κ' * (m.choose 2 : ℤ)) * ‖(a α * q ^ ((1 : ℂ) / 2)) ^ κ'‖ ^ m := by
      rw [norm_mul, norm_zpow, _root_.zpow_mul (a α * q ^ ((1 : ℂ) / 2)) κ' (m : ℤ),
        zpow_natCast, norm_pow]
    have hq_comb :
        ‖q‖ ^ (κ' * (m.choose 2 : ℤ)) *
          ‖q‖ ^ (-(((s - 1 : ℕ) : ℤ) * (((m + 1).choose 2 : ℕ) : ℤ))) /
          ‖q‖ ^ (-((r : ℤ) * (((m + 1).choose 2 : ℕ) : ℤ))) =
        (‖q‖ ^ ((r : ℤ) - s + 1)) ^ m *
          ‖q‖ ^ ((κ' + (r : ℤ) - s + 1) * (m.choose 2 : ℤ)) := by
      rw [← zpow_add₀ hq_pos.ne', ← zpow_sub₀ hq_pos.ne',
        ← zpow_natCast (‖q‖ ^ ((r : ℤ) - s + 1)) m, ← _root_.zpow_mul,
        ← zpow_add₀ hq_pos.ne', ← choose_two_add_nat_eq_choose_two_succ m,
        Nat.cast_sub h1_le_s, Nat.cast_one]
      congr 1; ring
    have hD_pos : 0 < ‖D_fin m‖ := (half_pos hL_pos).trans_le hm_den
    have hq_r_pos : 0 < ‖q‖ ^ (-((r : ℤ) * (((m + 1).choose 2 : ℕ) : ℤ))) := by
      rw [_root_.zpow_neg, ← Nat.cast_mul, zpow_natCast]
      exact inv_pos.mpr (pow_pos hq_pos _)
    have hden_pos : 0 < C_A * R_A ^ m * ‖q‖ ^ (-((r : ℤ) * (((m + 1).choose 2 : ℕ) : ℤ))) :=
      mul_pos (mul_pos hC_A_pos (pow_pos hR_A_pos m)) hq_r_pos
    have hpre_nn : 0 ≤ ‖q‖ ^ (κ' * (m.choose 2 : ℤ)) * ‖(a α * q ^ ((1 : ℂ) / 2)) ^ κ'‖ ^ m :=
      mul_nonneg (zpow_nonneg hq_pos.le _) (pow_nonneg (norm_nonneg _) m)
    have hnum_rhs_nn :
        0 ≤ C_B * R_B ^ m * ‖q‖ ^ (-(((s - 1 : ℕ) : ℤ) * (((m + 1).choose 2 : ℕ) : ℤ))) :=
      mul_nonneg (mul_nonneg hC_B_nn (pow_nonneg hR_B_nn m)) (zpow_nonneg hq_pos.le _)
    rw [phiSingleACoeff_def, div_mul_div_comm, norm_mul, norm_pow, norm_div, norm_mul,
      hpre_norm, hden_norm]
    calc ‖v‖ ^ m *
          (‖q‖ ^ (κ' * (m.choose 2 : ℤ)) * ‖(a α * q ^ ((1 : ℂ) / 2)) ^ κ'‖ ^ m *
            ‖∏ β : Fin s, TauCeti.qPochhammerInf (b β * (a α)⁻¹ * q ^ (-(m : ℤ))) q‖ /
            (C_A * R_A ^ m * ‖q‖ ^ (-((r : ℤ) * (((m + 1).choose 2 : ℕ) : ℤ))) * ‖D_fin m‖))
      _ ≤ ‖v‖ ^ m *
          (‖q‖ ^ (κ' * (m.choose 2 : ℤ)) * ‖(a α * q ^ ((1 : ℂ) / 2)) ^ κ'‖ ^ m *
            (C_B * R_B ^ m * ‖q‖ ^ (-(((s - 1 : ℕ) : ℤ) * (((m + 1).choose 2 : ℕ) : ℤ)))) /
            (C_A * R_A ^ m * ‖q‖ ^ (-((r : ℤ) * (((m + 1).choose 2 : ℕ) : ℤ))) *
              (‖L_den‖ / 2))) := by
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (norm_nonneg v) m)
          have h1 := div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hnum_le hpre_nn)
            (mul_pos hden_pos hD_pos).le
          exact h1.trans (div_le_div_of_nonneg_left (mul_nonneg hpre_nn hnum_rhs_nn)
            (mul_pos hden_pos (half_pos hL_pos))
            (mul_le_mul_of_nonneg_left hm_den hden_pos.le))
      _ = C_tot * ((‖v‖ * ‖(a α * q ^ ((1 : ℂ) / 2)) ^ κ'‖ * R_B / R_A) ^ m *
            (‖q‖ ^ (κ' * (m.choose 2 : ℤ)) *
              ‖q‖ ^ (-(((s - 1 : ℕ) : ℤ) * (((m + 1).choose 2 : ℕ) : ℤ))) /
              ‖q‖ ^ (-((r : ℤ) * (((m + 1).choose 2 : ℕ) : ℤ))))) := by
          dsimp only [C_tot]
          rw [div_pow, mul_pow, mul_pow]
          field_simp [hC_A_pos.ne', (pow_pos hR_A_pos m).ne',
            (zpow_ne_zero _ hq_pos.ne'), (half_pos hL_pos).ne']
      _ = C_tot * (R_tot ^ m * ‖q‖ ^ ((κ' + (r : ℤ) - s + 1) * (m.choose 2 : ℤ))) := by
          rw [hq_comb]; dsimp only [R_tot]; rw [mul_pow]; ring
      _ ≤ C_tot * (1 / 2 : ℝ) ^ m :=
          mul_le_mul_of_nonneg_left hm_q hC_tot_nn

end Papers.arxiv_2603_12438
