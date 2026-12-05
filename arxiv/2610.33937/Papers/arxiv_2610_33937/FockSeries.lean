module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Borichev, Gérard Fantolini,
   El-Hassan Youssfi, "Berezin Transform Commutators", arXiv:2610.33937,
   https://arxiv.org/abs/2610.33937. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_33937.FockKernel

/-!
# Stieltjes Moments and Entire Series `H_α`

This module formalizes the Stieltjes moment sequence $s_{n,\alpha}$ and associated entire power
series $H_\alpha(z)$ from Section 6 (lines 1014–1039) of Alexander Borichev, Gérard Fantolini,
and El-Hassan Youssfi, *Berezin Transform Commutators* (`arXiv:2610.33937`):

1. **Stieltjes moments (`s_{n,\alpha}`)**:
   `stieltjesMoment m α n = α^{-2n/m} Γ((2n+2)/m)`, strict positivity, `stieltjesMoment_zero`,
   `stieltjesMoment_eq_Gamma_mul_fockMonomialNormSq`, and planar radial integral representation
   `stieltjesMoment_eq_integral`.
2. **Entire power series (`H_\alpha`)**:
   `fockEntireSeries m α z = ∑' n, z^n / s_{n,\alpha}`, origin value, entireness
   `differentiable_fockEntireSeries`, positivity on `[0, ∞)`, and kernel identities
   `genFockKernel_eq_Gamma_mul_fockEntireSeries` and `berezinKernel_eq_fockEntireSeries`.

## Main declarations

- `Papers.«arxiv-2610.33937».stieltjesMoment`
- `Papers.«arxiv-2610.33937».fockEntireSeries`
- `Papers.«arxiv-2610.33937».genFockKernel_eq_Gamma_mul_fockEntireSeries`
- `Papers.«arxiv-2610.33937».berezinKernel_eq_fockEntireSeries`
- `Papers.«arxiv-2610.33937».differentiable_fockEntireSeries`
- `Papers.«arxiv-2610.33937».fockEntireSeries_re_pos_of_nonneg`

## Source correspondence

From `BFY2-l.tex` (`arXiv:2610.33937`):

- Section 6 (lines 1014–1039): `stieltjesMoment`, `stieltjesMoment_eq_integral`,
  `fockEntireSeries`, `fockEntireSeries_zero`, `genFockKernel_eq_Gamma_mul_fockEntireSeries`,
  `berezinKernel_eq_fockEntireSeries`.

## Formalization notes

None.
-/

namespace Papers.arxiv_2610_33937

noncomputable section

open scoped Topology ENNReal NNReal Real ComplexConjugate
open Filter Function MeasureTheory Set

public section

/-! ### 1. Stieltjes Moments `s_{n,α}` -/

/-- Stieltjes moment $s_{n,\alpha} = \alpha^{-2n/m}\Gamma((2n+2)/m)$ associated with the radial
weight $\mathrm{e}^{-\alpha|z|^m}$ on $\mathbb{C}$. -/
def stieltjesMoment (m α : ℝ) (n : ℕ) : ℝ :=
  α ^ (-(2 * (n : ℝ) / m)) * Real.Gamma ((2 * (n : ℝ) + 2) / m)

/-- Definitional unfolding of `stieltjesMoment`. -/
theorem stieltjesMoment_def (m α : ℝ) (n : ℕ) :
    stieltjesMoment m α n = α ^ (-(2 * (n : ℝ) / m)) * Real.Gamma ((2 * (n : ℝ) + 2) / m) := by
  rw [stieltjesMoment]

/-- Strict positivity of `stieltjesMoment m α n` for `m > 0` and `α > 0`. -/
theorem stieltjesMoment_pos {m α : ℝ} (hm : 0 < m) (hα : 0 < α) (n : ℕ) :
    0 < stieltjesMoment m α n := by
  rw [stieltjesMoment_def]
  have h1 : 0 < α ^ (-(2 * (n : ℝ) / m)) := Real.rpow_pos_of_pos hα _
  have h2 : 0 < Real.Gamma ((2 * (n : ℝ) + 2) / m) := Real.Gamma_pos_of_pos (by positivity)
  positivity

/-- Zero-th Stieltjes moment $s_{0,\alpha} = \Gamma(2/m)$. -/
@[simp] theorem stieltjesMoment_zero (m α : ℝ) :
    stieltjesMoment m α 0 = Real.Gamma (2 / m) := by
  rw [stieltjesMoment_def]
  simp only [Nat.cast_zero, mul_zero, zero_div, neg_zero, Real.rpow_zero, zero_add, one_mul]

/-- Relation $s_{n,\alpha} = \Gamma(2/m)\|z^n\|^2_{\mathcal F^m_\alpha}$ between Stieltjes moments
and generalized Fock monomial norms. -/
theorem stieltjesMoment_eq_Gamma_mul_fockMonomialNormSq {m : ℝ} (hm : 0 < m) (α : ℝ) (n : ℕ) :
    stieltjesMoment m α n = Real.Gamma (2 / m) * fockMonomialNormSq m α n := by
  rw [stieltjesMoment_def, fockMonomialNormSq_def]
  have hG : Real.Gamma (2 / m) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  field_simp [hG]

/-- Planar radial moment representation
$s_{n,\alpha} = \frac{m\alpha^{2/m}}{2\pi}\int_{\mathbb{C}}|z|^{2n}\mathrm{e}^{-\alpha|z|^m}\,dA(z)$
for `m > 0` and `α > 0`. -/
theorem stieltjesMoment_eq_integral {m α : ℝ} (hm : 0 < m) (hα : 0 < α) (n : ℕ) :
    stieltjesMoment m α n =
      (m * α ^ (2 / m) / (2 * Real.pi)) *
        ∫ z : ℂ, ‖z‖ ^ (2 * n) * Real.exp (-α * ‖z‖ ^ m) := by
  have heq : (fun z : ℂ ↦ ‖z‖ ^ (2 * n) * Real.exp (-α * ‖z‖ ^ m)) =
      fun z : ℂ ↦ ‖z‖ ^ (2 * (n : ℝ)) * Real.exp (-α * ‖z‖ ^ m) := by
    ext z; rw [← Real.rpow_natCast ‖z‖ (2 * n), Nat.cast_mul, Nat.cast_ofNat]
  rw [heq, integral_norm_pow_mul_exp_neg_rpow hm (by linarith : (-2 : ℝ) < 2 * (n : ℝ)) hα,
    stieltjesMoment_def]
  have hα_cancel : α ^ (2 / m) * α ^ (-(2 * (n : ℝ) + 2) / m) = α ^ (-(2 * (n : ℝ) / m)) := by
    rw [← Real.rpow_add hα]; congr 1; ring
  have hG_ne : Real.Gamma ((2 * (n : ℝ) + 2) / m) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  rw [← hα_cancel]
  field_simp [hm.ne', Real.pi_pos.ne', hG_ne]

/-- Planar integrability of `z ↦ ‖z‖ ^ n * exp (-α * ‖z‖ ^ m)` for `m > 0` and `α > 0`. -/
theorem integrable_norm_pow_mul_exp_neg_rpow {m α : ℝ} (hm : 0 < m) (hα : 0 < α) (n : ℕ) :
    Integrable (fun w : ℂ ↦ ‖w‖ ^ n * Real.exp (-α * ‖w‖ ^ m)) volume := by
  refine Integrable.of_integral_ne_zero ?_
  have heq : (fun w : ℂ ↦ ‖w‖ ^ n * Real.exp (-α * ‖w‖ ^ m)) =
      fun w : ℂ ↦ ‖w‖ ^ (n : ℝ) * Real.exp (-α * ‖w‖ ^ m) := by ext w; rw [Real.rpow_natCast]
  rw [heq, integral_norm_pow_mul_exp_neg_rpow hm (by linarith : (-2 : ℝ) < (n : ℝ)) hα]
  have h1 : 0 < 2 * Real.pi / m := by positivity
  have h2 : 0 < α ^ (-((n : ℝ) + 2) / m) := Real.rpow_pos_of_pos hα _
  have h3 : 0 < Real.Gamma (((n : ℝ) + 2) / m) := Real.Gamma_pos_of_pos (by positivity)
  positivity

/-! ### 2. Entire Series `H_α` and Berezin Kernel Formula -/

/-- Entire power series $H_\alpha(z) = \sum_{n \ge 0} \frac{z^n}{s_{n,\alpha}}$ associated with
the generalized Fock space $\mathcal F^m_\alpha$. -/
def fockEntireSeries (m α : ℝ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, z ^ n / (stieltjesMoment m α n : ℂ)

/-- Definitional unfolding of `fockEntireSeries`. -/
theorem fockEntireSeries_def (m α : ℝ) (z : ℂ) :
    fockEntireSeries m α z = ∑' n : ℕ, z ^ n / (stieltjesMoment m α n : ℂ) := by
  rw [fockEntireSeries]

/-- Origin value $H_\alpha(0) = \Gamma(2/m)^{-1}$. -/
@[simp] theorem fockEntireSeries_zero (m α : ℝ) :
    fockEntireSeries m α 0 = (Real.Gamma (2 / m) : ℂ)⁻¹ := by
  rw [fockEntireSeries_def, tsum_eq_single 0]
  · simp [stieltjesMoment_zero m α, one_div]
  · intro n hn; simp [zero_pow hn]

/-- Relation $K_\alpha(z, w) = \Gamma(2/m) H_\alpha(z\overline{w})$ between the reproducing kernel
and `fockEntireSeries` for `m > 0` and `α > 0`. -/
theorem genFockKernel_eq_Gamma_mul_fockEntireSeries {m α : ℝ} (hm : 0 < m) (hα : 0 < α)
    (z w : ℂ) :
    genFockKernel m α z w =
      (Real.Gamma (2 / m) : ℂ) * fockEntireSeries m α (z * starRingEnd ℂ w) := by
  rw [genFockKernel_eq_tsum hm hα z w, fockEntireSeries_def]
  congr 1
  refine tsum_congr fun n ↦ ?_
  have hG : (Real.Gamma ((2 * (n : ℝ) + 2) / m) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hα_neg : α ^ (-(2 * (n : ℝ) / m)) = (α ^ (2 * (n : ℝ) / m))⁻¹ := Real.rpow_neg hα.le _
  rw [stieltjesMoment_def, hα_neg, Complex.ofReal_mul, Complex.ofReal_inv]
  field_simp [hG]

/-- Berezin kernel expressed in terms of `fockEntireSeries`:
$B_{m,\alpha}(z, w) = \frac{m\alpha^{2/m}}{2\pi}\,
\frac{|H_\alpha(z\overline{w})|^2}{H_\alpha(|z|^2)}\,\mathrm{e}^{-\alpha|w|^m}$
for `m > 0` and `α > 0`. -/
theorem berezinKernel_eq_fockEntireSeries {m α : ℝ} (hm : 0 < m) (hα : 0 < α) (z w : ℂ) :
    berezinKernel m α z w =
      (m * α ^ (2 / m) / (2 * Real.pi)) *
        (‖fockEntireSeries m α (z * starRingEnd ℂ w)‖ ^ 2 /
          (fockEntireSeries m α (‖z‖ ^ 2)).re) *
        Real.exp (-α * ‖w‖ ^ m) := by
  have hG_pos : 0 < Real.Gamma (2 / m) := Real.Gamma_pos_of_pos (by positivity)
  have hKzw : ‖genFockKernel m α z w‖ ^ 2 =
      Real.Gamma (2 / m) ^ 2 * ‖fockEntireSeries m α (z * starRingEnd ℂ w)‖ ^ 2 := by
    rw [genFockKernel_eq_Gamma_mul_fockEntireSeries hm hα z w, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hG_pos.le, mul_pow]
  have hKzz : (genFockKernel m α z z).re =
      Real.Gamma (2 / m) * (fockEntireSeries m α (‖z‖ ^ 2)).re := by
    rw [genFockKernel_eq_Gamma_mul_fockEntireSeries hm hα z z, Complex.mul_conj',
      ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  rw [berezinKernel_def, kappaFock_def, hKzw, hKzz]
  field_simp [hG_pos.ne']

/-- Entirety of `fockEntireSeries m α` on `ℂ` for `m > 0` and `α > 0`. -/
theorem differentiable_fockEntireSeries {m α : ℝ} (hm : 0 < m) (hα : 0 < α) :
    Differentiable ℂ (fockEntireSeries m α) := by
  have heq : fockEntireSeries m α = fun z : ℂ ↦
      Complex.mittagLeffler ((2 / m : ℝ) : ℂ) ((2 / m : ℝ) : ℂ)
        (((α ^ (2 / m) : ℝ) : ℂ) * z) := by
    ext z
    have hG : (Real.Gamma (2 / m) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (by positivity)).ne'
    refine (mul_right_inj' hG).mp ?_
    simpa [genFockKernel_def] using (genFockKernel_eq_Gamma_mul_fockEntireSeries hm hα z 1).symm
  rw [heq]
  have hre : 0 < ((2 / m : ℝ) : ℂ).re := by simpa using div_pos two_pos hm
  exact (Complex.differentiable_mittagLeffler hre _).comp (differentiable_id.const_mul _)

/-- Absolute summability of the Taylor terms of `fockEntireSeries m α z`. -/
theorem summable_fockEntireSeries_term {m α : ℝ} (hm : 0 < m) (hα : 0 < α) (z : ℂ) :
    Summable fun n : ℕ ↦ ‖z ^ n / (stieltjesMoment m α n : ℂ)‖ := by
  have hre : 0 < ((2 / m : ℝ) : ℂ).re := by simpa using div_pos two_pos hm
  have hs := Complex.summable_pow_div_norm_Gamma hre ((2 / m : ℝ) : ℂ)
    (R := α ^ (2 / m) * ‖z‖) (by positivity)
  refine hs.congr fun n ↦ ?_
  have hsm_pos : 0 < stieltjesMoment m α n := stieltjesMoment_pos hm hα n
  have hden : ‖Complex.Gamma (((2 / m : ℝ) : ℂ) * (n : ℂ) + ((2 / m : ℝ) : ℂ))‖ =
      Real.Gamma ((2 * (n : ℝ) + 2) / m) := by
    have harg : ((2 / m : ℝ) : ℂ) * (n : ℂ) + ((2 / m : ℝ) : ℂ) =
        (((2 * (n : ℝ) + 2) / m : ℝ) : ℂ) := by push_cast; ring
    rw [harg, Complex.Gamma_ofReal, Complex.norm_real,
      Real.norm_of_nonneg (Real.Gamma_pos_of_pos (by positivity)).le]
  have hnum : (α ^ (2 / m) * ‖z‖) ^ n = α ^ (2 * (n : ℝ) / m) * ‖z‖ ^ n := by
    rw [mul_pow, ← Real.rpow_natCast (α ^ (2 / m)) n, ← Real.rpow_mul hα.le]; congr 2; ring
  rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hsm_pos.le,
    stieltjesMoment_def, Real.rpow_neg hα.le, hden, hnum]
  field_simp [(Real.Gamma_pos_of_pos (by positivity)).ne']

/-- Real-argument series identity for `fockEntireSeries m α (x : ℂ)`. -/
theorem fockEntireSeries_ofReal_eq_tsum (m α x : ℝ) :
    fockEntireSeries m α (x : ℂ) = ((∑' n : ℕ, x ^ n / stieltjesMoment m α n : ℝ) : ℂ) := by
  rw [fockEntireSeries_def, Complex.ofReal_tsum]
  exact tsum_congr fun n ↦ by rw [Complex.ofReal_div, Complex.ofReal_pow]

/-- Realness of `fockEntireSeries m α (x : ℂ)` for real arguments `x`. -/
theorem ofReal_fockEntireSeries_re (m α x : ℝ) :
    ((fockEntireSeries m α (x : ℂ)).re : ℂ) = fockEntireSeries m α (x : ℂ) := by
  rw [fockEntireSeries_ofReal_eq_tsum m α x, Complex.ofReal_re]

/-- Lower bound $\Gamma(2/m)^{-1} \le \mathrm{Re}\,H_\alpha(x)$ for real `x ≥ 0`. -/
theorem inv_Gamma_le_fockEntireSeries_re {m α x : ℝ} (hm : 0 < m) (hα : 0 < α) (hx : 0 ≤ x) :
    (Real.Gamma (2 / m))⁻¹ ≤ (fockEntireSeries m α (x : ℂ)).re := by
  rw [fockEntireSeries_ofReal_eq_tsum m α x, Complex.ofReal_re]
  have hs : Summable fun n : ℕ ↦ x ^ n / stieltjesMoment m α n := by
    refine (summable_fockEntireSeries_term hm hα (x : ℂ)).congr fun n ↦ ?_
    rw [norm_div, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hx,
      Real.norm_of_nonneg (stieltjesMoment_pos hm hα n).le]
  have h0 : x ^ 0 / stieltjesMoment m α 0 = (Real.Gamma (2 / m))⁻¹ := by
    simp [stieltjesMoment_zero m α]
  rw [← h0]
  exact hs.le_tsum 0 fun n _ ↦ div_nonneg (pow_nonneg hx n) (stieltjesMoment_pos hm hα n).le

/-- Strict positivity of `fockEntireSeries m α (x : ℂ).re` for real `x ≥ 0`. -/
theorem fockEntireSeries_re_pos_of_nonneg {m α x : ℝ} (hm : 0 < m) (hα : 0 < α) (hx : 0 ≤ x) :
    0 < (fockEntireSeries m α (x : ℂ)).re :=
  lt_of_lt_of_le (inv_pos.mpr (Real.Gamma_pos_of_pos (by positivity)))
    (inv_Gamma_le_fockEntireSeries_re hm hα hx)

/-- Triangle bound `‖fockEntireSeries m α z‖ ≤ (fockEntireSeries m α (‖z‖ : ℂ)).re`. -/
theorem norm_fockEntireSeries_le_re {m α : ℝ} (hm : 0 < m) (hα : 0 < α) (z : ℂ) :
    ‖fockEntireSeries m α z‖ ≤ (fockEntireSeries m α (‖z‖ : ℂ)).re := by
  rw [fockEntireSeries_def, fockEntireSeries_ofReal_eq_tsum m α ‖z‖, Complex.ofReal_re]
  refine (norm_tsum_le_tsum_norm (summable_fockEntireSeries_term hm hα z)).trans_eq ?_
  exact tsum_congr fun n ↦ by
    rw [norm_div, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (stieltjesMoment_pos hm hα n).le]

/-- Real summability of `n ↦ R ^ n / stieltjesMoment m α n` for `R ≥ 0`. -/
theorem summable_rpow_div_stieltjesMoment {m α R : ℝ} (hm : 0 < m) (hα : 0 < α) (hR : 0 ≤ R) :
    Summable fun n : ℕ ↦ R ^ n / stieltjesMoment m α n := by
  refine (summable_fockEntireSeries_term hm hα (R : ℂ)).congr fun n ↦ ?_
  rw [norm_div, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hR,
    Real.norm_of_nonneg (stieltjesMoment_pos hm hα n).le]

/-- Uniform upper bound `a / H_α(|z|^2) ≤ Γ(2/m) * a` for `a ≥ 0`. -/
theorem div_fockEntireSeries_re_le {m α : ℝ} (hm : 0 < m) (hα : 0 < α) (z : ℂ) {a : ℝ}
    (ha : 0 ≤ a) :
    a / (fockEntireSeries m α (‖z‖ ^ 2)).re ≤ Real.Gamma (2 / m) * a := by
  have h1 : (Real.Gamma (2 / m))⁻¹ ≤ (fockEntireSeries m α ((‖z‖ ^ 2 : ℝ) : ℂ)).re :=
    inv_Gamma_le_fockEntireSeries_re hm hα (sq_nonneg ‖z‖)
  have hG : 0 < Real.Gamma (2 / m) := Real.Gamma_pos_of_pos (by positivity)
  rw [← Complex.ofReal_pow, div_le_iff₀ (lt_of_lt_of_le (inv_pos.mpr hG) h1)]
  calc a = (Real.Gamma (2 / m) * a) * (Real.Gamma (2 / m))⁻¹ := by field_simp [hG.ne']
    _ ≤ (Real.Gamma (2 / m) * a) * (fockEntireSeries m α ((‖z‖ ^ 2 : ℝ) : ℂ)).re := by gcongr

end

end

end Papers.arxiv_2610_33937
