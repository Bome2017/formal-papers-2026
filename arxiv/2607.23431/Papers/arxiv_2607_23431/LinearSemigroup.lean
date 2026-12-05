module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chun Ho Lau, Taige Wang, "Periodic solution
   and its stability of a damped BBM equation posed on $\mathbb{T}$", arXiv:2607.23431,
   https://arxiv.org/abs/2607.23431. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_23431.Defs
public import TauCeti.Analysis.Semigroups.Basic
public import TauCeti.Analysis.Semigroups.BoundedGenerator.Basic
public import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
public import TauCeti.Analysis.Semigroups.Generator.Closed
public import TauCeti.Analysis.Semigroups.Generator.ComplexLinear
public import TauCeti.Analysis.Semigroups.GrowthBound
public import PaperLib.Analysis.SectorialCalculus.Generation

import Mathlib.Analysis.Complex.RealDeriv
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Linear Damped BBM Operator and Analytic Semigroup

Formalization of the linear damped Benjamin–Bona–Mahony operator
$A = (I - \Delta)^{-1}(-\partial_x - \beta + \gamma \partial_{xx})$ on zero-mean periodic
Sobolev spaces $H^\ell_{\mathrm{per},0}(\mathbb{T})$ and its strongly continuous analytic semigroup
$e^{At}$ (Section 3: repaired Proposition 3.1) under standard Lean axioms.

## Main declarations

* `invHelmholtzSubTwo`, `bbmSymbol`, `bbmDecayRate`, `bbmLinearOp`, `bbmLinearOpReal`,
  `bbmLinearPMap`, `bbmLinearPMapC`, `bbmLinearOp_inner_re`, `bbmLinearOp_dissipative`,
  `bbmLinearPMap_isDissipative`, `bbmLinearOp_inv_bound`.
* `bbmSemigroupOpC`, `bbmSemigroupOp`, `bbmSemigroup`, `prop3_1_bbm_semigroup`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_23431

open Complex Filter MeasureTheory Real Set Topology
open scoped NNReal

/-! ### Cast-free inverse Helmholtz map $H^{\ell-2}_{\mathrm{per},0} \to H^\ell_{\mathrm{per},0}$ -/

section InvHelmholtzSubTwo

private theorem invHelmholtzSubTwo_energy_eq (ℓ : ℝ) (g : HPerZero (ℓ - 2)) (k : ℤ) :
    besselWeight k ^ ℓ * ‖(besselWeight k : ℂ)⁻¹ * g.1.coeff k‖ ^ 2 =
      besselWeight k ^ (ℓ - 2) * ‖g.1.coeff k‖ ^ 2 := by
  have hbw : 0 < besselWeight k := besselWeight_pos k
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hbw.le, mul_pow, inv_pow,
    show besselWeight k ^ ℓ = besselWeight k ^ (ℓ - 2) * besselWeight k ^ 2 by
      rw [← Real.rpow_natCast (besselWeight k) 2, ← Real.rpow_add hbw]; norm_num]
  have hne : besselWeight k ≠ 0 := hbw.ne'
  field_simp

private def invHelmholtzSubTwoFun (ℓ : ℝ) (g : HPerZero (ℓ - 2)) : HPerZero ℓ :=
  HPerZero.mkOfCoeff (fun k ↦ (besselWeight k : ℂ)⁻¹ * g.1.coeff k)
    (by simp [g.coeff_zero_mode]) <|
    (hPer_hasSum_norm_sq_bessel g.1).summable.congr fun k ↦
      (invHelmholtzSubTwo_energy_eq ℓ g k).symm

private theorem norm_invHelmholtzSubTwoFun (ℓ : ℝ) (g : HPerZero (ℓ - 2)) :
    ‖invHelmholtzSubTwoFun ℓ g‖ = ‖g‖ := by
  rw [HPerZero.norm_eq, HPerZero.norm_eq]
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  refine (hPer_hasSum_norm_sq_bessel (invHelmholtzSubTwoFun ℓ g).1).unique ?_
  convert hPer_hasSum_norm_sq_bessel g.1 using 2 with k
  rw [invHelmholtzSubTwoFun, HPerZero.coeff_mkOfCoeff]
  exact invHelmholtzSubTwo_energy_eq ℓ g k

/-- Cast-free isometric inverse Helmholtz operator
$(I - \Delta)^{-1} : H^{\ell-2}_{\mathrm{per},0}(\mathbb{T}) \to
H^{\ell}_{\mathrm{per},0}(\mathbb{T})$. -/
def invHelmholtzSubTwo (ℓ : ℝ) : HPerZero (ℓ - 2) →L[ℂ] HPerZero ℓ :=
  LinearMap.mkContinuous
    { toFun := invHelmholtzSubTwoFun ℓ
      map_add' := fun u v ↦ HPerZero.ext fun k ↦ by
        simp only [invHelmholtzSubTwoFun, HPerZero.coeff_mkOfCoeff, Submodule.coe_add,
          PeriodicSobolev.coeff_add, Pi.add_apply]; ring
      map_smul' := fun c u ↦ HPerZero.ext fun k ↦ by
        simp only [invHelmholtzSubTwoFun, HPerZero.coeff_mkOfCoeff, RingHom.id_apply,
          Submodule.coe_smul, PeriodicSobolev.coeff_smul, Pi.smul_apply, smul_eq_mul]; ring }
    1 fun g ↦ by rw [one_mul]; exact (norm_invHelmholtzSubTwoFun ℓ g).le

@[simp, grind =] theorem coeff_invHelmholtzSubTwo (ℓ : ℝ) (g : HPerZero (ℓ - 2)) (k : ℤ) :
    (invHelmholtzSubTwo ℓ g).1.coeff k = (besselWeight k : ℂ)⁻¹ * g.1.coeff k :=
  HPerZero.coeff_mkOfCoeff _ _ _ k

@[grind =] theorem norm_invHelmholtzSubTwo (ℓ : ℝ) (g : HPerZero (ℓ - 2)) :
    ‖invHelmholtzSubTwo ℓ g‖ = ‖g‖ :=
  norm_invHelmholtzSubTwoFun ℓ g

theorem invHelmholtzSubTwo_isReal (ℓ : ℝ) {g : HPerZero (ℓ - 2)} (hg : g.IsReal) :
    (invHelmholtzSubTwo ℓ g).IsReal := by
  rw [HPerZero.isReal_iff] at hg ⊢
  intro k
  simp only [coeff_invHelmholtzSubTwo, besselWeight_neg, hg k, map_mul, map_inv₀,
    Complex.star_def, Complex.conj_ofReal]

end InvHelmholtzSubTwo

/-! ### Linear BBM symbol, decay rate, and bounded operator $A$ -/

section LinearOperator

/-- Fourier symbol of the linear damped BBM operator
$A = (I - \Delta)^{-1}(-\partial_x - \beta + \gamma \partial_{xx})$ on mode $k \in \mathbb{Z}$. -/
def bbmSymbol (β γ : ℝ) (k : ℤ) : ℂ :=
  -(((β : ℂ) + (γ : ℂ) * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) ^ 2 +
    Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ)) / (besselWeight k : ℂ))

theorem bbmSymbol_def (β γ : ℝ) :
    bbmSymbol β γ = fun k : ℤ ↦
      -(((β : ℂ) + (γ : ℂ) * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) ^ 2 +
        Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ)) / (besselWeight k : ℂ)) := by rfl

@[grind =] theorem bbmSymbol_apply (β γ : ℝ) (k : ℤ) :
    bbmSymbol β γ k =
      -(((β : ℂ) + (γ : ℂ) * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) ^ 2 +
        Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ)) / (besselWeight k : ℂ)) := by rfl

theorem bbmSymbol_neg (β γ : ℝ) (k : ℤ) :
    bbmSymbol β γ (-k) = star (bbmSymbol β γ k) := by
  simp only [bbmSymbol_apply, besselWeight_neg, Int.cast_neg, mul_neg, Complex.ofReal_neg,
    neg_sq, map_neg, map_div₀, map_add, map_mul, map_pow, Complex.star_def, Complex.conj_ofReal,
    Complex.conj_I]; ring

theorem bbmSymbol_re (β γ : ℝ) (k : ℤ) :
    (bbmSymbol β γ k).re = -(β + γ * (2 * Real.pi * (k : ℝ)) ^ 2) / besselWeight k := by
  rw [bbmSymbol_apply, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_add,
    Complex.neg_re, Complex.div_ofReal_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero, neg_div]

theorem bbmSymbol_im (β γ : ℝ) (k : ℤ) :
    (bbmSymbol β γ k).im = -(2 * Real.pi * (k : ℝ)) / besselWeight k := by
  rw [bbmSymbol_apply, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_add,
    Complex.neg_im, Complex.div_ofReal_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul,
    zero_add, zero_add, neg_div]

/-- Uniform bound $|\lambda(\beta, \gamma, k)| \le |\beta| + |\gamma| + 1$ across all modes. -/
theorem norm_bbmSymbol_le (β γ : ℝ) (k : ℤ) :
    ‖bbmSymbol β γ k‖ ≤ |β| + |γ| + 1 := by
  have hbw : 0 < besselWeight k := besselWeight_pos k
  have h1 : 1 ≤ besselWeight k := one_le_besselWeight k
  have hx2 : (2 * Real.pi * (k : ℝ)) ^ 2 ≤ besselWeight k := by rw [besselWeight_apply]; linarith
  have hxabs : |2 * Real.pi * (k : ℝ)| ≤ besselWeight k := by
    rw [besselWeight_apply]
    nlinarith [sq_abs (2 * Real.pi * (k : ℝ)), sq_nonneg (|2 * Real.pi * (k : ℝ)| - 1)]
  rw [bbmSymbol_apply, norm_neg, norm_div, Complex.norm_real, Real.norm_of_nonneg hbw.le,
    div_le_iff₀ hbw]
  have htri :
      ‖(β : ℂ) + (γ : ℂ) * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) ^ 2 +
          Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ)‖ ≤
        |β| + |γ| * (2 * Real.pi * (k : ℝ)) ^ 2 + |2 * Real.pi * (k : ℝ)| := by
    refine (norm_add_le _ _).trans <| (add_le_add (norm_add_le _ _) le_rfl).trans_eq ?_
    rw [norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs]
  nlinarith [abs_nonneg β, mul_le_mul_of_nonneg_left hx2 (abs_nonneg γ)]

/-- Exact sharp exponential decay rate
$\omega(\beta, \gamma) = \min\!\left(\gamma, \frac{\beta + 4\pi^2 \gamma}{1 + 4\pi^2}\right)$
of the linear damped BBM semigroup on $H^\ell_{\mathrm{per},0}(\mathbb{T})$. -/
def bbmDecayRate (β γ : ℝ) : ℝ :=
  min γ ((β + 4 * Real.pi ^ 2 * γ) / (1 + 4 * Real.pi ^ 2))

theorem bbmDecayRate_def (β γ : ℝ) :
    bbmDecayRate β γ = min γ ((β + 4 * Real.pi ^ 2 * γ) / (1 + 4 * Real.pi ^ 2)) := by rfl

theorem bbmDecayRate_pos_iff (β γ : ℝ) :
    0 < bbmDecayRate β γ ↔ max 0 (-β / (4 * Real.pi ^ 2)) < γ := by
  have h4pi : 0 < 4 * Real.pi ^ 2 := by positivity
  have hden : 0 < 1 + 4 * Real.pi ^ 2 := by positivity
  rw [bbmDecayRate_def, lt_min_iff, max_lt_iff, div_pos_iff_of_pos_right hden, div_lt_iff₀ h4pi]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩

theorem bbmDecayRate_pos {β γ : ℝ} (hγ : max 0 (-β / (4 * Real.pi ^ 2)) < γ) :
    0 < bbmDecayRate β γ :=
  (bbmDecayRate_pos_iff β γ).2 hγ

/-- Exact spectral-gap bound $-\mathrm{Re}\,\lambda(\beta,\gamma,k) \ge \omega(\beta,\gamma)$
for every nonzero mode $k \neq 0$. -/
theorem bbmSymbol_re_le_neg_decayRate (β γ : ℝ) {k : ℤ} (hk : k ≠ 0) :
    (bbmSymbol β γ k).re ≤ -bbmDecayRate β γ := by
  have hbw : 0 < besselWeight k := besselWeight_pos k
  have ht : 4 * Real.pi ^ 2 ≤ (2 * Real.pi * (k : ℝ)) ^ 2 := by
    have h := four_pi_sq_le_besselWeight_sub_one hk; rw [besselWeight_apply] at h; linarith
  have hden : 0 < 1 + 4 * Real.pi ^ 2 := by positivity
  rw [bbmSymbol_re, neg_div, neg_le_neg_iff, le_div_iff₀ hbw, bbmDecayRate_def]
  rcases le_or_gt γ β with hle | hlt
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hbw.le).trans
      (by rw [besselWeight_apply]; nlinarith)
  · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hbw.le).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ hden, besselWeight_apply]; nlinarith

theorem bbmDecayRate_le_norm_bbmSymbol (β γ : ℝ) {k : ℤ} (hk : k ≠ 0) :
    bbmDecayRate β γ ≤ ‖bbmSymbol β γ k‖ :=
  (show bbmDecayRate β γ ≤ -(bbmSymbol β γ k).re by
    linarith [bbmSymbol_re_le_neg_decayRate β γ hk]).trans <|
    (neg_le_abs _).trans (Complex.abs_re_le_norm _)

private theorem hPerZeroMultiplier_energy_le (ℓ : ℝ) (m : ℤ → ℂ) {C : ℝ}
    (hm : ∀ k : ℤ, k ≠ 0 → ‖m k‖ ≤ C) (u : HPerZero ℓ) (k : ℤ) :
    besselWeight k ^ ℓ * ‖m k * u.1.coeff k‖ ^ 2 ≤
      C ^ 2 * (besselWeight k ^ ℓ * ‖u.1.coeff k‖ ^ 2) := by
  by_cases hk : k = 0
  · subst hk; simp [u.coeff_zero_mode]
  · rw [norm_mul, mul_pow, ← mul_assoc, mul_comm (besselWeight k ^ ℓ), mul_assoc]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hm k hk) 2)
      (mul_nonneg (besselWeight_rpow_nonneg k ℓ) (sq_nonneg _))

private def hPerZeroMultiplierFun (ℓ : ℝ) (m : ℤ → ℂ) (C : ℝ)
    (hm : ∀ k : ℤ, k ≠ 0 → ‖m k‖ ≤ C) (u : HPerZero ℓ) : HPerZero ℓ :=
  HPerZero.mkOfCoeff (fun k ↦ m k * u.1.coeff k) (by simp [u.coeff_zero_mode]) <|
    ((hPer_hasSum_norm_sq_bessel u.1).summable.mul_left (C ^ 2)).of_nonneg_of_le
      (fun k ↦ mul_nonneg (besselWeight_rpow_nonneg k ℓ) (sq_nonneg _))
      (hPerZeroMultiplier_energy_le ℓ m hm u)

private def hPerZeroMultiplier (ℓ : ℝ) (m : ℤ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hm : ∀ k : ℤ, k ≠ 0 → ‖m k‖ ≤ C) : HPerZero ℓ →L[ℂ] HPerZero ℓ :=
  LinearMap.mkContinuous
    { toFun := hPerZeroMultiplierFun ℓ m C hm
      map_add' := fun u v ↦ HPerZero.ext fun k ↦ by
        simp only [hPerZeroMultiplierFun, HPerZero.coeff_mkOfCoeff, Submodule.coe_add,
          PeriodicSobolev.coeff_add, Pi.add_apply]; ring
      map_smul' := fun c u ↦ HPerZero.ext fun k ↦ by
        simp only [hPerZeroMultiplierFun, HPerZero.coeff_mkOfCoeff, RingHom.id_apply,
          Submodule.coe_smul, PeriodicSobolev.coeff_smul, Pi.smul_apply, smul_eq_mul]; ring }
    C fun u ↦ by
      rw [HPerZero.norm_eq, HPerZero.norm_eq]
      refine (pow_le_pow_iff_left₀ (norm_nonneg _)
        (mul_nonneg hC (norm_nonneg _)) two_ne_zero).1 ?_
      rw [mul_pow]
      refine hasSum_le (fun k ↦ ?_) (hPer_hasSum_norm_sq_bessel _)
        ((hPer_hasSum_norm_sq_bessel u.1).mul_left (C ^ 2))
      change besselWeight k ^ ℓ * ‖(hPerZeroMultiplierFun ℓ m C hm u).1.coeff k‖ ^ 2 ≤ _
      rw [hPerZeroMultiplierFun, HPerZero.coeff_mkOfCoeff]
      exact hPerZeroMultiplier_energy_le ℓ m hm u k

private theorem coeff_hPerZeroMultiplier (ℓ : ℝ) (m : ℤ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hm : ∀ k : ℤ, k ≠ 0 → ‖m k‖ ≤ C) (u : HPerZero ℓ) (k : ℤ) :
    (hPerZeroMultiplier ℓ m C hC hm u).1.coeff k = m k * u.1.coeff k :=
  HPerZero.coeff_mkOfCoeff _ _ _ k

private theorem norm_hPerZeroMultiplier_le (ℓ : ℝ) (m : ℤ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hm : ∀ k : ℤ, k ≠ 0 → ‖m k‖ ≤ C) :
    ‖hPerZeroMultiplier ℓ m C hC hm‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ hC _

/-- The bounded linear damped BBM operator
$A = (I - \Delta)^{-1}(-\partial_x - \beta + \gamma \partial_{xx})$ on
$H^\ell_{\mathrm{per},0}(\mathbb{T})$. -/
def bbmLinearOp (β γ ℓ : ℝ) : HPerZero ℓ →L[ℂ] HPerZero ℓ :=
  hPerZeroMultiplier ℓ (bbmSymbol β γ) (|β| + |γ| + 1) (by positivity)
    fun k _ ↦ norm_bbmSymbol_le β γ k

@[simp, grind =] theorem coeff_bbmLinearOp (β γ ℓ : ℝ) (u : HPerZero ℓ) (k : ℤ) :
    (bbmLinearOp β γ ℓ u).1.coeff k = bbmSymbol β γ k * u.1.coeff k :=
  coeff_hPerZeroMultiplier _ _ _ _ _ u k

theorem norm_bbmLinearOp_le (β γ ℓ : ℝ) :
    ‖bbmLinearOp β γ ℓ‖ ≤ |β| + |γ| + 1 :=
  norm_hPerZeroMultiplier_le _ _ _ _ fun k _ ↦ norm_bbmSymbol_le β γ k

theorem norm_bbmLinearOp_apply_le (β γ ℓ : ℝ) (u : HPerZero ℓ) :
    ‖bbmLinearOp β γ ℓ u‖ ≤ (|β| + |γ| + 1) * ‖u‖ :=
  ((bbmLinearOp β γ ℓ).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right (norm_bbmLinearOp_le β γ ℓ) (norm_nonneg u))

theorem bbmLinearOp_isReal (β γ ℓ : ℝ) {u : HPerZero ℓ} (hu : u.IsReal) :
    (bbmLinearOp β γ ℓ u).IsReal := by
  rw [HPerZero.isReal_iff] at hu ⊢
  intro k; rw [coeff_bbmLinearOp, coeff_bbmLinearOp, bbmSymbol_neg, hu k, star_mul']

/-- Real-linear restriction of `bbmLinearOp β γ ℓ` for `TauCeti`'s $C_0$-semigroup interface. -/
def bbmLinearOpReal (β γ ℓ : ℝ) : HPerZero ℓ →L[ℝ] HPerZero ℓ :=
  (bbmLinearOp β γ ℓ).restrictScalars ℝ

@[simp, grind =] theorem bbmLinearOpReal_apply (β γ ℓ : ℝ) (u : HPerZero ℓ) :
    bbmLinearOpReal β γ ℓ u = bbmLinearOp β γ ℓ u := by rfl

/-- The linear BBM operator as a densely defined real `LinearPMap` with domain `⊤`. -/
def bbmLinearPMap (β γ ℓ : ℝ) : HPerZero ℓ →ₗ.[ℝ] HPerZero ℓ :=
  (bbmLinearOpReal β γ ℓ : HPerZero ℓ →ₗ[ℝ] HPerZero ℓ).toPMap ⊤

theorem bbmLinearPMap_def (β γ ℓ : ℝ) :
    bbmLinearPMap β γ ℓ = (bbmLinearOpReal β γ ℓ : HPerZero ℓ →ₗ[ℝ] HPerZero ℓ).toPMap ⊤ := by rfl

/-- The linear BBM operator as a densely defined complex `LinearPMap` with domain `⊤`. -/
def bbmLinearPMapC (β γ ℓ : ℝ) : HPerZero ℓ →ₗ.[ℂ] HPerZero ℓ :=
  (bbmLinearOp β γ ℓ : HPerZero ℓ →ₗ[ℂ] HPerZero ℓ).toPMap ⊤

theorem bbmLinearPMapC_def (β γ ℓ : ℝ) :
    bbmLinearPMapC β γ ℓ = (bbmLinearOp β γ ℓ : HPerZero ℓ →ₗ[ℂ] HPerZero ℓ).toPMap ⊤ := by rfl

/-- Exact energy identity:
$\mathrm{Re}\,\langle A u, u \rangle_{H^\ell}
= -\beta \|u\|_{H^{\ell-1}}^2 - \gamma \|u_x\|_{H^{\ell-1}}^2$. -/
theorem bbmLinearOp_inner_re (β γ ℓ : ℝ) (u : HPerZero ℓ) :
    (inner ℂ (bbmLinearOp β γ ℓ u) u).re =
      -β * ‖HPerZero.inclusion (by linarith : ℓ - 1 ≤ ℓ) u‖ ^ 2 -
        γ * ‖HPerZero.deriv u‖ ^ 2 := by
  have hinner : inner ℂ (bbmLinearOp β γ ℓ u) u =
      ∑' k : ℤ, ((besselWeight k ^ ℓ : ℝ) : ℂ) *
        inner ℂ ((bbmLinearOp β γ ℓ u).1.coeff k) (u.1.coeff k) := by
    rw [HPerZero.inner_eq, hPer_inner_eq_tsum]; exact tsum_congr fun k ↦ by rw [besselWeight_apply]
  have hsum_rhs : HasSum
      (fun k : ℤ ↦ besselWeight k ^ ℓ * (bbmSymbol β γ k).re * ‖u.1.coeff k‖ ^ 2)
      (-β * ‖HPerZero.inclusion (by linarith : ℓ - 1 ≤ ℓ) u‖ ^ 2 -
        γ * ‖HPerZero.deriv u‖ ^ 2) := by
    rw [sub_eq_add_neg, ← neg_mul, HPerZero.norm_eq, HPerZero.norm_eq]
    convert ((hPer_hasSum_norm_sq_bessel
        (HPerZero.inclusion (by linarith : ℓ - 1 ≤ ℓ) u).1).mul_left (-β)).add
      ((hPer_hasSum_norm_sq_bessel (HPerZero.deriv u).1).mul_left (-γ)) using 2 with k
    simp only [HPerZero.coe_inclusion, PeriodicSobolev.coeff_inclusion, HPerZero.coe_deriv,
      PeriodicSobolev.coeff_deriv, scaledFreq_bbmScale, bbmSymbol_re, norm_mul, Complex.norm_I,
      one_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    have hbw : besselWeight k ≠ 0 := (besselWeight_pos k).ne'
    rw [show besselWeight k ^ ℓ = besselWeight k ^ (ℓ - 1) * besselWeight k by
      rw [← Real.rpow_add_one hbw, sub_add_cancel]]
    field_simp; ring
  have hsummable_c : Summable (fun k : ℤ ↦
      ((besselWeight k ^ ℓ : ℝ) : ℂ) *
        inner ℂ ((bbmLinearOp β γ ℓ u).1.coeff k) (u.1.coeff k)) := by
    refine Summable.of_norm_bounded
      ((hPer_hasSum_norm_sq_bessel u.1).summable.mul_left (|β| + |γ| + 1)) fun k ↦ ?_
    rw [coeff_bbmLinearOp, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (besselWeight_rpow_nonneg k ℓ), RCLike.inner_apply, norm_mul,
      starRingEnd_apply, norm_star, norm_mul,
      show ‖u.1.coeff k‖ * (‖bbmSymbol β γ k‖ * ‖u.1.coeff k‖) =
        ‖bbmSymbol β γ k‖ * ‖u.1.coeff k‖ ^ 2 by ring,
      ← mul_assoc, mul_comm (besselWeight k ^ ℓ), mul_assoc]
    exact mul_le_mul_of_nonneg_right (norm_bbmSymbol_le β γ k)
      (mul_nonneg (besselWeight_rpow_nonneg k ℓ) (sq_nonneg _))
  rw [hinner, Complex.re_tsum hsummable_c]
  refine (HasSum.tsum_eq ?_).trans rfl
  convert hsum_rhs using 1
  funext k
  rw [coeff_bbmLinearOp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    RCLike.inner_apply, map_mul, mul_left_comm, Complex.mul_conj', ← Complex.ofReal_pow,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.conj_re]
  ring

/-- Dissipativity bound of `bbmLinearOp β γ ℓ` with exact decay rate `bbmDecayRate β γ`. -/
theorem bbmLinearOp_dissipative (β γ ℓ : ℝ) (u : HPerZero ℓ) :
    (inner ℂ (bbmLinearOp β γ ℓ u) u).re ≤ -bbmDecayRate β γ * ‖u‖ ^ 2 := by
  have hsplit := hPerZero_norm_sq_split u
  have hderiv := hPerZero_deriv_norm_sq_ge u
  rw [bbmLinearOp_inner_re, bbmDecayRate_def]
  rcases le_or_gt γ β with hle | hlt
  · rw [hsplit]
    nlinarith [min_le_left γ ((β + 4 * Real.pi ^ 2 * γ) / (1 + 4 * Real.pi ^ 2)),
      sq_nonneg ‖HPerZero.inclusion (by linarith : ℓ - 1 ≤ ℓ) u‖, sq_nonneg ‖HPerZero.deriv u‖]
  · have h2 := mul_le_mul_of_nonpos_left hderiv (by linarith : β - γ ≤ 0)
    have hcoeff : -β + (β - γ) * (4 * Real.pi ^ 2 / (1 + 4 * Real.pi ^ 2)) =
        -((β + 4 * Real.pi ^ 2 * γ) / (1 + 4 * Real.pi ^ 2)) := by
      have hden : (1 + 4 * Real.pi ^ 2 : ℝ) ≠ 0 := by positivity
      field_simp; ring
    have hcomb : -β * ‖HPerZero.inclusion (by linarith : ℓ - 1 ≤ ℓ) u‖ ^ 2 -
        γ * ‖HPerZero.deriv u‖ ^ 2 = -β * ‖u‖ ^ 2 + (β - γ) * ‖HPerZero.deriv u‖ ^ 2 := by
      rw [hsplit]; ring
    rw [hcomb]
    nlinarith [min_le_right γ ((β + 4 * Real.pi ^ 2 * γ) / (1 + 4 * Real.pi ^ 2)), sq_nonneg ‖u‖]

/-- Bounded invertibility of the linear BBM operator under
$\gamma > \max(0, -\beta / (4\pi^2))$, with sharp inverse bound
$\|A^{-1}\| \le \omega(\beta, \gamma)^{-1}$. -/
theorem bbmLinearOp_inv_bound {β γ : ℝ} (hγ : max 0 (-β / (4 * Real.pi ^ 2)) < γ) (ℓ : ℝ) :
    ∃ B : HPerZero ℓ →L[ℂ] HPerZero ℓ,
      B.comp (bbmLinearOp β γ ℓ) = ContinuousLinearMap.id ℂ (HPerZero ℓ) ∧
      (bbmLinearOp β γ ℓ).comp B = ContinuousLinearMap.id ℂ (HPerZero ℓ) ∧
      ‖B‖ ≤ (bbmDecayRate β γ)⁻¹ := by
  have hω : 0 < bbmDecayRate β γ := bbmDecayRate_pos hγ
  have hinv_le : ∀ k : ℤ, k ≠ 0 → ‖(bbmSymbol β γ k)⁻¹‖ ≤ (bbmDecayRate β γ)⁻¹ := fun k hk ↦ by
    rw [norm_inv]; exact inv_anti₀ hω (bbmDecayRate_le_norm_bbmSymbol β γ hk)
  let B := hPerZeroMultiplier ℓ (fun k ↦ (bbmSymbol β γ k)⁻¹) (bbmDecayRate β γ)⁻¹
    (inv_nonneg.2 hω.le) hinv_le
  have hne : ∀ {k : ℤ}, k ≠ 0 → bbmSymbol β γ k ≠ 0 := fun hk hz ↦ by
    have := bbmDecayRate_le_norm_bbmSymbol β γ hk; rw [hz, norm_zero] at this; linarith
  refine ⟨B, ?_, ?_, norm_hPerZeroMultiplier_le _ _ _ _ hinv_le⟩ <;>
  · ext u : 1; refine HPerZero.ext fun k ↦ ?_
    by_cases hk : k = 0
    · subst hk; simp [B, coeff_hPerZeroMultiplier, u.coeff_zero_mode]
    · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, B,
        coeff_hPerZeroMultiplier, coeff_bbmLinearOp, ← mul_assoc, inv_mul_cancel₀ (hne hk),
        mul_inv_cancel₀ (hne hk), one_mul]

end LinearOperator

/-! ### Complex-time and real-time semigroup $e^{zA}$ and Proposition 3.1 -/

section Semigroup

/-- Entire complex-time operator family $e^{zA} = \exp(z A)$ on
$H^\ell_{\mathrm{per},0}(\mathbb{T})$. -/
def bbmSemigroupOpC (β γ ℓ : ℝ) (z : ℂ) : HPerZero ℓ →L[ℂ] HPerZero ℓ :=
  NormedSpace.exp (z • bbmLinearOp β γ ℓ)

theorem bbmSemigroupOpC_def (β γ ℓ : ℝ) :
    bbmSemigroupOpC β γ ℓ = fun z : ℂ ↦ NormedSpace.exp (z • bbmLinearOp β γ ℓ) := by rfl

theorem bbmSemigroupOpC_zero (β γ ℓ : ℝ) :
    bbmSemigroupOpC β γ ℓ 0 = ContinuousLinearMap.id ℂ (HPerZero ℓ) := by
  simp [bbmSemigroupOpC]; rfl

theorem bbmSemigroupOpC_add (β γ ℓ : ℝ) (z w : ℂ) :
    bbmSemigroupOpC β γ ℓ (z + w) =
      (bbmSemigroupOpC β γ ℓ z).comp (bbmSemigroupOpC β γ ℓ w) :=
  ContinuousLinearMap.exp_add_smul (bbmLinearOp β γ ℓ) z w

/-- Fourier multiplier representation of `bbmSemigroupOpC β γ ℓ z`. -/
@[simp, grind =] theorem coeff_bbmSemigroupOpC (β γ ℓ : ℝ) (z : ℂ) (u : HPerZero ℓ) (k : ℤ) :
    (bbmSemigroupOpC β γ ℓ z u).1.coeff k = Complex.exp (z * bbmSymbol β γ k) * u.1.coeff k := by
  have hpow (n : ℕ) : (((z • bbmLinearOp β γ ℓ) ^ n) u).1.coeff k =
      (z * bbmSymbol β γ k) ^ n * u.1.coeff k := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ']
      change ((z • bbmLinearOp β γ ℓ) (((z • bbmLinearOp β γ ℓ) ^ n) u)).1.coeff k = _
      rw [smul_apply, Submodule.coe_smul, PeriodicSobolev.coeff_smul, Pi.smul_apply, smul_eq_mul,
        coeff_bbmLinearOp, ih, pow_succ']; ring
  let evalK : (HPerZero ℓ →L[ℂ] HPerZero ℓ) →L[ℂ] ℂ :=
    (HPer.coeffCLM (ℓ := ℓ) k).comp
      ((hPerZeroSubmodule ℓ).subtypeL.comp (ContinuousLinearMap.apply ℂ (HPerZero ℓ) u))
  have hevalK (T : HPerZero ℓ →L[ℂ] HPerZero ℓ) : evalK T = (T u).1.coeff k := by
    simp only [evalK, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      Submodule.coe_subtypeL, Submodule.coe_subtype, HPer.coeffCLM_apply]
  have hsum_op : HasSum (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹) • (z • bbmLinearOp β γ ℓ) ^ n)
      (bbmSemigroupOpC β γ ℓ z) := by
    rw [bbmSemigroupOpC]
    simpa only [NormedSpace.expSeries_apply_eq'] using
      NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) (z • bbmLinearOp β γ ℓ)
  have hsum_c : HasSum
      (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹) * ((z * bbmSymbol β γ k) ^ n * u.1.coeff k))
      ((bbmSemigroupOpC β γ ℓ z u).1.coeff k) := by
    rw [← hevalK]
    refine (hsum_op.map evalK evalK.continuous).congr_fun fun n ↦ ?_
    rw [Function.comp_apply, map_smul, smul_eq_mul, hevalK, hpow]
  have hsum_exp : HasSum
      (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹) * ((z * bbmSymbol β γ k) ^ n * u.1.coeff k))
      (Complex.exp (z * bbmSymbol β γ k) * u.1.coeff k) := by
    have h := (NormedSpace.expSeries_div_hasSum_exp (z * bbmSymbol β γ k)).mul_right (u.1.coeff k)
    rw [← Complex.exp_eq_exp_ℂ] at h
    exact h.congr_fun fun n ↦ by simp [div_eq_inv_mul, mul_assoc]
  exact hsum_c.unique hsum_exp

theorem norm_bbmSemigroupOpC_le (β γ ℓ : ℝ) (z : ℂ) :
    ‖bbmSemigroupOpC β γ ℓ z‖ ≤ Real.exp (‖z‖ * (|β| + |γ| + 1)) :=
  (TauCeti.norm_exp_smul_le ContinuousLinearMap.norm_id_le (bbmLinearOp β γ ℓ) z).trans <|
    Real.exp_le_exp.2 <| by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left (norm_bbmLinearOp_le β γ ℓ) (norm_nonneg z)

theorem hasDerivAt_bbmSemigroupOpC (β γ ℓ : ℝ) (z : ℂ) :
    HasDerivAt (bbmSemigroupOpC β γ ℓ) ((bbmLinearOp β γ ℓ).comp (bbmSemigroupOpC β γ ℓ z)) z :=
  hasDerivAt_exp_smul_const' (bbmLinearOp β γ ℓ) z

/-- Real-time group $e^{tA} : H^\ell_{\mathrm{per},0}(\mathbb{T}) \to
H^\ell_{\mathrm{per},0}(\mathbb{T})$ for all $t \in \mathbb{R}$. -/
def bbmSemigroupOp (β γ ℓ : ℝ) (t : ℝ) : HPerZero ℓ →L[ℂ] HPerZero ℓ :=
  bbmSemigroupOpC β γ ℓ (t : ℂ)

theorem bbmSemigroupOp_def (β γ ℓ : ℝ) :
    bbmSemigroupOp β γ ℓ = fun t : ℝ ↦ bbmSemigroupOpC β γ ℓ (t : ℂ) := by rfl

@[simp, grind =] theorem coeff_bbmSemigroupOp (β γ ℓ : ℝ) (t : ℝ) (u : HPerZero ℓ) (k : ℤ) :
    (bbmSemigroupOp β γ ℓ t u).1.coeff k =
      Complex.exp ((t : ℂ) * bbmSymbol β γ k) * u.1.coeff k :=
  coeff_bbmSemigroupOpC β γ ℓ (t : ℂ) u k

@[simp, grind =] theorem bbmSemigroupOp_zero (β γ ℓ : ℝ) :
    bbmSemigroupOp β γ ℓ 0 = ContinuousLinearMap.id ℂ (HPerZero ℓ) := by
  simpa [bbmSemigroupOp] using bbmSemigroupOpC_zero β γ ℓ

theorem bbmSemigroupOp_zero_apply (β γ ℓ : ℝ) (u : HPerZero ℓ) :
    bbmSemigroupOp β γ ℓ 0 u = u := by rw [bbmSemigroupOp_zero]; rfl

theorem bbmSemigroupOp_add (β γ ℓ : ℝ) (s t : ℝ) :
    bbmSemigroupOp β γ ℓ (s + t) =
      (bbmSemigroupOp β γ ℓ s).comp (bbmSemigroupOp β γ ℓ t) := by
  simpa [bbmSemigroupOp, Complex.ofReal_add] using bbmSemigroupOpC_add β γ ℓ (s : ℂ) (t : ℂ)

theorem bbmSemigroupOp_add_apply (β γ ℓ : ℝ) (s t : ℝ) (u : HPerZero ℓ) :
    bbmSemigroupOp β γ ℓ (s + t) u = bbmSemigroupOp β γ ℓ s (bbmSemigroupOp β γ ℓ t u) := by
  rw [bbmSemigroupOp_add]; rfl

theorem bbmSemigroupOp_sub_apply (β γ ℓ : ℝ) (s t : ℝ) (u : HPerZero ℓ) :
    bbmSemigroupOp β γ ℓ (s - t) u = bbmSemigroupOp β γ ℓ s (bbmSemigroupOp β γ ℓ (-t) u) := by
  rw [sub_eq_add_neg, bbmSemigroupOp_add_apply]

theorem bbmLinearOp_bbmSemigroupOp_comm (β γ ℓ : ℝ) (t : ℝ) (u : HPerZero ℓ) :
    bbmLinearOp β γ ℓ (bbmSemigroupOp β γ ℓ t u) =
      bbmSemigroupOp β γ ℓ t (bbmLinearOp β γ ℓ u) :=
  HPerZero.ext fun k ↦ by simp only [coeff_bbmLinearOp, coeff_bbmSemigroupOp]; ring

theorem bbmSemigroupOp_isReal (β γ ℓ : ℝ) (t : ℝ) {u : HPerZero ℓ} (hu : u.IsReal) :
    (bbmSemigroupOp β γ ℓ t u).IsReal := by
  rw [HPerZero.isReal_iff] at hu ⊢
  intro k
  simp only [coeff_bbmSemigroupOp, bbmSymbol_neg, hu k, map_mul, Complex.star_def,
    ← Complex.exp_conj, Complex.conj_ofReal]

theorem inclusion_bbmSemigroupOp {s t : ℝ} (hts : t ≤ s) (β γ τ : ℝ) (u : HPerZero s) :
    HPerZero.inclusion hts (bbmSemigroupOp β γ s τ u) =
      bbmSemigroupOp β γ t τ (HPerZero.inclusion hts u) :=
  HPerZero.ext fun k ↦ by
    simp only [HPerZero.coe_inclusion, PeriodicSobolev.coeff_inclusion, coeff_bbmSemigroupOp]

theorem hasDerivAt_bbmSemigroupOp (β γ ℓ : ℝ) (t : ℝ) :
    HasDerivAt (bbmSemigroupOp β γ ℓ) ((bbmLinearOp β γ ℓ).comp (bbmSemigroupOp β γ ℓ t)) t := by
  rw [bbmSemigroupOp_def]
  have h := ((hasDerivAt_bbmSemigroupOpC β γ ℓ (t : ℂ)).complexToReal_fderiv').comp_hasDerivAt t
    (hasDerivAt_id t).ofReal_comp
  simpa only [Function.comp_def, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, Complex.reCLM_apply, Complex.imCLM_apply,
    Complex.ofReal_re, Complex.ofReal_im, one_smul, zero_smul, smul_zero, add_zero] using h

theorem hasDerivAt_bbmSemigroupOp_restrictScalars (β γ ℓ : ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (bbmSemigroupOp β γ ℓ s).restrictScalars ℝ)
      (((bbmLinearOp β γ ℓ).comp (bbmSemigroupOp β γ ℓ t)).restrictScalars ℝ) t :=
  (ContinuousLinearMap.restrictScalarsL ℂ (HPerZero ℓ) (HPerZero ℓ) ℝ ℝ).hasFDerivAt.comp_hasDerivAt
    t (hasDerivAt_bbmSemigroupOp β γ ℓ t)

theorem continuous_bbmSemigroupOp (β γ ℓ : ℝ) : Continuous (bbmSemigroupOp β γ ℓ) :=
  continuous_iff_continuousAt.2 fun t ↦ (hasDerivAt_bbmSemigroupOp β γ ℓ t).continuousAt

theorem hasDerivAt_bbmSemigroupOp_apply (β γ ℓ : ℝ) (u : HPerZero ℓ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ bbmSemigroupOp β γ ℓ s u)
      (bbmLinearOp β γ ℓ (bbmSemigroupOp β γ ℓ t u)) t :=
  ((ContinuousLinearMap.apply ℂ (HPerZero ℓ) u).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
    t (hasDerivAt_bbmSemigroupOp β γ ℓ t)

/-- Sharp exponential decay $\|e^{tA}\| \le e^{-\omega(\beta,\gamma) t}$ for all $t \ge 0$. -/
theorem norm_bbmSemigroupOp_le (β γ ℓ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ‖bbmSemigroupOp β γ ℓ t‖ ≤ Real.exp (-bbmDecayRate β γ * t) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le fun u ↦ ?_
  refine (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg (Real.exp_pos _).le (norm_nonneg u)) two_ne_zero).1 ?_
  rw [mul_pow, HPerZero.norm_eq, HPerZero.norm_eq]
  refine hasSum_le (fun k ↦ ?_) (hPer_hasSum_norm_sq_bessel (bbmSemigroupOp β γ ℓ t u).1)
    ((hPer_hasSum_norm_sq_bessel u.1).mul_left (Real.exp (-bbmDecayRate β γ * t) ^ 2))
  by_cases hk : k = 0
  · subst hk; simp [u.coeff_zero_mode]
  · rw [coeff_bbmSemigroupOp, norm_mul, Complex.norm_exp, mul_pow, ← mul_assoc,
      mul_comm (besselWeight k ^ ℓ), mul_assoc]
    have hre : ((t : ℂ) * bbmSymbol β γ k).re ≤ -bbmDecayRate β γ * t := by
      rw [Complex.re_ofReal_mul]
      linarith [mul_le_mul_of_nonneg_left (bbmSymbol_re_le_neg_decayRate β γ hk) ht]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.2 hre) 2)
      (mul_nonneg (besselWeight_rpow_nonneg k ℓ) (sq_nonneg _))

theorem norm_bbmSemigroupOp_apply_le (β γ ℓ : ℝ) {t : ℝ} (ht : 0 ≤ t) (u : HPerZero ℓ) :
    ‖bbmSemigroupOp β γ ℓ t u‖ ≤ Real.exp (-bbmDecayRate β γ * t) * ‖u‖ :=
  ((bbmSemigroupOp β γ ℓ t).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right (norm_bbmSemigroupOp_le β γ ℓ ht) (norm_nonneg u))

/-- The strongly continuous $C_0$-semigroup generated by the linear BBM operator on
$H^\ell_{\mathrm{per},0}(\mathbb{T})$. -/
def bbmSemigroup (β γ ℓ : ℝ) :
    TauCeti.Semigroups.StronglyContinuousSemigroup (HPerZero ℓ) where
  toFun t := (bbmSemigroupOp β γ ℓ (t : ℝ)).restrictScalars ℝ
  map_zero' := by ext u : 1; exact bbmSemigroupOp_zero_apply β γ ℓ u
  map_add' s t := by ext u : 1; exact bbmSemigroupOp_add_apply β γ ℓ s t u
  continuousAt_zero' u :=
    (((continuous_bbmSemigroupOp β γ ℓ).comp continuous_subtype_val).clm_apply
      continuous_const).continuousAt

@[simp, grind =] theorem bbmSemigroup_apply (β γ ℓ : ℝ) (t : ℝ≥0) (u : HPerZero ℓ) :
    bbmSemigroup β γ ℓ t u = bbmSemigroupOp β γ ℓ (t : ℝ) u := by rfl

theorem bbmSemigroup_realOperator_apply (β γ ℓ : ℝ) {t : ℝ} (ht : 0 ≤ t) (u : HPerZero ℓ) :
    (bbmSemigroup β γ ℓ).realOperator t u = bbmSemigroupOp β γ ℓ t u := by
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def, bbmSemigroup_apply,
    Real.coe_toNNReal t ht]

theorem bbmSemigroup_isComplexLinear (β γ ℓ : ℝ) : (bbmSemigroup β γ ℓ).IsComplexLinear := by
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.isComplexLinear_iff]
  intro t z u; exact map_smul (bbmSemigroupOp β γ ℓ (t : ℝ)) z u

theorem bbmSemigroup_complexLinearOperator (β γ ℓ : ℝ) (t : ℝ≥0) :
    (bbmSemigroup β γ ℓ).complexLinearOperator (bbmSemigroup_isComplexLinear β γ ℓ) t =
      bbmSemigroupOp β γ ℓ (t : ℝ) := by
  ext u : 1
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.complexLinearOperator_apply,
    bbmSemigroup_apply]

theorem bbmSemigroup_generator_eq (β γ ℓ : ℝ) :
    (bbmSemigroup β γ ℓ).generator = bbmLinearPMap β γ ℓ := by
  refine ((bbmSemigroup β γ ℓ).generator_eq_toPMap_top_of_forall_tendsto
    (bbmLinearOpReal β γ ℓ : HPerZero ℓ →ₗ[ℝ] HPerZero ℓ) fun u ↦ ?_).2
  have hd := hasDerivAt_bbmSemigroupOp_apply β γ ℓ u 0
  rw [bbmSemigroupOp_zero_apply] at hd
  refine hd.tendsto_slope_zero_right.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simp only [one_div, zero_add, bbmSemigroupOp_zero_apply,
    bbmSemigroup_realOperator_apply β γ ℓ ht.le]

theorem bbmSemigroup_eq_ofBounded (β γ ℓ : ℝ) :
    bbmSemigroup β γ ℓ =
      TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded (bbmLinearOpReal β γ ℓ) :=
  TauCeti.Semigroups.StronglyContinuousSemigroup.eq_ofBounded_of_generator_eq
    (bbmLinearOpReal β γ ℓ) (bbmSemigroup_generator_eq β γ ℓ)

theorem bbmSemigroup_complexGenerator_eq (β γ ℓ : ℝ) :
    (bbmSemigroup β γ ℓ).complexGenerator (bbmSemigroup_isComplexLinear β γ ℓ) =
      bbmLinearPMapC β γ ℓ := by
  refine (bbmSemigroup β γ ℓ).complexGenerator_eq_of_generator_eq_restrictScalars
    (bbmSemigroup_isComplexLinear β γ ℓ) ?_
  rw [bbmSemigroup_generator_eq]
  exact LinearPMap.ext (by ext u; simp [bbmLinearPMap, bbmLinearPMapC]) fun _ _ _ ↦ by
    rw [LinearPMap.restrictScalars_apply]; rfl

/-- `bbmSemigroup β γ ℓ` is an analytic $C_0$-semigroup on `HPerZero ℓ`. -/
theorem bbmSemigroup_isAnalyticSemigroup (β γ ℓ : ℝ) :
    (bbmSemigroup β γ ℓ).IsAnalyticSemigroup (bbmSemigroup_isComplexLinear β γ ℓ) := by
  set M : ℝ := |β| + |γ| + 1
  set r : ℝ := 2 * M
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.isAnalyticSemigroup_iff]
  refine ⟨r, ?_⟩
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.isBoundedAnalyticSemigroup_iff]
  let T_ext : ℂ → HPerZero ℓ →L[ℂ] HPerZero ℓ :=
    fun z ↦ Complex.exp (-(r : ℂ) * z) • bbmSemigroupOpC β γ ℓ z
  refine ⟨Real.pi / 4, ⟨by positivity, by linarith [Real.pi_pos]⟩, T_ext, ?_⟩
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.isBoundedAnalyticExtension_iff]
  refine ⟨by positivity, ?_, ?_, 1, zero_le_one, ?_⟩
  · exact ((Complex.differentiable_exp.comp
      ((differentiable_const (-(r : ℂ))).mul differentiable_id)).smul
      fun z ↦ (hasDerivAt_bbmSemigroupOpC β γ ℓ z).differentiableAt).differentiableOn
  · intro t ht; ext u : 1
    rw [TauCeti.Semigroups.StronglyContinuousSemigroup.complexLinearOperator_apply,
      TauCeti.Semigroups.StronglyContinuousSemigroup.expShift_apply_apply,
      bbmSemigroup_apply, Real.coe_toNNReal t ht.le]
    dsimp only [T_ext]
    rw [smul_apply, show -(r : ℂ) * (t : ℂ) = ((-(r * t) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, Complex.coe_smul]; rfl
  · intro z hz
    have hre_ge : ‖z‖ / 2 ≤ z.re := by
      have harg : |z.arg| < Real.pi / 4 := (Complex.mem_openSector_iff.1 hz).2
      have h1 : Real.cos (Real.pi / 4) ≤ Real.cos z.arg := by
        rw [← Real.cos_abs z.arg]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) harg.le
      rw [Real.cos_pi_div_four] at h1
      have hsq : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      rw [← Complex.norm_mul_cos_arg z]; nlinarith [norm_nonneg z]
    dsimp only [T_ext]
    rw [norm_smul, Complex.norm_exp, show (-(r : ℂ) * z).re = -r * z.re by simp [Complex.mul_re]]
    calc Real.exp (-r * z.re) * ‖bbmSemigroupOpC β γ ℓ z‖
        ≤ Real.exp (-r * z.re) * Real.exp (‖z‖ * M) :=
          mul_le_mul_of_nonneg_left (norm_bbmSemigroupOpC_le β γ ℓ z) (Real.exp_pos _).le
      _ = Real.exp (-r * z.re + ‖z‖ * M) := (Real.exp_add _ _).symm
      _ ≤ Real.exp 0 := Real.exp_le_exp.2 (by
          dsimp only [r, M]; nlinarith [abs_nonneg β, abs_nonneg γ])
      _ = 1 := Real.exp_zero

theorem bbmSemigroup_hasGrowthBound (β γ ℓ : ℝ) :
    (bbmSemigroup β γ ℓ).HasGrowthBound (-bbmDecayRate β γ) 1 := by
  refine TauCeti.Semigroups.StronglyContinuousSemigroup.hasGrowthBound_of_bound le_rfl fun t ht ↦ ?_
  rw [one_mul]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le fun u ↦ ?_
  rw [bbmSemigroup_realOperator_apply β γ ℓ ht]
  exact norm_bbmSemigroupOp_apply_le β γ ℓ ht u

/-- Under $\gamma > \max(0, -\beta / (4\pi^2))$, `bbmLinearPMap β γ ℓ` is dissipative. -/
theorem bbmLinearPMap_isDissipative {β γ : ℝ} (hγ : max 0 (-β / (4 * Real.pi ^ 2)) < γ) (ℓ : ℝ) :
    TauCeti.Semigroups.IsDissipative (bbmLinearPMap β γ ℓ) := by
  rw [TauCeti.Semigroups.isDissipative_iff]
  intro lam hlam x
  have hω : 0 < bbmDecayRate β γ := bbmDecayRate_pos hγ
  have hgb := (bbmSemigroup_hasGrowthBound β γ ℓ).mono_omega (by linarith : -bbmDecayRate β γ ≤ 0)
  have hgen := bbmSemigroup_generator_eq β γ ℓ
  have hnorm := (bbmSemigroup β γ ℓ).norm_le_norm_smul_sub_generator hgb hlam
    ⟨(x : HPerZero ℓ), by rw [hgen]; exact x.2⟩
  have hfn : ∀ (T : HPerZero ℓ →ₗ.[ℝ] HPerZero ℓ) (h : T = bbmLinearPMap β γ ℓ),
      T ⟨(x : HPerZero ℓ), by rw [h]; exact x.2⟩ = bbmLinearPMap β γ ℓ x := by
    rintro _ rfl; rfl
  have heq := hfn (bbmSemigroup β γ ℓ).generator hgen
  rw [heq, sub_zero, one_div, inv_mul_eq_div, le_div_iff₀' hlam] at hnorm
  exact hnorm

/-- Repaired Proposition 3.1: under the corrected damping condition
$\gamma > \max(0, -\beta / (4\pi^2))$, the operator $A$ is closed on
$H^\ell_{\mathrm{per},0}(\mathbb{T})$ and generates an analytic $C_0$-semigroup
`bbmSemigroup β γ ℓ` satisfying $\|e^{At}\| \le e^{-\omega t}$ for all $t \ge 0$ with
$\omega = \omega(\beta, \gamma) > 0$. -/
theorem prop3_1_bbm_semigroup {β γ ℓ : ℝ} (_hℓ : 0 ≤ ℓ)
    (hγ : max 0 (-β / (4 * Real.pi ^ 2)) < γ) :
    (bbmLinearPMap β γ ℓ).IsClosed ∧
      (bbmSemigroup β γ ℓ).generator = bbmLinearPMap β γ ℓ ∧
      (bbmSemigroup β γ ℓ).IsAnalyticSemigroup (bbmSemigroup_isComplexLinear β γ ℓ) ∧
      ∃ ω > 0, (bbmSemigroup β γ ℓ).HasGrowthBound (-ω) 1 ∧
        ∀ t : ℝ, 0 ≤ t → ‖(bbmSemigroup β γ ℓ).realOperator t‖ ≤ Real.exp (-ω * t) := by
  have hgen := bbmSemigroup_generator_eq β γ ℓ
  have hclosed : (bbmLinearPMap β γ ℓ).IsClosed := by
    rw [← hgen]; exact (bbmSemigroup β γ ℓ).isClosed_generator
  have hgb := bbmSemigroup_hasGrowthBound β γ ℓ
  refine ⟨hclosed, hgen, bbmSemigroup_isAnalyticSemigroup β γ ℓ,
    bbmDecayRate β γ, bbmDecayRate_pos hγ, hgb, fun t ht ↦ ?_⟩
  simpa only [one_mul] using hgb.bound t ht

end Semigroup

end Papers.arxiv_2607_23431
