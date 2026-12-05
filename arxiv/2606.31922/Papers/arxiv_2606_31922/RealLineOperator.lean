module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitali Vougalter, "Solvability in the sense
   of sequences for certain non-Fredholm operators with a drift and Laplace and bi-Laplace
   operators", arXiv:2606.31922, https://arxiv.org/abs/2606.31922v1. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_31922/README.md.
-/

public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace
public import Papers.arxiv_2606_31922.SymbolBounds
public import TauCeti.Analysis.Sobolev.WeakDeriv.TemperedDistribution
import TauCeti.Analysis.Distribution.Sobolev
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.L2Multiplier

/-!
# Whole Real Line Drift-Bi-Laplace Operator and $H^4(\mathbb{R})$ Norm Equivalence

This module constructs the fourth-order non-selfadjoint differential operator
$L_{a,b} u = -u'' + u^{(4)} - b u' - a u$ as `realLineOp a b : H^{4}(ℝ) →L[ℂ] Lp ℂ 2 volume`,
proves its agreement with $-\Delta u + \Delta^2 u - b \partial_1 u - a u$ in tempered
distributions and weak derivatives and its Fourier multiplier formula $\lambda_{a,b}(2\pi \xi)$,
and proves equivalence of $\sqrt{\|u\|_{L^2}^2 + \|u^{(4)}\|_{L^2}^2}$ with the canonical
`H^{4}(ℝ)` norm.

## Main declarations

- `Papers.arxiv_2606_31922.realLineSymbol`, `realH4ToL2`, `fourthDerivRealLp`, `realLineOp`.
- `Papers.arxiv_2606_31922.toTemperedDistribution_realLineOp`, `fourier_realLineOp_ae`.
- `Papers.arxiv_2606_31922.realH4PaperNorm`, `realH4PaperNorm_equiv`,
  `tendsto_realH4PaperNorm_sub_iff`.

## Source correspondence

- Source paper: Vitali Vougalter, `arXiv:2606.31922v1` (`seqdrnbif.tex`).
- Operator $L_{a,b}$, symbol, and $H^4(\mathbb{R})$ norm: `seqdrnbif.tex`, Section 1.

## Formalization Notes

None. Formalized under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2606_31922

open scoped BesselPotentialSpace BoundedContinuousFunction ENNReal Laplacian LineDeriv
  SchwartzMap Topology
open Filter FourierTransform MeasureTheory TemperedDistribution

/-- The Fourier multiplier $\lambda_{a,b}(2\pi \xi)$ of $-\partial_x^2 + \partial_x^4 - b\partial_x
- a$ under the unitary Fourier transform $\int_{\mathbb{R}} f(x) e^{-2\pi i \xi x}\,dx$. -/
@[expose] noncomputable def realLineSymbol (a b ξ : ℝ) : ℂ := symbol a b (2 * Real.pi * ξ)

theorem realLineSymbol_def (a b ξ : ℝ) : realLineSymbol a b ξ = symbol a b (2 * Real.pi * ξ) := rfl

@[simp]
theorem realLineSymbol_zero (a b : ℝ) : realLineSymbol a b 0 = ((-a : ℝ) : ℂ) := by
  simp [realLineSymbol]

/-- Nonvanishing of $\lambda_{a,b}(2\pi \xi)$ whenever $b \ne 0$ and either $a > 0$ or $\xi \ne 0$.
-/
theorem realLineSymbol_ne_zero {a b : ℝ} (hb : b ≠ 0) {ξ : ℝ} (h : 0 < a ∨ ξ ≠ 0) :
    realLineSymbol a b ξ ≠ 0 :=
  symbol_ne_zero hb (h.imp_right (mul_ne_zero Real.two_pi_pos.ne'))

/-- Polynomial temperate growth of $\xi \mapsto \lambda_{a,b}(2\pi \xi)$. -/
theorem hasTemperateGrowth_realLineSymbol (a b : ℝ) :
    (realLineSymbol a b).HasTemperateGrowth := by
  unfold realLineSymbol; simp only [symbol_def]; fun_prop

/-! ### Bounded Fourier Multipliers from `H^{4}(ℝ)` to `L^2(ℝ)` -/

private theorem besselWeight_rpow_neg_two_eq (ξ : ℝ) :
    (1 + ‖ξ‖ ^ 2) ^ (-2 : ℝ) = ((1 + ξ ^ 2) ^ 2)⁻¹ := by
  have hnorm : ‖ξ‖ ^ 2 = ξ ^ 2 := Real.norm_eq_abs ξ ▸ sq_abs ξ
  rw [hnorm, Real.rpow_neg (by positivity), ← Real.rpow_natCast]; norm_num

private theorem besselWeight_mul_rpow_neg_two (ξ : ℝ) :
    ((1 + ‖ξ‖ ^ 2) ^ ((4 : ℝ) / 2) : ℝ) * ((1 + ‖ξ‖ ^ 2) ^ (-2 : ℝ) : ℝ) = 1 := by
  rw [← Real.rpow_add (by positivity)]; norm_num

private theorem memLp_top_reducedMultiplier (P : ℝ → ℂ) (hP_temp : P.HasTemperateGrowth)
    (C : ℝ) (hP_bdd : ∀ ξ : ℝ, ‖P ξ‖ ≤ C * (1 + ξ ^ 2) ^ 2) :
    MemLp (fun ξ : ℝ ↦ P ξ * (((1 + ‖ξ‖ ^ 2) ^ (-2 : ℝ) : ℝ) : ℂ)) ∞
      (volume : Measure ℝ) := by
  let m : ℝ → ℂ := fun ξ ↦ P ξ * (((1 + ‖ξ‖ ^ 2) ^ (-2 : ℝ) : ℝ) : ℂ)
  have hm_temp : m.HasTemperateGrowth := by fun_prop
  have hm_bdd : ∀ ξ : ℝ, ‖m ξ‖ ≤ max C 0 := fun ξ ↦ by
    have hpos : 0 < (1 + ξ ^ 2) ^ 2 := by positivity
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, besselWeight_rpow_neg_two_eq,
      abs_of_pos (inv_pos.mpr hpos)]
    calc ‖P ξ‖ * ((1 + ξ ^ 2) ^ 2)⁻¹
        ≤ (C * (1 + ξ ^ 2) ^ 2) * ((1 + ξ ^ 2) ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right (hP_bdd ξ) (inv_nonneg.mpr hpos.le)
      _ = C := by field_simp [hpos.ne']
      _ ≤ max C 0 := le_max_left C 0
  exact (BoundedContinuousFunction.ofNormedAddCommGroup m hm_temp.1.continuous
    (max C 0) hm_bdd).memLp_top

private noncomputable def h4MultiplierCLM (P : ℝ → ℂ) (hP_temp : P.HasTemperateGrowth)
    (C : ℝ) (hP_bdd : ∀ ξ : ℝ, ‖P ξ‖ ≤ C * (1 + ξ ^ 2) ^ 2) :
    H^{4}(ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  MeasureTheory.Lp.fourierMultiplierCLM ℂ
    ((memLp_top_reducedMultiplier P hP_temp C hP_bdd).toLp
      (fun ξ : ℝ ↦ P ξ * (((1 + ‖ξ‖ ^ 2) ^ (-2 : ℝ) : ℝ) : ℂ))) ∘L
    (BesselPotentialSpace.toLpₗᵢ ℝ ℂ 4 2).toLinearIsometry.toContinuousLinearMap

private theorem fourier_h4MultiplierCLM_toLp_ae (P : ℝ → ℂ) (hP_temp : P.HasTemperateGrowth)
    (C : ℝ) (hP_bdd : ∀ ξ : ℝ, ‖P ξ‖ ≤ C * (1 + ξ ^ 2) ^ 2) (u : H^{4}(ℝ)) :
    ∀ᵐ ξ : ℝ, (𝓕 (h4MultiplierCLM P hP_temp C hP_bdd u) : Lp ℂ 2 (volume : Measure ℝ)) ξ =
      P ξ * (((1 + ξ ^ 2) ^ 2 : ℝ) : ℂ)⁻¹ *
        (𝓕 u.toLp : Lp ℂ 2 (volume : Measure ℝ)) ξ := by
  let mLp := (memLp_top_reducedMultiplier P hP_temp C hP_bdd).toLp
    (fun ξ : ℝ ↦ P ξ * (((1 + ‖ξ‖ ^ 2) ^ (-2 : ℝ) : ℝ) : ℂ))
  have heq : (𝓕 (h4MultiplierCLM P hP_temp C hP_bdd u) : Lp ℂ 2 (volume : Measure ℝ)) =
      mLp • (𝓕 u.toLp : Lp ℂ 2 (volume : Measure ℝ)) := by
    simp [h4MultiplierCLM, mLp, MeasureTheory.Lp.fourier_fourierMultiplierCLM]
  filter_upwards [heq ▸ MeasureTheory.Lp.coeFn_lpSMul mLp
    (𝓕 u.toLp : Lp ℂ 2 (volume : Measure ℝ)),
    MemLp.coeFn_toLp (memLp_top_reducedMultiplier P hP_temp C hP_bdd)] with ξ hsmul hcoef
  rw [hsmul, Pi.smul_apply', smul_eq_mul]
  change mLp ξ * (𝓕 u.toLp : Lp ℂ 2 (volume : Measure ℝ)) ξ = _
  rw [hcoef, besselWeight_rpow_neg_two_eq, Complex.ofReal_inv]

private theorem toTemperedDistribution_h4MultiplierCLM (P : ℝ → ℂ)
    (hP_temp : P.HasTemperateGrowth) (C : ℝ)
    (hP_bdd : ∀ ξ : ℝ, ‖P ξ‖ ≤ C * (1 + ξ ^ 2) ^ 2) (u : H^{4}(ℝ)) :
    (h4MultiplierCLM P hP_temp C hP_bdd u : 𝓢'(ℝ, ℂ)) =
      TemperedDistribution.fourierMultiplierCLM ℂ P (u : 𝓢'(ℝ, ℂ)) := by
  let m : ℝ → ℂ := fun ξ ↦ P ξ * (((1 + ‖ξ‖ ^ 2) ^ (-2 : ℝ) : ℝ) : ℂ)
  have hm_temp : m.HasTemperateGrowth := by fun_prop
  rw [h4MultiplierCLM, ContinuousLinearMap.comp_apply]
  simp only [LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    BesselPotentialSpace.toLpₗᵢ_apply]
  rw [← MeasureTheory.Lp.fourierMultiplierCLM_toTemperedDistribution_eq (f := u.toLp) hm_temp
      (memLp_top_reducedMultiplier P hP_temp C hP_bdd),
    ← u.bessel_toDistr_eq_toLp, besselPotential,
    TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply (by fun_prop) hm_temp]
  congr 2; ext ξ; simp only [Pi.mul_apply, m]
  calc (((1 + ‖ξ‖ ^ 2) ^ ((4 : ℝ) / 2) : ℝ) : ℂ) *
        (P ξ * (((1 + ‖ξ‖ ^ 2) ^ (-2 : ℝ) : ℝ) : ℂ))
      = P ξ * ((((1 + ‖ξ‖ ^ 2) ^ ((4 : ℝ) / 2) : ℝ) *
          ((1 + ‖ξ‖ ^ 2) ^ (-2 : ℝ) : ℝ) : ℝ) : ℂ) := by push_cast; ring
    _ = P ξ := by rw [besselWeight_mul_rpow_neg_two]; simp

/-! ### Embedding $H^4(\mathbb{R}) \hookrightarrow L^2(\mathbb{R})$ and Weak Derivatives -/

private theorem norm_derivMult_le_bessel (k : ℕ) (hk : k ≤ 4) (ξ : ℝ) :
    ‖(2 * Real.pi * Complex.I * (ξ : ℂ)) ^ k‖ ≤ (2 * Real.pi) ^ k * (1 + ξ ^ 2) ^ 2 := by
  have h1 : |ξ| ≤ 1 + ξ ^ 2 := by nlinarith [sq_nonneg (1 - |ξ|), sq_abs ξ]
  have h2 : |ξ| ^ 2 ≤ 1 + ξ ^ 2 := by rw [sq_abs]; linarith [sq_nonneg ξ]
  have hpow : |ξ| ^ k ≤ (1 + ξ ^ 2) ^ 2 := by
    interval_cases k
    · rw [pow_zero]; nlinarith [sq_nonneg ξ, sq_nonneg (ξ ^ 2)]
    · rw [pow_one]; nlinarith [sq_nonneg (1 + ξ ^ 2), sq_nonneg ξ]
    · nlinarith [sq_nonneg (1 + ξ ^ 2), sq_nonneg ξ]
    · exact (by ring : |ξ| ^ 3 = |ξ| * |ξ| ^ 2).trans_le
        ((mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq (sq _).symm)
    · calc |ξ| ^ 4 = (|ξ| ^ 2) ^ 2 := by ring
        _ = (ξ ^ 2) ^ 2 := by rw [sq_abs]
        _ ≤ (1 + ξ ^ 2) ^ 2 := by nlinarith [sq_nonneg ξ]
  rw [norm_pow, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, mul_pow]
  exact mul_le_mul_of_nonneg_left hpow (by positivity)

private noncomputable def derivRealLp (k : ℕ) (hk : k ≤ 4) :
    H^{4}(ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  h4MultiplierCLM (fun ξ : ℝ ↦ (2 * Real.pi * Complex.I * (ξ : ℂ)) ^ k)
    (by fun_prop) ((2 * Real.pi) ^ k) (norm_derivMult_le_bessel k hk)

/-- Continuous linear embedding $H^4(\mathbb{R}; \mathbb{C}) \hookrightarrow
L^2(\mathbb{R}; \mathbb{C})$ sending each $u \in H^4(\mathbb{R})$ to its $L^2$ representative. -/
noncomputable def realH4ToL2 : H^{4}(ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  derivRealLp 0 (by decide)

/-- First weak derivative operator $u \mapsto u'$ on $H^4(\mathbb{R}; \mathbb{C})$. -/
noncomputable def firstDerivRealLp : H^{4}(ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  derivRealLp 1 (by decide)

/-- Second weak derivative operator $u \mapsto u''$ on $H^4(\mathbb{R}; \mathbb{C})$. -/
noncomputable def secondDerivRealLp : H^{4}(ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  derivRealLp 2 (by decide)

/-- Third weak derivative operator $u \mapsto u'''$ on $H^4(\mathbb{R}; \mathbb{C})$. -/
noncomputable def thirdDerivRealLp : H^{4}(ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  derivRealLp 3 (by decide)

/-- Fourth weak derivative operator $u \mapsto u^{(4)}$ on $H^4(\mathbb{R}; \mathbb{C})$. -/
noncomputable def fourthDerivRealLp : H^{4}(ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  derivRealLp 4 (by decide)

@[simp]
theorem toTemperedDistribution_realH4ToL2 (u : H^{4}(ℝ)) :
    (realH4ToL2 u : 𝓢'(ℝ, ℂ)) = (u : 𝓢'(ℝ, ℂ)) := by
  rw [realH4ToL2, derivRealLp, toTemperedDistribution_h4MultiplierCLM]; simp

/-- Injectivity of the canonical embedding $H^4(\mathbb{R}; \mathbb{C}) \hookrightarrow
L^2(\mathbb{R}; \mathbb{C})$. -/
theorem realH4ToL2_injective : Function.Injective realH4ToL2 := fun _ _ h ↦ by
  ext1; simpa using congrArg (fun v : Lp ℂ 2 (volume : Measure ℝ) ↦ (v : 𝓢'(ℝ, ℂ))) h

/-- Almost-everywhere relation between the $L^2$ Fourier transforms of `realH4ToL2 u` and
`u.toLp`. -/
theorem fourier_realH4ToL2_ae (u : H^{4}(ℝ)) :
    ∀ᵐ ξ : ℝ, (𝓕 (realH4ToL2 u) : Lp ℂ 2 (volume : Measure ℝ)) ξ =
      (((1 + ξ ^ 2) ^ 2 : ℝ) : ℂ)⁻¹ * (𝓕 u.toLp : Lp ℂ 2 (volume : Measure ℝ)) ξ := by
  rw [realH4ToL2, derivRealLp]
  filter_upwards [fourier_h4MultiplierCLM_toLp_ae
    (fun ξ : ℝ ↦ (2 * Real.pi * Complex.I * (ξ : ℂ)) ^ 0) (by fun_prop) ((2 * Real.pi) ^ 0)
    (norm_derivMult_le_bessel 0 (by decide)) u] with ξ hξ
  simpa using hξ

/-- Almost-everywhere Bessel-weight multiplier relation for `𝓕 u.toLp` in terms of
`𝓕 (realH4ToL2 u)`. -/
theorem fourier_toLp_eq_bessel_mul_fourier_realH4ToL2_ae (u : H^{4}(ℝ)) :
    ∀ᵐ ξ : ℝ, (𝓕 u.toLp : Lp ℂ 2 (volume : Measure ℝ)) ξ =
      (((1 + ξ ^ 2) ^ 2 : ℝ) : ℂ) * (𝓕 (realH4ToL2 u) : Lp ℂ 2 (volume : Measure ℝ)) ξ := by
  filter_upwards [fourier_realH4ToL2_ae u] with ξ hξ
  have hne : (((1 + ξ ^ 2) ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [hξ, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

private theorem fourier_derivRealLp_ae (k : ℕ) (hk : k ≤ 4) (u : H^{4}(ℝ)) :
    ∀ᵐ ξ : ℝ, (𝓕 (derivRealLp k hk u) : Lp ℂ 2 (volume : Measure ℝ)) ξ =
      (2 * Real.pi * Complex.I * (ξ : ℂ)) ^ k *
        (𝓕 (realH4ToL2 u) : Lp ℂ 2 (volume : Measure ℝ)) ξ := by
  rw [derivRealLp]
  filter_upwards [fourier_h4MultiplierCLM_toLp_ae
    (fun ξ : ℝ ↦ (2 * Real.pi * Complex.I * (ξ : ℂ)) ^ k) (by fun_prop) ((2 * Real.pi) ^ k)
    (norm_derivMult_le_bessel k hk) u, fourier_realH4ToL2_ae u] with ξ hP h0
  rw [hP, h0]; ring

private theorem fourierMultiplierCLM_smul_apply {g : ℝ → ℂ} (hg : g.HasTemperateGrowth)
    (c : ℂ) (f : 𝓢'(ℝ, ℂ)) :
    c • TemperedDistribution.fourierMultiplierCLM ℂ g f =
      TemperedDistribution.fourierMultiplierCLM ℂ (c • g) f := by
  rw [TemperedDistribution.fourierMultiplierCLM_smul hg, smul_apply]

private theorem lineDeriv_one_eq_fourierMultiplier (f : 𝓢'(ℝ, ℂ)) :
    ∂_{(1 : ℝ)} f = TemperedDistribution.fourierMultiplierCLM ℂ
      (fun ξ : ℝ ↦ 2 * Real.pi * Complex.I * (ξ : ℂ)) f := by
  rw [TemperedDistribution.lineDeriv_eq_fourierMultiplierCLM,
    fourierMultiplierCLM_smul_apply (by fun_prop)]
  congr 2; ext ξ; simp [mul_comm]

private theorem laplacian_eq_fourierMultiplier_real (f : 𝓢'(ℝ, ℂ)) :
    Δ f = TemperedDistribution.fourierMultiplierCLM ℂ
      (fun ξ : ℝ ↦ (2 * Real.pi * Complex.I * (ξ : ℂ)) ^ 2) f := by
  rw [TemperedDistribution.laplacian_eq_fourierMultiplierCLM,
    ← Complex.coe_smul, fourierMultiplierCLM_smul_apply (by fun_prop)]
  congr 2; ext ξ
  have hnorm : ‖ξ‖ ^ 2 = ξ ^ 2 := Real.norm_eq_abs ξ ▸ sq_abs ξ
  rw [Pi.smul_apply, hnorm, smul_eq_mul]; push_cast
  calc -(2 * (Real.pi : ℂ)) ^ 2 * (ξ : ℂ) ^ 2
      = (2 * (Real.pi : ℂ)) ^ 2 * (ξ : ℂ) ^ 2 * (-1) := by ring
    _ = (2 * (Real.pi : ℂ)) ^ 2 * (ξ : ℂ) ^ 2 * Complex.I ^ 2 := by rw [Complex.I_sq]
    _ = (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ^ 2 := by ring

private theorem lineDeriv_one_fourierMultiplier_pow (k : ℕ) (f : 𝓢'(ℝ, ℂ)) :
    ∂_{(1 : ℝ)} (TemperedDistribution.fourierMultiplierCLM ℂ
      (fun ξ : ℝ ↦ (2 * Real.pi * Complex.I * (ξ : ℂ)) ^ k) f) =
      TemperedDistribution.fourierMultiplierCLM ℂ
        (fun ξ : ℝ ↦ (2 * Real.pi * Complex.I * (ξ : ℂ)) ^ (k + 1)) f := by
  rw [lineDeriv_one_eq_fourierMultiplier,
    TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply
      (by fun_prop) (by fun_prop)]
  congr 2

private theorem hasWeakLineDerivOn_derivRealLp (k : ℕ) (hk : k + 1 ≤ 4) (u : H^{4}(ℝ)) :
    TauCeti.HasWeakLineDerivOn volume ⊤ (derivRealLp k (Nat.le_of_succ_le hk) u)
      (derivRealLp (k + 1) hk u) (1 : ℝ) := by
  rw [TauCeti.hasWeakLineDerivOn_iff_lineDerivOp_toTemperedDistribution_eq]
  change ∂_{(1 : ℝ)} (derivRealLp k (Nat.le_of_succ_le hk) u : 𝓢'(ℝ, ℂ)) =
    (derivRealLp (k + 1) hk u : 𝓢'(ℝ, ℂ))
  rw [derivRealLp, derivRealLp, toTemperedDistribution_h4MultiplierCLM,
    toTemperedDistribution_h4MultiplierCLM, lineDeriv_one_fourierMultiplier_pow]

@[simp]
theorem toTemperedDistribution_firstDerivRealLp (u : H^{4}(ℝ)) :
    (firstDerivRealLp u : 𝓢'(ℝ, ℂ)) = ∂_{(1 : ℝ)} (u : 𝓢'(ℝ, ℂ)) := by
  rw [firstDerivRealLp, derivRealLp, toTemperedDistribution_h4MultiplierCLM,
    lineDeriv_one_eq_fourierMultiplier]
  congr 2; ext ξ; simp

@[simp]
theorem toTemperedDistribution_secondDerivRealLp (u : H^{4}(ℝ)) :
    (secondDerivRealLp u : 𝓢'(ℝ, ℂ)) = Δ (u : 𝓢'(ℝ, ℂ)) := by
  rw [secondDerivRealLp, derivRealLp, toTemperedDistribution_h4MultiplierCLM,
    laplacian_eq_fourierMultiplier_real]

@[simp]
theorem toTemperedDistribution_thirdDerivRealLp (u : H^{4}(ℝ)) :
    (thirdDerivRealLp u : 𝓢'(ℝ, ℂ)) = ∂_{(1 : ℝ)} (Δ (u : 𝓢'(ℝ, ℂ))) := by
  rw [thirdDerivRealLp, derivRealLp, toTemperedDistribution_h4MultiplierCLM,
    laplacian_eq_fourierMultiplier_real, lineDeriv_one_fourierMultiplier_pow]

@[simp]
theorem toTemperedDistribution_fourthDerivRealLp (u : H^{4}(ℝ)) :
    (fourthDerivRealLp u : 𝓢'(ℝ, ℂ)) = Δ (Δ (u : 𝓢'(ℝ, ℂ))) := by
  rw [fourthDerivRealLp, derivRealLp, toTemperedDistribution_h4MultiplierCLM,
    laplacian_eq_fourierMultiplier_real (Δ (u : 𝓢'(ℝ, ℂ))),
    laplacian_eq_fourierMultiplier_real (u : 𝓢'(ℝ, ℂ)),
    TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply
      (by fun_prop) (by fun_prop)]
  congr 2; ext ξ; simp only [Pi.mul_apply]; ring

/-- Every $u \in H^4(\mathbb{R})$ possesses four successive $L^2(\mathbb{R})$ weak derivatives
$u', u'', u''', u^{(4)}$ on $\mathbb{R}$. -/
theorem hasWeakLineDerivOn_realH4 (u : H^{4}(ℝ)) :
    TauCeti.HasWeakLineDerivOn volume ⊤ (realH4ToL2 u) (firstDerivRealLp u) (1 : ℝ) ∧
      TauCeti.HasWeakLineDerivOn volume ⊤ (firstDerivRealLp u) (secondDerivRealLp u) (1 : ℝ) ∧
      TauCeti.HasWeakLineDerivOn volume ⊤ (secondDerivRealLp u) (thirdDerivRealLp u) (1 : ℝ) ∧
      TauCeti.HasWeakLineDerivOn volume ⊤ (thirdDerivRealLp u) (fourthDerivRealLp u) (1 : ℝ) :=
  ⟨hasWeakLineDerivOn_derivRealLp 0 (by decide) u,
    hasWeakLineDerivOn_derivRealLp 1 (by decide) u,
    hasWeakLineDerivOn_derivRealLp 2 (by decide) u,
    hasWeakLineDerivOn_derivRealLp 3 (by decide) u⟩

/-- Almost-everywhere Fourier multiplier formula $(2\pi \xi)^4$ for the fourth weak derivative on
$H^4(\mathbb{R}; \mathbb{C})$. -/
theorem fourier_fourthDerivRealLp_ae (u : H^{4}(ℝ)) :
    ∀ᵐ ξ : ℝ, (𝓕 (fourthDerivRealLp u) : Lp ℂ 2 (volume : Measure ℝ)) ξ =
      (((2 * Real.pi * ξ) ^ 4 : ℝ) : ℂ) *
        (𝓕 (realH4ToL2 u) : Lp ℂ 2 (volume : Measure ℝ)) ξ := by
  filter_upwards [fourier_derivRealLp_ae 4 (by decide) u] with ξ hξ
  rw [fourthDerivRealLp, hξ]; congr 1; push_cast
  calc (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ^ 4
      = (2 * (Real.pi : ℂ) * (ξ : ℂ)) ^ 4 * (Complex.I ^ 2) ^ 2 := by ring
    _ = (2 * (Real.pi : ℂ) * (ξ : ℂ)) ^ 4 := by rw [Complex.I_sq]; ring

/-! ### Differential Operator $L_{a,b} : H^4(\mathbb{R}) \to_L[\mathbb{C}] L^2(\mathbb{R})$ -/

/-- The fourth-order drift-bi-Laplace operator
$L_{a,b} u = -u'' + u^{(4)} - b u' - a u : H^4(\mathbb{R}; \mathbb{C}) \to_L[\mathbb{C}]
L^2(\mathbb{R}; \mathbb{C})$. -/
noncomputable def realLineOp (a b : ℝ) : H^{4}(ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  -secondDerivRealLp + fourthDerivRealLp - (b : ℂ) • firstDerivRealLp - (a : ℂ) • realH4ToL2

theorem realLineOp_def (a b : ℝ) :
    realLineOp a b =
      -secondDerivRealLp + fourthDerivRealLp -
        (b : ℂ) • firstDerivRealLp - (a : ℂ) • realH4ToL2 := by
  unfold realLineOp; rfl

@[simp]
theorem realLineOp_apply (a b : ℝ) (u : H^{4}(ℝ)) :
    realLineOp a b u =
      -secondDerivRealLp u + fourthDerivRealLp u -
        (b : ℂ) • firstDerivRealLp u - (a : ℂ) • realH4ToL2 u := by
  unfold realLineOp; rfl

/-- Distributional identity showing that `realLineOp a b u` coincides in $\mathcal{S}'(\mathbb{R},
\mathbb{C})$ with $-\Delta u + \Delta(\Delta u) - b \partial_1 u - a u$. -/
theorem toTemperedDistribution_realLineOp (a b : ℝ) (u : H^{4}(ℝ)) :
    (realLineOp a b u : 𝓢'(ℝ, ℂ)) =
      -Δ (u : 𝓢'(ℝ, ℂ)) + Δ (Δ (u : 𝓢'(ℝ, ℂ))) -
        (b : ℂ) • (∂_{(1 : ℝ)} (u : 𝓢'(ℝ, ℂ))) - (a : ℂ) • (u : 𝓢'(ℝ, ℂ)) := by
  rw [realLineOp_apply, MeasureTheory.Lp.toTemperedDistribution_sub,
    MeasureTheory.Lp.toTemperedDistribution_sub, MeasureTheory.Lp.toTemperedDistribution_add,
    MeasureTheory.Lp.toTemperedDistribution_neg, MeasureTheory.Lp.toTemperedDistribution_smul,
    MeasureTheory.Lp.toTemperedDistribution_smul]; simp

/-- Pointwise a.e. Fourier multiplier formula for `realLineOp a b u` in terms of `realH4ToL2 u`. -/
theorem fourier_realLineOp_ae (a b : ℝ) (u : H^{4}(ℝ)) :
    ∀ᵐ ξ : ℝ, (𝓕 (realLineOp a b u) : Lp ℂ 2 (volume : Measure ℝ)) ξ =
      symbol a b (2 * Real.pi * ξ) *
        (𝓕 (realH4ToL2 u) : Lp ℂ 2 (volume : Measure ℝ)) ξ := by
  set F1 : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 (firstDerivRealLp u)
  set F2 : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 (secondDerivRealLp u)
  set F4 : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 (fourthDerivRealLp u)
  set F0 : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 (realH4ToL2 u)
  have hlin : (𝓕 (realLineOp a b u) : Lp ℂ 2 (volume : Measure ℝ)) =
      -F2 + F4 - (b : ℂ) • F1 - (a : ℂ) • F0 := by
    simp only [F0, F1, F2, F4, ← FourierTransform.fourierCLM_apply (R := ℂ),
      realLineOp_apply, map_sub, map_add, map_neg, map_smul]
  filter_upwards [hlin ▸ Lp.coeFn_sub (-F2 + F4 - (b : ℂ) • F1) ((a : ℂ) • F0),
    Lp.coeFn_sub (-F2 + F4) ((b : ℂ) • F1), Lp.coeFn_add (-F2) F4, Lp.coeFn_neg F2,
    Lp.coeFn_smul (b : ℂ) F1, Lp.coeFn_smul (a : ℂ) F0,
    fourier_derivRealLp_ae 1 (by decide) u, fourier_derivRealLp_ae 2 (by decide) u,
    fourier_fourthDerivRealLp_ae u] with ξ hs1 hs2 ha1 hn1 hsb hsa hf1 hf2 hf4
  rw [hs1, Pi.sub_apply, hs2, Pi.sub_apply, ha1, Pi.add_apply, hn1, Pi.neg_apply,
    hsb, Pi.smul_apply, smul_eq_mul, hsa, Pi.smul_apply, smul_eq_mul]
  change -(F2 ξ) + F4 ξ - (b : ℂ) * F1 ξ - (a : ℂ) * F0 ξ = _
  have hf1' : F1 ξ = (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ^ 1 * F0 ξ := hf1
  have hf2' : F2 ξ = (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ^ 2 * F0 ξ := hf2
  rw [hf1', hf2', hf4, symbol_def]; push_cast
  calc -((2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ^ 2 * F0 ξ) +
        (2 * (Real.pi : ℂ) * (ξ : ℂ)) ^ 4 * F0 ξ -
        (b : ℂ) * ((2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ^ 1 * F0 ξ) - (a : ℂ) * F0 ξ
      = (-(Complex.I ^ 2) * (2 * (Real.pi : ℂ) * (ξ : ℂ)) ^ 2 +
          (2 * (Real.pi : ℂ) * (ξ : ℂ)) ^ 4 - (a : ℂ) -
          (b : ℂ) * (2 * (Real.pi : ℂ) * (ξ : ℂ)) * Complex.I) * F0 ξ := by ring
    _ = _ := by rw [Complex.I_sq]; ring

/-- Pointwise a.e. Fourier multiplier formula for `realLineOp a b u` in terms of `u.toLp`. -/
theorem fourier_realLineOp_toLp_ae (a b : ℝ) (u : H^{4}(ℝ)) :
    ∀ᵐ ξ : ℝ, (𝓕 (realLineOp a b u) : Lp ℂ 2 (volume : Measure ℝ)) ξ =
      (symbol a b (2 * Real.pi * ξ) / (((1 + ξ ^ 2) ^ 2 : ℝ) : ℂ)) *
        (𝓕 u.toLp : Lp ℂ 2 (volume : Measure ℝ)) ξ := by
  filter_upwards [fourier_realLineOp_ae a b u, fourier_realH4ToL2_ae u] with ξ h1 h2
  rw [h1, h2, div_eq_mul_inv]; ring

/-! ### Norm Equivalence for $\sqrt{\|u\|_{L^2(\mathbb{R})}^2 + \|u^{(4)}\|_{L^2(\mathbb{R})}^2}$ -/

private theorem norm_lp_le_add_of_ae_le {f g₁ g₂ : Lp ℂ 2 (volume : Measure ℝ)} {c₁ c₂ : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (h : ∀ᵐ x : ℝ, ‖f x‖ ≤ c₁ * ‖g₁ x‖ + c₂ * ‖g₂ x‖) :
    ‖f‖ ≤ c₁ * ‖g₁‖ + c₂ * ‖g₂‖ := by
  let G₁ : Lp ℝ 2 (volume : Measure ℝ) := (Lp.memLp g₁).norm.toLp (fun x ↦ ‖g₁ x‖)
  let G₂ : Lp ℝ 2 (volume : Measure ℝ) := (Lp.memLp g₂).norm.toLp (fun x ↦ ‖g₂ x‖)
  have hG₁ : (G₁ : ℝ → ℝ) =ᵐ[volume] fun x ↦ ‖g₁ x‖ := MemLp.coeFn_toLp _
  have hG₂ : (G₂ : ℝ → ℝ) =ᵐ[volume] fun x ↦ ‖g₂ x‖ := MemLp.coeFn_toLp _
  have hle : eLpNorm f 2 volume ≤ eLpNorm (c₁ • G₁ + c₂ • G₂ : Lp ℝ 2 (volume : Measure ℝ))
      2 volume := by
    refine eLpNorm_mono_ae_real (Lp.aestronglyMeasurable f) ?_
    filter_upwards [h, Lp.coeFn_add (c₁ • G₁) (c₂ • G₂), Lp.coeFn_smul c₁ G₁,
      Lp.coeFn_smul c₂ G₂, hG₁, hG₂] with x hx hadd hs1 hs2 hg1 hg2
    rw [hadd, Pi.add_apply, hs1, Pi.smul_apply, smul_eq_mul, hs2, Pi.smul_apply, smul_eq_mul,
      hg1, hg2]; exact hx
  have hnorm₁ : ‖G₁‖ = ‖g₁‖ := by
    simp only [Lp.norm_def, eLpNorm_congr_ae hG₁, eLpNorm_norm _ (Lp.aestronglyMeasurable g₁)]
  have hnorm₂ : ‖G₂‖ = ‖g₂‖ := by
    simp only [Lp.norm_def, eLpNorm_congr_ae hG₂, eLpNorm_norm _ (Lp.aestronglyMeasurable g₂)]
  calc ‖f‖ ≤ ‖c₁ • G₁ + c₂ • G₂‖ := ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) hle
    _ ≤ ‖c₁ • G₁‖ + ‖c₂ • G₂‖ := norm_add_le _ _
    _ = c₁ * ‖g₁‖ + c₂ * ‖g₂‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg hc₁, abs_of_nonneg hc₂, hnorm₁, hnorm₂]

private theorem norm_lp_le_of_ae_le {f g : Lp ℂ 2 (volume : Measure ℝ)} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ᵐ x : ℝ, ‖f x‖ ≤ c * ‖g x‖) : ‖f‖ ≤ c * ‖g‖ := by
  have hadd := norm_lp_le_add_of_ae_le (f := f) (g₁ := g) (g₂ := 0) hc le_rfl (by
    filter_upwards [h, Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with x hx h0; simpa [h0] using hx)
  simpa using hadd

private theorem norm_derivRealLp_le (k : ℕ) (hk : k ≤ 4) (u : H^{4}(ℝ)) :
    ‖derivRealLp k hk u‖ ≤ (2 * Real.pi) ^ k * ‖u‖ := by
  rw [← MeasureTheory.Lp.norm_fourier_eq (derivRealLp k hk u),
    ← BesselPotentialSpace.norm_fourier_toLp_eq u, derivRealLp]
  refine norm_lp_le_of_ae_le (by positivity) ?_
  filter_upwards [fourier_h4MultiplierCLM_toLp_ae
    (fun ξ : ℝ ↦ (2 * Real.pi * Complex.I * (ξ : ℂ)) ^ k) (by fun_prop) ((2 * Real.pi) ^ k)
    (norm_derivMult_le_bessel k hk) u] with ξ hξ
  have hpos : 0 < (1 + ξ ^ 2) ^ 2 := by positivity
  rw [hξ, norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
  have hdiv : ‖(2 * Real.pi * Complex.I * (ξ : ℂ)) ^ k‖ * ((1 + ξ ^ 2) ^ 2)⁻¹ ≤
      (2 * Real.pi) ^ k := by
    calc ‖(2 * Real.pi * Complex.I * (ξ : ℂ)) ^ k‖ * ((1 + ξ ^ 2) ^ 2)⁻¹
        ≤ ((2 * Real.pi) ^ k * (1 + ξ ^ 2) ^ 2) * ((1 + ξ ^ 2) ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right (norm_derivMult_le_bessel k hk ξ) (inv_nonneg.mpr hpos.le)
      _ = (2 * Real.pi) ^ k := by field_simp [hpos.ne']
  exact mul_le_mul_of_nonneg_right hdiv (norm_nonneg _)

/-- Norm $\|u\|_{H^4(\mathbb{R})} = \sqrt{\|u\|_{L^2(\mathbb{R})}^2 +
\|u^{(4)}\|_{L^2(\mathbb{R})}^2}$ on $H^4(\mathbb{R}; \mathbb{C})$. -/
noncomputable def realH4PaperNorm (u : H^{4}(ℝ)) : ℝ :=
  Real.sqrt (‖realH4ToL2 u‖ ^ 2 + ‖fourthDerivRealLp u‖ ^ 2)

theorem realH4PaperNorm_def (u : H^{4}(ℝ)) :
    realH4PaperNorm u = Real.sqrt (‖realH4ToL2 u‖ ^ 2 + ‖fourthDerivRealLp u‖ ^ 2) := by
  unfold realH4PaperNorm; rfl

/-- Nonnegativity of `realH4PaperNorm u`. -/
theorem realH4PaperNorm_nonneg (u : H^{4}(ℝ)) : 0 ≤ realH4PaperNorm u := Real.sqrt_nonneg _

@[simp]
theorem realH4PaperNorm_zero : realH4PaperNorm 0 = 0 := by simp [realH4PaperNorm]

/-- Squared value of `realH4PaperNorm u` as $\|u\|_{L^2}^2 + \|u^{(4)}\|_{L^2}^2$. -/
theorem sq_realH4PaperNorm (u : H^{4}(ℝ)) :
    realH4PaperNorm u ^ 2 = ‖realH4ToL2 u‖ ^ 2 + ‖fourthDerivRealLp u‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Bound $\|u\|_{L^2(\mathbb{R})} \le \|u\|_{H^4(\mathbb{R})}$ for $u \in H^4(\mathbb{R})$. -/
theorem norm_realH4ToL2_le (u : H^{4}(ℝ)) : ‖realH4ToL2 u‖ ≤ ‖u‖ := by
  simpa [realH4ToL2] using norm_derivRealLp_le 0 (by decide) u

/-- Bound $\|u^{(4)}\|_{L^2(\mathbb{R})} \le (2\pi)^4 \|u\|_{H^4(\mathbb{R})}$ for
$u \in H^4(\mathbb{R})$. -/
theorem norm_fourthDerivRealLp_le (u : H^{4}(ℝ)) :
    ‖fourthDerivRealLp u‖ ≤ (2 * Real.pi) ^ 4 * ‖u‖ :=
  norm_derivRealLp_le 4 (by decide) u

/-- Equivalence of `realH4PaperNorm` with the canonical norm on `H^{4}(ℝ)`. -/
theorem realH4PaperNorm_equiv :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ u : H^{4}(ℝ),
      c₁ * ‖u‖ ≤ realH4PaperNorm u ∧ realH4PaperNorm u ≤ c₂ * ‖u‖ := by
  refine ⟨(2 * Real.sqrt 2)⁻¹, by positivity, Real.sqrt (1 + (2 * Real.pi) ^ 8),
    Real.sqrt_pos.mpr (by positivity), fun u ↦ ⟨?_, ?_⟩⟩
  · have hu_le : ‖u‖ ≤ 2 * ‖realH4ToL2 u‖ + 2 * ‖fourthDerivRealLp u‖ := by
      rw [← BesselPotentialSpace.norm_fourier_toLp_eq u,
        ← MeasureTheory.Lp.norm_fourier_eq (realH4ToL2 u),
        ← MeasureTheory.Lp.norm_fourier_eq (fourthDerivRealLp u)]
      refine norm_lp_le_add_of_ae_le (by norm_num) (by norm_num) ?_
      filter_upwards [fourier_toLp_eq_bessel_mul_fourier_realH4ToL2_ae u,
        fourier_fourthDerivRealLp_ae u] with ξ h0 h4
      have h2pi : 1 ≤ (2 * Real.pi) ^ 4 :=
        (by norm_num : (1 : ℝ) ≤ 4 ^ 4).trans
          (pow_le_pow_left₀ (by norm_num) (by linarith [Real.two_le_pi]) 4)
      have hx4 : ξ ^ 4 ≤ (2 * Real.pi * ξ) ^ 4 := by
        calc ξ ^ 4 = 1 * ξ ^ 4 := (one_mul _).symm
          _ ≤ (2 * Real.pi) ^ 4 * ξ ^ 4 := mul_le_mul_of_nonneg_right h2pi (by positivity)
          _ = (2 * Real.pi * ξ) ^ 4 := by ring
      rw [h0, h4, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        abs_of_nonneg (by positivity)]
      nlinarith [sq_nonneg (1 - ξ ^ 2), show (1 + ξ ^ 2) ^ 2 = 1 + 2 * ξ ^ 2 + ξ ^ 4 by ring,
        norm_nonneg ((𝓕 (realH4ToL2 u) : Lp ℂ 2 (volume : Measure ℝ)) ξ)]
    have hsq_u : ‖u‖ ^ 2 ≤ (2 * Real.sqrt 2 * realH4PaperNorm u) ^ 2 := by
      have hcs : (2 * ‖realH4ToL2 u‖ + 2 * ‖fourthDerivRealLp u‖) ^ 2 ≤
          8 * (‖realH4ToL2 u‖ ^ 2 + ‖fourthDerivRealLp u‖ ^ 2) := by
        nlinarith [sq_nonneg (‖realH4ToL2 u‖ - ‖fourthDerivRealLp u‖)]
      have h8 : (2 * Real.sqrt 2 * realH4PaperNorm u) ^ 2 = 8 * realH4PaperNorm u ^ 2 := by
        calc (2 * Real.sqrt 2 * realH4PaperNorm u) ^ 2
            = 4 * Real.sqrt 2 ^ 2 * realH4PaperNorm u ^ 2 := by ring
          _ = 8 * realH4PaperNorm u ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; ring
      rw [h8, sq_realH4PaperNorm]
      exact (pow_le_pow_left₀ (norm_nonneg u) hu_le 2).trans hcs
    exact (inv_mul_le_iff₀ (by positivity)).mpr
      (abs_le_of_sq_le_sq' hsq_u (mul_nonneg (by positivity) (realH4PaperNorm_nonneg u))).2
  · have h0_sq := pow_le_pow_left₀ (norm_nonneg _) (norm_realH4ToL2_le u) 2
    have h4_sq : ‖fourthDerivRealLp u‖ ^ 2 ≤ (2 * Real.pi) ^ 8 * ‖u‖ ^ 2 := by
      calc ‖fourthDerivRealLp u‖ ^ 2 ≤ ((2 * Real.pi) ^ 4 * ‖u‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_fourthDerivRealLp_le u) 2
        _ = (2 * Real.pi) ^ 8 * ‖u‖ ^ 2 := by ring
    calc realH4PaperNorm u
        ≤ Real.sqrt ((1 + (2 * Real.pi) ^ 8) * ‖u‖ ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = Real.sqrt (1 + (2 * Real.pi) ^ 8) * ‖u‖ := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg u)]

/-- Equivalence of convergence in `realH4PaperNorm` and convergence in the canonical `H^{4}(ℝ)`
topology. -/
theorem tendsto_realH4PaperNorm_sub_iff {u : H^{4}(ℝ)} {u_m : ℕ → H^{4}(ℝ)} :
    Tendsto (fun m ↦ realH4PaperNorm (u_m m - u)) atTop (𝓝 0) ↔
      Tendsto u_m atTop (𝓝 u) := by
  obtain ⟨c₁, hc₁, c₂, _, hequiv⟩ := realH4PaperNorm_equiv
  refine ⟨fun hp ↦ tendsto_iff_norm_sub_tendsto_zero.mpr ?_, fun hn ↦ ?_⟩
  · refine squeeze_zero (g := fun m ↦ c₁⁻¹ * realH4PaperNorm (u_m m - u))
      (fun _ ↦ norm_nonneg _) (fun m ↦ (le_inv_mul_iff₀ hc₁).mpr (hequiv (u_m m - u)).1) ?_
    simpa using hp.const_mul c₁⁻¹
  · refine squeeze_zero (g := fun m ↦ c₂ * ‖u_m m - u‖)
      (fun m ↦ realH4PaperNorm_nonneg (u_m m - u)) (fun m ↦ (hequiv (u_m m - u)).2) ?_
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hn).const_mul c₂

end Papers.arxiv_2606_31922
