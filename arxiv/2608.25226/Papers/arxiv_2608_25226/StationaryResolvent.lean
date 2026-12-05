module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto de A. Capistrano-Filho, William
   Artiles Roqueta, "Optimal Polynomial Stabilization of the Linearized Periodic
   Whitham--Boussinesq System", arXiv:2608.25226v1, https://arxiv.org/abs/2608.25226. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2608.25226/README.md.
-/

public import PaperLib.Analysis.Fourier.HalfWaveResolvent
public import Papers.arxiv_2608_25226.Defs

import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Stationary Resolvent and High-Frequency Estimates

This module formalizes the reduction of the damped Whitham--Boussinesq resolvent system to an
`L²(𝕋) × L²(𝕋)` system, the stationary scalar resolvent estimates for `L_β - τ² + i τ a²`, and
the high-frequency gain estimate for `P_β^{1/2} v`, under standard Lean axioms.

## Main definitions and results

* `Kβ`, `Lβ`, `Cb`: Fourier multipliers `K_β`, `L_β = K_β²` (with `Kβ_comp_Kβ`,
  `inner_Lβ_eq_norm_Kβ_sq`, `inner_Kβ_symm`), and damping operator `C_b = P_β^{1/2} b² P_β^{1/2}`.
* `transformed_resolvent_system`: reduction of `(i τ I - 𝒜_d) Z = F` to the `L² × L²` system for
  `(h, P_β^{1/2} u)`.
* `Rβ`, `isCompactOperator_Rβ`, `beta_Lβ_eq_absDeriv_add_Rβ`: compact smoothing remainder
  `R_β = β L_β - |D|`.
* `stationaryOp`, `exists_norm_le_stationaryOp`, `bijective_stationaryOp_of_injective`,
  `stationaryOpEquiv`, `exists_stationaryOpEquiv_and_Kβ_ext`: uniform high-frequency invertibility
  and `L² → L²` bounds for `(L_β - τ² + i τ a²)⁻¹` and `(L_β - τ² + i τ a²)⁻¹ K_β`.
* `norm_PβSqrt0_v_le`: high-frequency estimate `‖P_β^{1/2} v‖ ≤ (C / |τ|) (‖W‖ + ‖G‖)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_25226

open Complex Filter TauCeti
open scoped ContDiff InnerProductSpace Topology TauCeti.CircleSobolev

/-! ### Step 1: Transformed `L² × L²` operators and resolvent reduction -/

private theorem ellSymbol_eq_abs_tanh_div {β : ℝ} (k : ℤ) :
    ellSymbol β k = |(k : ℝ)| * Real.tanh (β * |(k : ℝ)|) / β := by
  rw [ellSymbol_def, mSymbol_def, mul_div_assoc']
  rcases le_or_gt (0 : ℤ) k with hk | hk
  · rw [abs_of_nonneg (show (0 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk)]
  · rw [abs_of_neg (show (k : ℝ) < 0 by exact_mod_cast hk), mul_neg, Real.tanh_neg]; ring

private theorem ellSymbol_le_div {β : ℝ} (hβ : 0 < β) (k : ℤ) :
    ellSymbol β k ≤ |(k : ℝ)| / β := by
  rw [ellSymbol_eq_abs_tanh_div]
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_right (abs_nonneg _) (Real.tanh_lt_one _).le) hβ.le

private theorem ellSymbol_le_weight_one {β : ℝ} (hβ : 0 < β) (k : ℤ) :
    ellSymbol β k ≤ (1 / β) * CircleSobolev.weight 1 k := by
  rw [CircleSobolev.weight_def, Real.rpow_one, one_div_mul_eq_div]
  exact (ellSymbol_le_div hβ k).trans
    (div_le_div_of_nonneg_right (by linarith : |(k : ℝ)| ≤ 1 + |(k : ℝ)|) hβ.le)

private theorem weight_mul_norm_kappa_le {β : ℝ} (hβ : 0 < β) {s t : ℝ} (hst : s + 1 / 2 ≤ t)
    (k : ℤ) :
    CircleSobolev.weight s k * ‖(kappa β k : ℂ)‖ ≤ (1 / √β) * CircleSobolev.weight t k := by
  have hkap : |kappa β k| ≤ (1 / √β) * CircleSobolev.weight (1 / 2) k := by
    have hsq : |kappa β k| ^ 2 ≤ ((1 / √β) * CircleSobolev.weight (1 / 2) k) ^ 2 := by
      rw [sq_abs, kappa_sq_eq hβ k, mul_pow, one_div, inv_pow, Real.sq_sqrt hβ.le, ← one_div,
        sq, ← CircleSobolev.weight_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num]
      exact ellSymbol_le_weight_one hβ k
    exact (pow_le_pow_iff_left₀ (abs_nonneg _)
      (mul_nonneg (by positivity) (CircleSobolev.weight_nonneg _ _)) two_ne_zero).1 hsq
  rw [Complex.norm_real, Real.norm_eq_abs]
  calc
    CircleSobolev.weight s k * |kappa β k|
      ≤ CircleSobolev.weight s k * ((1 / √β) * CircleSobolev.weight (1 / 2) k) :=
        mul_le_mul_of_nonneg_left hkap (CircleSobolev.weight_nonneg _ _)
    _ = (1 / √β) * CircleSobolev.weight (s + 1 / 2) k := by rw [CircleSobolev.weight_add]; ring
    _ ≤ (1 / √β) * CircleSobolev.weight t k :=
        mul_le_mul_of_nonneg_left (CircleSobolev.weight_le_weight hst k) (by positivity)

private theorem weight_mul_norm_ellSymbol_le {β : ℝ} (hβ : 0 < β) {s t : ℝ} (hst : s + 1 ≤ t)
    (k : ℤ) :
    CircleSobolev.weight s k * ‖(ellSymbol β k : ℂ)‖ ≤ (1 / β) * CircleSobolev.weight t k := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ellSymbol_nonneg hβ k)]
  calc
    CircleSobolev.weight s k * ellSymbol β k
      ≤ CircleSobolev.weight s k * ((1 / β) * CircleSobolev.weight 1 k) :=
        mul_le_mul_of_nonneg_left (ellSymbol_le_weight_one hβ k) (CircleSobolev.weight_nonneg _ _)
    _ = (1 / β) * CircleSobolev.weight (s + 1) k := by rw [CircleSobolev.weight_add]; ring
    _ ≤ (1 / β) * CircleSobolev.weight t k :=
        mul_le_mul_of_nonneg_left (CircleSobolev.weight_le_weight hst k) (by positivity)

/-- The order-`1/2` self-adjoint Fourier multiplier `K_β` with symbol `κ_β(k) = k √(p_β(k))`. -/
def Kβ {β : ℝ} (hβ : 0 < β) {s t : ℝ} (hst : s + 1 / 2 ≤ t) :
    CircleSobolev t ℂ →L[ℂ] CircleSobolev s ℂ :=
  CircleSobolev.fourierMultiplier (fun k ↦ (kappa β k : ℂ)) (weight_mul_norm_kappa_le hβ hst)

/-- Fourier coefficient evaluation for `Kβ`. -/
@[simp]
theorem coeff_Kβ {β : ℝ} (hβ : 0 < β) {s t : ℝ} (hst : s + 1 / 2 ≤ t) (u : CircleSobolev t ℂ)
    (k : ℤ) : (Kβ hβ hst u).coeff k = (kappa β k : ℂ) * u.coeff k := by
  simp [Kβ, smul_eq_mul]

/-- Compatibility of `Kβ` with Sobolev inclusions. -/
theorem Kβ_inclusion {β : ℝ} (hβ : 0 < β) {s t u : ℝ} (hst : s + 1 / 2 ≤ t) (htu : t ≤ u)
    (w : CircleSobolev u ℂ) :
    Kβ hβ hst (CircleSobolev.inclusion htu w) = Kβ hβ (hst.trans htu) w := by
  ext k; simp

/-- The order-`1` nonnegative self-adjoint Fourier multiplier `L_β = K_β²` with symbol
`ℓ_β(k) = k m_β(k)`. -/
def Lβ {β : ℝ} (hβ : 0 < β) {s t : ℝ} (hst : s + 1 ≤ t) :
    CircleSobolev t ℂ →L[ℂ] CircleSobolev s ℂ :=
  CircleSobolev.fourierMultiplier (fun k ↦ (ellSymbol β k : ℂ))
    (weight_mul_norm_ellSymbol_le hβ hst)

/-- Fourier coefficient evaluation for `Lβ`. -/
@[simp]
theorem coeff_Lβ {β : ℝ} (hβ : 0 < β) {s t : ℝ} (hst : s + 1 ≤ t) (u : CircleSobolev t ℂ)
    (k : ℤ) : (Lβ hβ hst u).coeff k = (ellSymbol β k : ℂ) * u.coeff k := by
  simp [Lβ, smul_eq_mul]

/-- Composition identity `K_β (K_β w) = L_β w`. -/
theorem Kβ_comp_Kβ {β : ℝ} (hβ : 0 < β) {s r t : ℝ}
    (hsr : s + 1 / 2 ≤ r) (hrt : r + 1 / 2 ≤ t) (w : CircleSobolev t ℂ) :
    Kβ hβ hsr (Kβ hβ hrt w) = Lβ hβ (show s + 1 ≤ t by linarith) w := by
  ext k
  simp only [coeff_Kβ, coeff_Lβ]
  rw [← mul_assoc, ← Complex.ofReal_mul, ← sq, kappa_sq_eq hβ k]

/-- Quadratic form identity `⟨w, L_β w⟩_{L²} = ‖K_β w‖_{L²}²`. -/
theorem inner_Lβ_eq_norm_Kβ_sq {β : ℝ} (hβ : 0 < β) (w : CircleSobolev 1 ℂ) :
    ⟪CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 by norm_num) w,
      Lβ hβ (show (0 : ℝ) + 1 ≤ 1 by norm_num) w⟫_ℂ =
      ((‖Kβ hβ (show (0 : ℝ) + 1 / 2 ≤ 1 / 2 by norm_num)
        (CircleSobolev.inclusion (show (1 / 2 : ℝ) ≤ 1 by norm_num) w)‖ ^ 2 : ℝ) : ℂ) := by
  have hnorm : ((‖Kβ hβ (show (0 : ℝ) + 1 / 2 ≤ 1 / 2 by norm_num)
      (CircleSobolev.inclusion (show (1 / 2 : ℝ) ≤ 1 by norm_num) w)‖ ^ 2 : ℝ) : ℂ) =
      ⟪Kβ hβ (show (0 : ℝ) + 1 / 2 ≤ 1 / 2 by norm_num)
          (CircleSobolev.inclusion (show (1 / 2 : ℝ) ≤ 1 by norm_num) w),
        Kβ hβ (show (0 : ℝ) + 1 / 2 ≤ 1 / 2 by norm_num)
          (CircleSobolev.inclusion (show (1 / 2 : ℝ) ≤ 1 by norm_num) w)⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K]; simp [← Complex.ofReal_pow]
  rw [hnorm, CircleSobolev.inner_eq_tsum, CircleSobolev.inner_eq_tsum]
  refine tsum_congr fun k ↦ ?_
  simp only [mul_zero, CircleSobolev.weight_zero_left, Complex.ofReal_one, one_mul,
    CircleSobolev.coeff_inclusion, coeff_Lβ, coeff_Kβ, RCLike.inner_apply, map_mul,
    Complex.conj_ofReal]
  have hsq : (kappa β k : ℂ) * (kappa β k : ℂ) = (ellSymbol β k : ℂ) := by
    rw [← Complex.ofReal_mul, ← sq, kappa_sq_eq hβ k]
  calc
    (ellSymbol β k : ℂ) * w.coeff k * starRingEnd ℂ (w.coeff k)
      = ((kappa β k : ℂ) * (kappa β k : ℂ)) * w.coeff k * starRingEnd ℂ (w.coeff k) := by
          rw [hsq]
    _ = (kappa β k : ℂ) * w.coeff k * ((kappa β k : ℂ) * starRingEnd ℂ (w.coeff k)) := by ring

/-- Symmetry of `K_β` on `H^{1/2}(𝕋)` with respect to the `L²(𝕋)` inner product. -/
theorem inner_Kβ_symm {β : ℝ} (hβ : 0 < β) (u v : CircleSobolev (1 / 2) ℂ) :
    ⟪Kβ hβ (show (0 : ℝ) + 1 / 2 ≤ 1 / 2 by norm_num) u,
      CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 / 2 by norm_num) v⟫_ℂ =
      ⟪CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 / 2 by norm_num) u,
        Kβ hβ (show (0 : ℝ) + 1 / 2 ≤ 1 / 2 by norm_num) v⟫_ℂ :=
  CircleSobolev.inner_inclusion_fourierMultiplier_of_real (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (weight_mul_norm_kappa_le hβ (show (0 : ℝ) + 1 / 2 ≤ 1 / 2 by norm_num)) u v

/-- The bounded nonnegative self-adjoint damping operator `C_b = P_β^{1/2} b² P_β^{1/2}` on
`L²(𝕋)`. -/
def Cb {β : ℝ} (hβ : 0 < β) (b : AddCircle (2 * Real.pi) → ℝ) :
    CircleSobolev 0 ℂ →L[ℂ] CircleSobolev 0 ℂ :=
  (PβSqrt0 hβ).comp ((mulOp (fun x ↦ b x ^ 2) 0).comp (PβSqrt0 hβ))

/-- Definitional expansion of `Cb`. -/
theorem Cb_def {β : ℝ} (hβ : 0 < β) (b : AddCircle (2 * Real.pi) → ℝ) :
    Cb hβ b = (PβSqrt0 hβ).comp ((mulOp (fun x ↦ b x ^ 2) 0).comp (PβSqrt0 hβ)) := by rfl

/-- Evaluation of `Cb`. -/
@[simp]
theorem Cb_apply {β : ℝ} (hβ : 0 < β) (b : AddCircle (2 * Real.pi) → ℝ) (v : CircleSobolev 0 ℂ) :
    Cb hβ b v = PβSqrt0 hβ (mulOp (fun x ↦ b x ^ 2) 0 (PβSqrt0 hβ v)) := by rfl

/-- Symmetry of `C_b` on `L²(𝕋)` for smooth real `b`. -/
theorem inner_Cb_symm {β : ℝ} (hβ : 0 < β) {b : AddCircle (2 * Real.pi) → ℝ}
    (hb : ContDiff ℝ ∞ fun x : ℝ ↦ b x) (u v : CircleSobolev 0 ℂ) :
    ⟪Cb hβ b u, v⟫_ℂ = ⟪u, Cb hβ b v⟫_ℂ := by
  rw [Cb_apply, Cb_apply, inner_PβSqrt0, inner_mulOp (hb.pow 2), inner_PβSqrt0]

/-- Quadratic form identity `⟨v, C_b v⟩_{L²} = ‖b P_β^{1/2} v‖_{L²}²`. -/
theorem inner_Cb_self_eq_norm_sq {β : ℝ} (hβ : 0 < β) {b : AddCircle (2 * Real.pi) → ℝ}
    (hb : ContDiff ℝ ∞ fun x : ℝ ↦ b x) (v : CircleSobolev 0 ℂ) :
    ⟪v, Cb hβ b v⟫_ℂ = ((‖mulOp b 0 (PβSqrt0 hβ v)‖ ^ 2 : ℝ) : ℂ) := by
  have hsq : mulOp (fun x ↦ b x ^ 2) 0 = (mulOp b 0).comp (mulOp b 0) := by
    rw [mulOp_comp hb hb]; simp_rw [sq]
  rw [Cb_apply, ← inner_PβSqrt0, hsq, ContinuousLinearMap.comp_apply, ← inner_mulOp hb,
    inner_self_eq_norm_sq_to_K]
  simp [← Complex.ofReal_pow]

/-- Nonnegativity of `Re ⟨v, C_b v⟩_{L²}` for smooth real `b`. -/
theorem re_inner_Cb_nonneg {β : ℝ} (hβ : 0 < β) {b : AddCircle (2 * Real.pi) → ℝ}
    (hb : ContDiff ℝ ∞ fun x : ℝ ↦ b x) (v : CircleSobolev 0 ℂ) :
    0 ≤ (⟪v, Cb hβ b v⟫_ℂ).re := by
  rw [inner_Cb_self_eq_norm_sq hβ hb v, Complex.ofReal_re]
  positivity

/-- Vanishing of `Im ⟨v, C_b v⟩_{L²}` for smooth real `b`. -/
theorem im_inner_Cb_eq_zero {β : ℝ} (hβ : 0 < β) {b : AddCircle (2 * Real.pi) → ℝ}
    (hb : ContDiff ℝ ∞ fun x : ℝ ↦ b x) (v : CircleSobolev 0 ℂ) :
    (⟪v, Cb hβ b v⟫_ℂ).im = 0 := by
  rw [inner_Cb_self_eq_norm_sq hβ hb v, Complex.ofReal_im]

/-- Reduction of the damped resolvent system `(i τ I - 𝒜_d) Z = F` to the transformed `L² × L²`
system for `(h, v) = (Z.h, P_β^{1/2} Z.u)` with lifts `h_half, v_half ∈ H^{1/2}(𝕋)`. -/
theorem transformed_resolvent_system {β : ℝ} (hβ : 0 < β)
    {a b : AddCircle (2 * Real.pi) → ℝ}
    (ha : ContDiff ℝ ∞ fun x : ℝ ↦ a x) (hb : ContDiff ℝ ∞ fun x : ℝ ↦ b x)
    (τ : ℝ) (Z : (dampedOp hβ a b).domain) (F : EnergySpace β hβ)
    (hEq : ((τ : ℂ) * Complex.I) • (Z : EnergySpace β hβ) - dampedOp hβ a b Z = F) :
    let h := (Z : EnergySpace β hβ).h
    let v := CircleSobolev.inclusion (show (0 : ℝ) ≤ -1 / 2 + 1 / 2 by norm_num)
      (PβSqrt hβ (-1 / 2) (Z : EnergySpace β hβ).u)
    let f := F.h
    let q := CircleSobolev.inclusion (show (0 : ℝ) ≤ -1 / 2 + 1 / 2 by norm_num)
      (PβSqrt hβ (-1 / 2) F.u)
    ∃ h_half v_half : CircleSobolev (1 / 2) ℂ,
      CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 / 2 by norm_num) h_half = h ∧
      CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 / 2 by norm_num) v_half = v ∧
      ((τ : ℂ) * Complex.I) • h +
        Complex.I • Kβ hβ (show (0 : ℝ) + 1 / 2 ≤ 1 / 2 by norm_num) v_half +
        mulOp (fun x ↦ a x ^ 2) 0 h = f ∧
      ((τ : ℂ) * Complex.I) • v +
        Complex.I • Kβ hβ (show (0 : ℝ) + 1 / 2 ≤ 1 / 2 by norm_num) h_half +
        Cb hβ b v = q := by
  intro h v f q
  obtain ⟨d, hd⟩ := (mem_conservativeOp_domain_iff hβ (Z : EnergySpace β hβ)).1
    ((dampedOp_domain hβ a b) ▸ Z.2)
  have hZ : Z = ⟨domainEmb hβ d,
      (dampedOp_domain hβ a b).symm ▸ (mem_conservativeOp_domain_iff hβ _).mpr ⟨d, rfl⟩⟩ :=
    Subtype.ext hd.symm
  have hZh : (Z : EnergySpace β hβ).h =
      CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 / 2 by norm_num) (WithLp.ofLp d).1 := by
    rw [← hd, domainEmb_apply_h]
  have hZu : (Z : EnergySpace β hβ).u =
      CircleSobolev.inclusion (show (-1 / 2 : ℝ) ≤ 0 by norm_num) (WithLp.ofLp d).2 := by
    rw [← hd, domainEmb_apply_u]
  set h_half : CircleSobolev (1 / 2) ℂ := (WithLp.ofLp d).1
  set u0 : CircleSobolev 0 ℂ := (WithLp.ofLp d).2
  set v_half : CircleSobolev (1 / 2) ℂ :=
    CircleSobolev.inclusion (show (1 / 2 : ℝ) ≤ 0 + 1 / 2 by norm_num) (PβSqrt hβ 0 u0)
  have hv_eq : CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 / 2 by norm_num) v_half = v := by
    ext k
    simp [v_half, v, hZu, u0]
  have hT_eq : -Tβ hβ 0 u0 =
      Complex.I • Kβ hβ (show (0 : ℝ) + 1 / 2 ≤ 1 / 2 by norm_num) v_half := by
    ext k
    simp only [CircleSobolev.coeff_neg, Pi.neg_apply, coeff_Tβ, CircleSobolev.coeff_smul,
      Pi.smul_apply, coeff_Kβ, v_half, CircleSobolev.coeff_inclusion, coeff_PβSqrt, smul_eq_mul]
    have hprod : (kappa β k : ℂ) * (√(pSymbol β k) : ℂ) = (mSymbol β k : ℂ) := by
      rw [← Complex.ofReal_mul, kappa_def, mul_assoc,
        Real.mul_self_sqrt (pSymbol_pos hβ k).le, mul_pSymbol_eq_mSymbol hβ k]
    calc
      -(-Complex.I * (mSymbol β k : ℂ) * u0.coeff k)
        = Complex.I * (mSymbol β k : ℂ) * u0.coeff k := by ring
      _ = Complex.I * ((kappa β k : ℂ) * (√(pSymbol β k) : ℂ)) * u0.coeff k := by rw [hprod]
      _ = Complex.I * ((kappa β k : ℂ) * ((√(pSymbol β k) : ℂ) * u0.coeff k)) := by ring
  have hD_eq :
      CircleSobolev.inclusion (show (0 : ℝ) ≤ -1 / 2 + 1 / 2 by norm_num)
        (PβSqrt hβ (-1 / 2)
          (CircleSobolev.derivative (2 * Real.pi) (show (-1 / 2 : ℝ) + 1 ≤ 1 / 2 by norm_num)
            h_half)) =
      Complex.I • Kβ hβ (show (0 : ℝ) + 1 / 2 ≤ 1 / 2 by norm_num) h_half := by
    ext k
    have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
    simp only [CircleSobolev.coeff_inclusion, coeff_PβSqrt, CircleSobolev.coeff_derivative,
      CircleSobolev.coeff_smul, Pi.smul_apply, coeff_Kβ, smul_eq_mul, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
    have hcancel : (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (2 * (Real.pi : ℂ))) =
        Complex.I * (k : ℂ) := by field_simp
    rw [hcancel, kappa_def, Complex.ofReal_mul, Complex.ofReal_intCast]
    ring
  have hC_eq :
      CircleSobolev.inclusion (show (0 : ℝ) ≤ -1 / 2 + 1 / 2 by norm_num)
        (PβSqrt hβ (-1 / 2) (dampingOp hβ a b (Z : EnergySpace β hβ)).u) =
      Cb hβ b v := by
    rw [dampingOp_apply_u hβ hb]
    have hinner :
        CircleSobolev.inclusion (show (0 : ℝ) ≤ -1 / 2 + 1 by norm_num)
          (Pβ hβ (-1 / 2) (Z : EnergySpace β hβ).u) =
        PβSqrt0 hβ v := by
      ext k
      simp only [CircleSobolev.coeff_inclusion, coeff_Pβ, coeff_PβSqrt0, v, coeff_PβSqrt]
      rw [← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (pSymbol_pos hβ k).le]
    rw [hinner, Cb_apply]
    ext k
    simp
  have hEq_h : ((τ : ℂ) * Complex.I) • h -
      (Tβ hβ 0 u0 - mulOp (fun x ↦ a x ^ 2) 0 h) = f := by
    have h1 := congrArg EnergySpace.h hEq
    rw [hZ, dampedOp_domainEmb] at h1
    simpa only [EnergySpace.sub_h, EnergySpace.smul_h, conservativeOpDom_apply_h,
      dampingOp_apply_h hβ ha, hd] using h1
  have hEq_u : ((τ : ℂ) * Complex.I) • (Z : EnergySpace β hβ).u -
      (-CircleSobolev.derivative (2 * Real.pi) (show (-1 / 2 : ℝ) + 1 ≤ 1 / 2 by norm_num)
          h_half -
        (dampingOp hβ a b (Z : EnergySpace β hβ)).u) = F.u := by
    have h2 := congrArg EnergySpace.u hEq
    rw [hZ, dampedOp_domainEmb] at h2
    simpa only [EnergySpace.sub_u, EnergySpace.smul_u, conservativeOpDom_apply_u, hd] using h2
  refine ⟨h_half, v_half, hZh.symm, hv_eq, ?_, ?_⟩
  · calc
      ((τ : ℂ) * Complex.I) • h +
          Complex.I • Kβ hβ (show (0 : ℝ) + 1 / 2 ≤ 1 / 2 by norm_num) v_half +
          mulOp (fun x ↦ a x ^ 2) 0 h
        = ((τ : ℂ) * Complex.I) • h - (Tβ hβ 0 u0 - mulOp (fun x ↦ a x ^ 2) 0 h) := by
            rw [← hT_eq]; abel
      _ = f := hEq_h
  · have happ := congrArg
      (fun x ↦ CircleSobolev.inclusion (show (0 : ℝ) ≤ -1 / 2 + 1 / 2 by norm_num)
        (PβSqrt hβ (-1 / 2) x)) hEq_u
    simp only [map_sub, map_smul, map_neg] at happ
    calc
      ((τ : ℂ) * Complex.I) • v +
          Complex.I • Kβ hβ (show (0 : ℝ) + 1 / 2 ≤ 1 / 2 by norm_num) h_half +
          Cb hβ b v
        = ((τ : ℂ) * Complex.I) • v -
            (-CircleSobolev.inclusion (show (0 : ℝ) ≤ -1 / 2 + 1 / 2 by norm_num)
                (PβSqrt hβ (-1 / 2)
                  (CircleSobolev.derivative (2 * Real.pi)
                    (show (-1 / 2 : ℝ) + 1 ≤ 1 / 2 by norm_num) h_half)) -
              CircleSobolev.inclusion (show (0 : ℝ) ≤ -1 / 2 + 1 / 2 by norm_num)
                (PβSqrt hβ (-1 / 2) (dampingOp hβ a b (Z : EnergySpace β hβ)).u)) := by
            rw [hD_eq, hC_eq]; abel
      _ = q := happ

/-! ### Step 2: Stationary scalar resolvent estimate -/

private def rSymbol (β : ℝ) (k : ℤ) : ℝ :=
  |(k : ℝ)| * (Real.tanh (β * |(k : ℝ)|) - 1)

private theorem one_sub_tanh_le_two_exp {y : ℝ} :
    1 - Real.tanh y ≤ 2 * Real.exp (-2 * y) := by
  rw [Real.tanh_eq_sinh_div_cosh]
  have hch_pos : 0 < Real.cosh y := Real.cosh_pos y
  have hsub : 1 - Real.sinh y / Real.cosh y = Real.exp (-y) / Real.cosh y := by
    rw [one_sub_div hch_pos.ne', Real.cosh_eq, Real.sinh_eq]
    ring
  rw [hsub]
  have hch_ge : Real.exp y / 2 ≤ Real.cosh y := by
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-y)]
  calc
    Real.exp (-y) / Real.cosh y ≤ Real.exp (-y) / (Real.exp y / 2) :=
      div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hch_ge
    _ = 2 * Real.exp (-2 * y) := by
      rw [div_div_eq_mul_div, mul_comm (Real.exp (-y)) 2,
        show (-2 : ℝ) * y = -(2 * y) by ring, Real.exp_neg, Real.exp_neg]
      have h2 : Real.exp (2 * y) = Real.exp y * Real.exp y := by
        rw [two_mul, Real.exp_add]
      rw [h2]; field_simp

private theorem abs_rSymbol_le_two_exp {β : ℝ} (k : ℤ) :
    |rSymbol β k| ≤ 2 * |(k : ℝ)| * Real.exp (-2 * β * |(k : ℝ)|) := by
  dsimp only [rSymbol]
  rw [abs_mul, abs_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.tanh_lt_one _).le)]
  calc
    |(k : ℝ)| * (1 - Real.tanh (β * |(k : ℝ)|))
      ≤ |(k : ℝ)| * (2 * Real.exp (-2 * (β * |(k : ℝ)|))) :=
        mul_le_mul_of_nonneg_left one_sub_tanh_le_two_exp (abs_nonneg _)
    _ = 2 * |(k : ℝ)| * Real.exp (-2 * β * |(k : ℝ)|) := by ring

private theorem abs_rSymbol_le_inv {β : ℝ} (hβ : 0 < β) (k : ℤ) :
    |rSymbol β k| ≤ 1 / β := by
  have h1 : 2 * β * |(k : ℝ)| ≤ Real.exp (2 * β * |(k : ℝ)|) := by
    linarith [Real.add_one_le_exp (2 * β * |(k : ℝ)|)]
  have h2 : 2 * β * |(k : ℝ)| * Real.exp (-2 * β * |(k : ℝ)|) ≤ 1 := by
    rw [show -2 * β * |(k : ℝ)| = -(2 * β * |(k : ℝ)|) by ring, Real.exp_neg,
      ← div_eq_mul_inv]
    exact (div_le_one (Real.exp_pos _)).2 h1
  calc
    |rSymbol β k| ≤ 2 * |(k : ℝ)| * Real.exp (-2 * β * |(k : ℝ)|) := abs_rSymbol_le_two_exp k
    _ = (2 * β * |(k : ℝ)| * Real.exp (-2 * β * |(k : ℝ)|)) / β := by field_simp [hβ.ne']
    _ ≤ 1 / β := div_le_div_of_nonneg_right h2 hβ.le

private theorem abs_rSymbol_le_inv_sq_mul_abs {β : ℝ} (hβ : 0 < β) {k : ℤ} (hk : k ≠ 0) :
    |rSymbol β k| ≤ 1 / (β ^ 2 * |(k : ℝ)|) := by
  have hk0 : (0 : ℝ) < |(k : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk)
  set x : ℝ := 2 * β * |(k : ℝ)|
  have hx0 : 0 ≤ x := by positivity
  have hexp : x ^ 2 / 2 ≤ Real.exp x := by
    have hsum := Real.sum_le_exp_of_nonneg hx0 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial, pow_zero, div_one, pow_one, Nat.cast_one, Nat.cast_mul] at hsum
    linarith
  have h1 : 2 * |(k : ℝ)| * Real.exp (-x) ≤ 1 / (β ^ 2 * |(k : ℝ)|) := by
    rw [Real.exp_neg, ← div_eq_mul_inv]
    have hden : 0 < x ^ 2 / 2 := by dsimp only [x]; positivity
    calc
      2 * |(k : ℝ)| / Real.exp x ≤ 2 * |(k : ℝ)| / (x ^ 2 / 2) :=
        div_le_div_of_nonneg_left (by positivity) hden hexp
      _ = 1 / (β ^ 2 * |(k : ℝ)|) := by
        dsimp only [x]; field_simp [hβ.ne', hk0.ne']
  exact (abs_rSymbol_le_two_exp k).trans (by simpa only [x, neg_mul] using h1)

private theorem weight_mul_norm_rSymbol_le {β : ℝ} (hβ : 0 < β) (k : ℤ) :
    CircleSobolev.weight 0 k * ‖(rSymbol β k : ℂ)‖ ≤ (1 / β) * CircleSobolev.weight 0 k := by
  rw [CircleSobolev.weight_zero_left, one_mul, mul_one, Complex.norm_real, Real.norm_eq_abs]
  exact abs_rSymbol_le_inv hβ k

/-- The compact smoothing remainder `R_β = β L_β - |D|` on `L²(𝕋)`, with Fourier symbol
`r_β(k) = |k| (tanh(β |k|) - 1)`. -/
def Rβ {β : ℝ} (hβ : 0 < β) : CircleSobolev 0 ℂ →L[ℂ] CircleSobolev 0 ℂ :=
  CircleSobolev.fourierMultiplier (fun k ↦ (rSymbol β k : ℂ)) (weight_mul_norm_rSymbol_le hβ)

/-- Fourier coefficient evaluation for `Rβ`. -/
@[simp]
theorem coeff_Rβ {β : ℝ} (hβ : 0 < β) (u : CircleSobolev 0 ℂ) (k : ℤ) :
    (Rβ hβ u).coeff k = ((|(k : ℝ)| * (Real.tanh (β * |(k : ℝ)|) - 1) : ℝ) : ℂ) * u.coeff k := by
  simp [Rβ, rSymbol, smul_eq_mul]

/-- Compactness of the smoothing remainder `R_β` on `L²(𝕋)`. -/
theorem isCompactOperator_Rβ {β : ℝ} (hβ : 0 < β) : IsCompactOperator (Rβ hβ) := by
  refine CircleSobolev.isCompactOperator_fourierMultiplier (E := ℂ) (s := 0) (t := 0)
    (fun k ↦ (rSymbol β k : ℂ)) (weight_mul_norm_rSymbol_le hβ) ?_
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [Filter.eventually_cofinite]
  set N : ℕ := ⌈1 / (β ^ 2 * ε)⌉₊ + 1
  refine ((Finset.Icc (-(N : ℤ)) (N : ℤ)).finite_toSet).subset fun k hk ↦ ?_
  simp only [Set.mem_ofPred_eq, not_lt, sub_zero, CircleSobolev.weight_zero_left, one_mul,
    Complex.norm_real, Real.norm_eq_abs, Real.dist_eq, abs_abs] at hk
  by_contra hnot
  simp only [Finset.coe_Icc, Set.mem_Icc, not_and_or, not_le] at hnot
  have hgt : (N : ℝ) < |(k : ℝ)| := by
    rcases hnot with hlt | hgt
    · have h1 : (k : ℝ) < -(N : ℝ) := by exact_mod_cast hlt
      rw [abs_of_neg (by linarith : (k : ℝ) < 0)]; linarith
    · have h1 : (N : ℝ) < (k : ℝ) := by exact_mod_cast hgt
      rw [abs_of_pos (lt_of_le_of_lt (Nat.cast_nonneg N) h1)]; exact h1
  have hk0 : k ≠ 0 := by
    intro h0; subst h0; simp only [Int.cast_zero, abs_zero] at hgt
    linarith [Nat.cast_nonneg (α := ℝ) N]
  have hN_gt : 1 / (β ^ 2 * ε) < (N : ℝ) := by
    dsimp only [N]; push_cast; linarith [Nat.le_ceil (1 / (β ^ 2 * ε))]
  have hbound : |rSymbol β k| < ε := by
    calc
      |rSymbol β k| ≤ 1 / (β ^ 2 * |(k : ℝ)|) := abs_rSymbol_le_inv_sq_mul_abs hβ hk0
      _ < ε := by
        rw [div_lt_iff₀ (by positivity)]
        have h1 : 1 / (β ^ 2 * ε) < |(k : ℝ)| := hN_gt.trans hgt
        have h2 := (div_lt_iff₀ (by positivity : 0 < β ^ 2 * ε)).1 h1
        nlinarith
  linarith

/-- Decomposition `β L_β w = |D| w + R_β w` for `w ∈ H¹(𝕋)`. -/
theorem beta_Lβ_eq_absDeriv_add_Rβ {β : ℝ} (hβ : 0 < β) (w : CircleSobolev 1 ℂ) :
    (β : ℂ) • Lβ hβ (show (0 : ℝ) + 1 ≤ 1 by norm_num) w =
      CircleSobolev.absDeriv (2 * Real.pi) (show (0 : ℝ) + 1 ≤ 1 by norm_num) w +
        Rβ hβ (CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 by norm_num) w) := by
  ext k
  simp only [CircleSobolev.coeff_smul, Pi.smul_apply, coeff_Lβ, CircleSobolev.coeff_add,
    Pi.add_apply, CircleSobolev.coeff_absDeriv_two_pi, coeff_Rβ, CircleSobolev.coeff_inclusion,
    smul_eq_mul]
  have hsym : β * ellSymbol β k =
      |(k : ℝ)| + |(k : ℝ)| * (Real.tanh (β * |(k : ℝ)|) - 1) := by
    rw [ellSymbol_eq_abs_tanh_div, mul_div_cancel₀ _ hβ.ne']
    ring
  calc
    (β : ℂ) * ((ellSymbol β k : ℂ) * w.coeff k)
      = ((β * ellSymbol β k : ℝ) : ℂ) * w.coeff k := by push_cast; ring
    _ = (((|(k : ℝ)| + |(k : ℝ)| * (Real.tanh (β * |(k : ℝ)|) - 1) : ℝ) : ℂ)) * w.coeff k := by
        rw [hsym]
    _ = ((|(k : ℝ)| : ℝ) : ℂ) * w.coeff k +
          ((|(k : ℝ)| * (Real.tanh (β * |(k : ℝ)|) - 1) : ℝ) : ℂ) * w.coeff k := by
        push_cast; ring

/-- The stationary scalar operator `𝒫_τ = L_β - τ² + i τ a² : H¹(𝕋) → L²(𝕋)`. -/
def stationaryOp {β : ℝ} (hβ : 0 < β) (a : AddCircle (2 * Real.pi) → ℝ) (τ : ℝ) :
    CircleSobolev 1 ℂ →L[ℂ] CircleSobolev 0 ℂ :=
  Lβ hβ (show (0 : ℝ) + 1 ≤ 1 by norm_num) -
    ((τ ^ 2 : ℝ) : ℂ) • CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 by norm_num) +
    ((τ : ℂ) * Complex.I) •
      (mulOp (fun x ↦ a x ^ 2) 0).comp (CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 by norm_num))

/-- Definitional expansion of `stationaryOp`. -/
theorem stationaryOp_def {β : ℝ} (hβ : 0 < β) (a : AddCircle (2 * Real.pi) → ℝ) (τ : ℝ) :
    stationaryOp hβ a τ =
      Lβ hβ (show (0 : ℝ) + 1 ≤ 1 by norm_num) -
        ((τ ^ 2 : ℝ) : ℂ) • CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 by norm_num) +
        ((τ : ℂ) * Complex.I) •
          (mulOp (fun x ↦ a x ^ 2) 0).comp
            (CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 by norm_num)) := by rfl

/-- Evaluation of `stationaryOp`. -/
@[simp]
theorem stationaryOp_apply {β : ℝ} (hβ : 0 < β) (a : AddCircle (2 * Real.pi) → ℝ) (τ : ℝ)
    (w : CircleSobolev 1 ℂ) :
    stationaryOp hβ a τ w =
      Lβ hβ (show (0 : ℝ) + 1 ≤ 1 by norm_num) w -
        ((τ ^ 2 : ℝ) : ℂ) • CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 by norm_num) w +
        ((τ : ℂ) * Complex.I) •
          mulOp (fun x ↦ a x ^ 2) 0 (CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 by norm_num) w) := by
  rfl

private theorem mulOp_const_mul (c : ℝ) (f : AddCircle (2 * Real.pi) → ℝ) (s : ℝ) :
    mulOp (fun x ↦ c * f x) s = (c : ℂ) • mulOp f s := by
  rw [mulOp_def, mulOp_def]
  have hfc : fourierCoeff (fun x : AddCircle (2 * Real.pi) ↦ ((c * f x : ℝ) : ℂ)) =
      (c : ℂ) • fourierCoeff (fun x : AddCircle (2 * Real.pi) ↦ (f x : ℂ)) := by
    ext k
    rw [show (fun x : AddCircle (2 * Real.pi) ↦ ((c * f x : ℝ) : ℂ)) =
          (c : ℂ) • (fun x : AddCircle (2 * Real.pi) ↦ (f x : ℂ)) from
        funext fun x ↦ by simp [Complex.ofReal_mul],
      fourierCoeff.const_smul]
    rfl
  rw [hfc, CircleSobolev.mulFourierSeries_smul]

/-- Rescaling identity `β 𝒫_τ w = Q_{√β τ} w + R_β w` linking `stationaryOp` to the damped
half-wave operator `halfWaveDampedOp`. -/
theorem beta_smul_stationaryOp {β : ℝ} (hβ : 0 < β) (a : AddCircle (2 * Real.pi) → ℝ) (τ : ℝ)
    (w : CircleSobolev 1 ℂ) :
    (β : ℂ) • stationaryOp hβ a τ w =
      CircleSobolev.halfWaveDampedOp (fun x ↦ √β * a x ^ 2) (√β * τ) w +
        Rβ hβ (CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 by norm_num) w) := by
  rw [stationaryOp_apply, smul_add, smul_sub, beta_Lβ_eq_absDeriv_add_Rβ hβ w,
    CircleSobolev.halfWaveDampedOp_apply]
  have hmul : CircleSobolev.mulFourierSeries
      (fourierCoeff fun x : AddCircle (2 * Real.pi) ↦ ((√β * a x ^ 2 : ℝ) : ℂ))
      (CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 by norm_num) w) =
      (√β : ℂ) • mulOp (fun x ↦ a x ^ 2) 0
        (CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 by norm_num) w) := by
    rw [← mulOp_def (fun x ↦ √β * a x ^ 2) 0, mulOp_const_mul]; rfl
  rw [hmul, smul_smul, smul_smul, smul_smul]
  have hsq : ((β : ℂ) * ((τ ^ 2 : ℝ) : ℂ)) = (((√β * τ) ^ 2 : ℝ) : ℂ) := by
    rw [mul_pow, Real.sq_sqrt hβ.le]; push_cast; rfl
  have hlin : ((β : ℂ) * ((τ : ℂ) * Complex.I)) =
      (((√β * τ : ℝ) : ℂ) * Complex.I) * (√β : ℂ) := by
    have hsq' : (√β : ℂ) * (√β : ℂ) = (β : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
    push_cast; rw [← hsq']; ring
  rw [hsq, hlin]
  abel

private theorem norm_coeff_le_norm_zero (u : CircleSobolev 0 ℂ) (k : ℤ) :
    ‖u.coeff k‖ ≤ ‖u‖ := by
  simpa only [neg_zero, CircleSobolev.weight_zero_left, one_mul] using
    CircleSobolev.norm_coeff_le u k

private theorem norm_le_sqrt_card_mul_of_support_subset {F : Finset ℤ} {B : ℝ} (hB : 0 ≤ B)
    {u : CircleSobolev 0 ℂ} (hsupp : ∀ k : ℤ, k ∉ F → u.coeff k = 0)
    (hbound : ∀ k ∈ F, ‖u.coeff k‖ ≤ B) :
    ‖u‖ ≤ √(F.card : ℝ) * B := by
  have hsq : ‖u‖ ^ 2 ≤ (√(F.card : ℝ) * B) ^ 2 := by
    rw [CircleSobolev.norm_sq_eq_tsum, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have htsum : (∑' k : ℤ, CircleSobolev.weight (2 * 0) k * ‖u.coeff k‖ ^ 2) =
        ∑ k ∈ F, ‖u.coeff k‖ ^ 2 := by
      rw [tsum_eq_sum (s := F)]
      · refine Finset.sum_congr rfl fun k _ ↦ by simp
      · intro k hk; simp [hsupp k hk]
    rw [htsum]
    calc
      ∑ k ∈ F, ‖u.coeff k‖ ^ 2 ≤ ∑ _k ∈ F, B ^ 2 :=
        Finset.sum_le_sum fun k hk ↦
          (pow_le_pow_iff_left₀ (norm_nonneg _) hB two_ne_zero).2 (hbound k hk)
      _ = (F.card : ℝ) * B ^ 2 := by simp
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

/-- Uniform high-frequency `L²` a priori estimate for the stationary scalar operator
`𝒫_τ = L_β - τ² + i τ a²`. -/
theorem exists_norm_le_stationaryOp {β : ℝ} (hβ : 0 < β) {a : AddCircle (2 * Real.pi) → ℝ}
    (ha : ContDiff ℝ ∞ fun x : ℝ ↦ a x) (hane : ∃ x, a x ≠ 0) :
    ∃ C > 0, ∃ τ₀ > 0, ∀ τ : ℝ, τ₀ ≤ |τ| → ∀ w : CircleSobolev 1 ℂ,
      ‖CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 by norm_num) w‖ ≤
        C * ‖stationaryOp hβ a τ w‖ := by
  set χ : AddCircle (2 * Real.pi) → ℝ := fun x ↦ √β * a x ^ 2
  have hχ : ContDiff ℝ ∞ fun x : ℝ ↦ χ x := contDiff_const.mul (ha.pow 2)
  have hχ0 : ∀ x, 0 ≤ χ x := fun x ↦ mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
  have hχne : ∃ x, χ x ≠ 0 := by
    obtain ⟨x₀, hx₀⟩ := hane
    exact ⟨x₀, mul_ne_zero (Real.sqrt_pos.mpr hβ).ne' (pow_ne_zero 2 hx₀)⟩
  obtain ⟨C₁, hC₁, σ₀, hσ₀, hQ⟩ := CircleSobolev.exists_norm_le_halfWaveDampedOp hχ hχ0 hχne
  set ι := CircleSobolev.inclusion (E := ℂ) (show (0 : ℝ) ≤ 1 by norm_num)
  set M_χ : CircleSobolev 0 ℂ →L[ℂ] CircleSobolev 0 ℂ :=
    CircleSobolev.mulFourierSeries (fourierCoeff fun x ↦ (χ x : ℂ))
  set M : ℝ := ‖M_χ‖
  set N : ℕ := ⌈2 * C₁ / β ^ 2⌉₊ + 1
  set S : Set ℤ := {k : ℤ | |(k : ℝ)| ≤ (N : ℝ)}
  set F : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  set A : ℝ := √(F.card : ℝ) * (1 / β) * ((N : ℝ) + M + 1 / β)
  set D : ℝ := √(F.card : ℝ) * (1 / β)
  set σ₁ : ℝ := max σ₀ (max 1 (4 * C₁ * A + 1))
  have hσ₁_pos : 0 < σ₁ := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans (le_max_right _ _))
  refine ⟨4 * C₁ * (1 + D) * β, by positivity, σ₁ / √β, by positivity, fun τ hτ w ↦ ?_⟩
  set σ : ℝ := √β * τ
  have hσ_ge : σ₁ ≤ |σ| := by
    rw [show |σ| = √β * |τ| by rw [abs_mul, abs_of_pos (Real.sqrt_pos.mpr hβ)],
      ← div_le_iff₀' (Real.sqrt_pos.mpr hβ)]
    exact hτ
  have hσ_ge_σ₀ : σ₀ ≤ |σ| := (le_max_left _ _).trans hσ_ge
  have hσ_ge_one : 1 ≤ |σ| := ((le_max_left _ _).trans (le_max_right _ _)).trans hσ_ge
  have hσ_ge_A : 4 * C₁ * A + 1 ≤ |σ| :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hσ_ge
  have hσ_pos : 0 < |σ| := lt_of_lt_of_le zero_lt_one hσ_ge_one
  set f : CircleSobolev 0 ℂ := CircleSobolev.halfWaveDampedOp χ σ w + Rβ hβ (ι w)
  have hcoeff_bound : ∀ k : ℤ,
      ‖w.coeff k‖ ≤ ((|(k : ℝ)| + M + 1 / β) / |σ|) * ‖ι w‖ + ‖f‖ := by
    intro k
    have hfk : ((σ ^ 2 : ℝ) : ℂ) * w.coeff k =
        ((|(k : ℝ)| : ℝ) : ℂ) * w.coeff k + ((σ : ℂ) * Complex.I) * (M_χ (ι w)).coeff k +
          (rSymbol β k : ℂ) * w.coeff k - f.coeff k := by
      have hc : f.coeff k =
          ((|(k : ℝ)| : ℝ) : ℂ) * w.coeff k - ((σ ^ 2 : ℝ) : ℂ) * w.coeff k +
            ((σ : ℂ) * Complex.I) * (M_χ (ι w)).coeff k + (rSymbol β k : ℂ) * w.coeff k := by
        dsimp only [f]
        rw [CircleSobolev.coeff_add, Pi.add_apply, CircleSobolev.halfWaveDampedOp_apply,
          CircleSobolev.coeff_add, Pi.add_apply, CircleSobolev.coeff_sub, Pi.sub_apply,
          CircleSobolev.coeff_absDeriv_two_pi, CircleSobolev.coeff_smul, CircleSobolev.coeff_smul,
          Pi.smul_apply, Pi.smul_apply, CircleSobolev.coeff_inclusion, coeff_Rβ,
          CircleSobolev.coeff_inclusion]
        simp only [smul_eq_mul, rSymbol, M_χ, ι]
      linear_combination hc
    have hwk : ‖w.coeff k‖ ≤ ‖ι w‖ := by
      have h1 := norm_coeff_le_norm_zero (ι w) k
      rwa [show (ι w).coeff k = w.coeff k from congrFun (CircleSobolev.coeff_inclusion _ w) k] at h1
    have hMk : ‖(M_χ (ι w)).coeff k‖ ≤ M * ‖ι w‖ :=
      (norm_coeff_le_norm_zero (M_χ (ι w)) k).trans (M_χ.le_opNorm (ι w))
    have hfk_norm : ‖f.coeff k‖ ≤ ‖f‖ := norm_coeff_le_norm_zero f k
    have hnorm : |σ| ^ 2 * ‖w.coeff k‖ ≤ (|(k : ℝ)| + |σ| * M + 1 / β) * ‖ι w‖ + ‖f‖ := by
      have h1 : ‖((σ ^ 2 : ℝ) : ℂ) * w.coeff k‖ = |σ| ^ 2 * ‖w.coeff k‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_pow]
      rw [← h1, hfk]
      have ht1 := norm_sub_le
        (((|(k : ℝ)| : ℝ) : ℂ) * w.coeff k + ((σ : ℂ) * Complex.I) * (M_χ (ι w)).coeff k +
          (rSymbol β k : ℂ) * w.coeff k) (f.coeff k)
      have ht2 := norm_add_le
        (((|(k : ℝ)| : ℝ) : ℂ) * w.coeff k + ((σ : ℂ) * Complex.I) * (M_χ (ι w)).coeff k)
        ((rSymbol β k : ℂ) * w.coeff k)
      have ht3 := norm_add_le (((|(k : ℝ)| : ℝ) : ℂ) * w.coeff k)
        (((σ : ℂ) * Complex.I) * (M_χ (ι w)).coeff k)
      have hb1 : ‖((|(k : ℝ)| : ℝ) : ℂ) * w.coeff k‖ ≤ |(k : ℝ)| * ‖ι w‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_abs]
        exact mul_le_mul_of_nonneg_left hwk (abs_nonneg _)
      have hb2 : ‖((σ : ℂ) * Complex.I) * (M_χ (ι w)).coeff k‖ ≤ |σ| * M * ‖ι w‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
          mul_assoc]
        exact mul_le_mul_of_nonneg_left hMk (abs_nonneg _)
      have hb3 : ‖(rSymbol β k : ℂ) * w.coeff k‖ ≤ (1 / β) * ‖ι w‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (abs_rSymbol_le_inv hβ k) hwk (norm_nonneg _) (by positivity)
      linarith
    have hσ2_pos : 0 < |σ| ^ 2 := by positivity
    have hdiv : ‖w.coeff k‖ ≤
        (|(k : ℝ)| + |σ| * M + 1 / β) / |σ| ^ 2 * ‖ι w‖ + ‖f‖ / |σ| ^ 2 := by
      rw [← mul_div_right_comm, ← add_div, le_div_iff₀ hσ2_pos]; linarith
    have hcoef1 : (|(k : ℝ)| + |σ| * M + 1 / β) / |σ| ^ 2 ≤ (|(k : ℝ)| + M + 1 / β) / |σ| := by
      rw [div_le_div_iff₀ hσ2_pos hσ_pos]
      have hnum : |(k : ℝ)| + |σ| * M + 1 / β ≤ |σ| * (|(k : ℝ)| + M + 1 / β) := by
        nlinarith [abs_nonneg (k : ℝ), hσ_ge_one, show (0 : ℝ) ≤ 1 / β by positivity]
      nlinarith
    have hcoef2 : ‖f‖ / |σ| ^ 2 ≤ ‖f‖ := div_le_self (norm_nonneg _) (by nlinarith [hσ_ge_one])
    nlinarith [hdiv, hcoef1, hcoef2, norm_nonneg (ι w)]
  have htail : ‖CircleSobolev.freqProj Sᶜ (Rβ hβ (ι w))‖ ≤ (1 / (2 * C₁)) * ‖ι w‖ := by
    refine CircleSobolev.norm_le_of_forall_le fun k ↦ ?_
    rw [CircleSobolev.weight_zero_left, one_mul, one_mul]
    by_cases hk : k ∈ Sᶜ
    · rw [CircleSobolev.coeff_freqProj_of_mem _ hk, coeff_Rβ, CircleSobolev.coeff_inclusion,
        norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hgt : (N : ℝ) < |(k : ℝ)| := by
        simpa only [S, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] using hk
      have hk0 : k ≠ 0 := by
        intro h0; subst h0; simp only [Int.cast_zero, abs_zero] at hgt
        linarith [Nat.cast_nonneg (α := ℝ) N]
      have hN_ge : 2 * C₁ / β ^ 2 < (N : ℝ) := by
        dsimp only [N]; push_cast; linarith [Nat.le_ceil (2 * C₁ / β ^ 2)]
      have hr : |rSymbol β k| ≤ 1 / (2 * C₁) := by
        refine (abs_rSymbol_le_inv_sq_mul_abs hβ hk0).trans ?_
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul]
        have h1 := (div_lt_iff₀ (by positivity : 0 < β ^ 2)).1 (hN_ge.trans hgt)
        linarith
      exact mul_le_mul_of_nonneg_right hr (norm_nonneg _)
    · rw [CircleSobolev.coeff_freqProj_of_notMem _ hk, norm_zero]; positivity
  have hlow : ‖CircleSobolev.freqProj S (Rβ hβ (ι w))‖ ≤ (A / |σ|) * ‖ι w‖ + D * ‖f‖ := by
    have hB : 0 ≤ (1 / β) * (((N : ℝ) + M + 1 / β) / |σ| * ‖ι w‖ + ‖f‖) := by positivity
    have hle := norm_le_sqrt_card_mul_of_support_subset (F := F) hB
      (u := CircleSobolev.freqProj S (Rβ hβ (ι w)))
      (fun k hk ↦ CircleSobolev.coeff_freqProj_of_notMem _ fun hmem ↦ hk <| by
        simp only [F, Finset.mem_Icc]
        have ⟨h1, h2⟩ := abs_le.1 (show |(k : ℝ)| ≤ (N : ℝ) from hmem)
        exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩)
      (fun k _ ↦ by
        by_cases hmem : k ∈ S
        · rw [CircleSobolev.coeff_freqProj_of_mem _ hmem, coeff_Rβ, CircleSobolev.coeff_inclusion,
            norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hleN : |(k : ℝ)| ≤ (N : ℝ) := hmem
          have hwk' : ‖w.coeff k‖ ≤ (((N : ℝ) + M + 1 / β) / |σ|) * ‖ι w‖ + ‖f‖ :=
            (hcoeff_bound k).trans (by gcongr)
          exact mul_le_mul (abs_rSymbol_le_inv hβ k) hwk' (norm_nonneg _) (by positivity)
        · rw [CircleSobolev.coeff_freqProj_of_notMem _ hmem, norm_zero]; exact hB)
    exact hle.trans_eq (by dsimp only [A, D]; ring)
  have hR_norm : ‖Rβ hβ (ι w)‖ ≤ (1 / (2 * C₁) + A / |σ|) * ‖ι w‖ + D * ‖f‖ := by
    have hsplit : Rβ hβ (ι w) =
        CircleSobolev.freqProj S (Rβ hβ (ι w)) + CircleSobolev.freqProj Sᶜ (Rβ hβ (ι w)) := by
      simpa using (congrArg (fun L ↦ L (Rβ hβ (ι w)))
        (CircleSobolev.freqProj_add_compl (s := 0) (E := ℂ) S)).symm
    have htri : ‖Rβ hβ (ι w)‖ ≤ ‖CircleSobolev.freqProj S (Rβ hβ (ι w))‖ +
        ‖CircleSobolev.freqProj Sᶜ (Rβ hβ (ι w))‖ := by
      conv_lhs => rw [hsplit]
      exact norm_add_le _ _
    linarith [htri, hlow, htail]
  have hstep : ‖ι w‖ ≤ C₁ * (1 + D) * ‖f‖ + (1 / 2 + C₁ * (A / |σ|)) * ‖ι w‖ := by
    have h1 : ‖ι w‖ ≤ C₁ * ‖f - Rβ hβ (ι w)‖ := by
      simpa only [show CircleSobolev.halfWaveDampedOp χ σ w = f - Rβ hβ (ι w) by
        dsimp only [f]; abel] using hQ σ hσ_ge_σ₀ w
    have h3 : C₁ * (1 / (2 * C₁) + A / |σ|) = 1 / 2 + C₁ * (A / |σ|) := by field_simp [hC₁.ne']
    calc
      ‖ι w‖ ≤ C₁ * ‖f - Rβ hβ (ι w)‖ := h1
      _ ≤ C₁ * (‖f‖ + ‖Rβ hβ (ι w)‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) hC₁.le
      _ ≤ C₁ * (‖f‖ + ((1 / (2 * C₁) + A / |σ|) * ‖ι w‖ + D * ‖f‖)) :=
          mul_le_mul_of_nonneg_left (by linarith [hR_norm]) hC₁.le
      _ = C₁ * (1 + D) * ‖f‖ + (C₁ * (1 / (2 * C₁) + A / |σ|)) * ‖ι w‖ := by ring
      _ = C₁ * (1 + D) * ‖f‖ + (1 / 2 + C₁ * (A / |σ|)) * ‖ι w‖ := by rw [h3]
  have habsorb : C₁ * (A / |σ|) ≤ 1 / 4 := by
    rw [mul_div_assoc', div_le_iff₀ hσ_pos]; linarith [hσ_ge_A]
  have hbound_f : ‖ι w‖ ≤ 4 * C₁ * (1 + D) * ‖f‖ := by
    nlinarith [hstep, habsorb, norm_nonneg (ι w)]
  have hf_eq : ‖f‖ = β * ‖stationaryOp hβ a τ w‖ := by
    rw [show f = (β : ℂ) • stationaryOp hβ a τ w from (beta_smul_stationaryOp hβ a τ w).symm,
      norm_smul, Complex.norm_real, Real.norm_of_nonneg hβ.le]
  rw [hf_eq] at hbound_f; linarith

private def shiftedAbsDerivEquiv : CircleSobolev 1 ℂ ≃L[ℂ] CircleSobolev 0 ℂ :=
  CircleSobolev.fourierMultiplierEquiv (s := 1) (t := 0) (E := ℂ)
    (fun n ↦ ((1 + |(n : ℝ)| : ℝ) : ℂ)) (c := 1) (C := 1) zero_lt_one
    (fun n ↦ by
      rw [CircleSobolev.weight_zero_left, one_mul, one_mul, CircleSobolev.weight_def,
        Real.rpow_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)])
    (fun n ↦ by
      rw [CircleSobolev.weight_zero_left, one_mul, one_mul, CircleSobolev.weight_def,
        Real.rpow_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)])

private theorem shiftedAbsDerivEquiv_apply (w : CircleSobolev 1 ℂ) :
    shiftedAbsDerivEquiv w =
      CircleSobolev.absDeriv (2 * Real.pi) (show (0 : ℝ) + 1 ≤ 1 by norm_num) w +
        CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 by norm_num) w := by
  ext n
  rw [shiftedAbsDerivEquiv, CircleSobolev.coeff_fourierMultiplierEquiv, CircleSobolev.coeff_add,
    Pi.add_apply, CircleSobolev.coeff_absDeriv_two_pi, CircleSobolev.coeff_inclusion]
  simp only [smul_eq_mul]; push_cast; ring

/-- Fredholm bijectivity for `stationaryOp`: injectivity implies bijectivity. -/
theorem bijective_stationaryOp_of_injective {β : ℝ} (hβ : 0 < β)
    (a : AddCircle (2 * Real.pi) → ℝ) (τ : ℝ)
    (hinj : Function.Injective (stationaryOp hβ a τ)) :
    Function.Bijective (stationaryOp hβ a τ) := by
  set ι := CircleSobolev.inclusion (E := ℂ) (show (0 : ℝ) ≤ 1 by norm_num)
  set σ : ℝ := √β * τ
  set M_χ : CircleSobolev 0 ℂ →L[ℂ] CircleSobolev 0 ℂ :=
    CircleSobolev.mulFourierSeries (fourierCoeff fun x ↦ ((√β * a x ^ 2 : ℝ) : ℂ))
  set B_op : CircleSobolev 0 ℂ →L[ℂ] CircleSobolev 0 ℂ :=
    (-(((σ ^ 2 + 1 : ℝ) : ℂ))) • ContinuousLinearMap.id ℂ _ +
      ((σ : ℂ) * Complex.I) • M_χ + Rβ hβ
  set K : CircleSobolev 1 ℂ →L[ℂ] CircleSobolev 0 ℂ := B_op.comp ι
  set P_scaled : CircleSobolev 1 ℂ →L[ℂ] CircleSobolev 0 ℂ := (β : ℂ) • stationaryOp hβ a τ
  have hdecomp : P_scaled = shiftedAbsDerivEquiv.toContinuousLinearMap + K := by
    ext w n
    have h1 : P_scaled w = shiftedAbsDerivEquiv w + K w := by
      change (β : ℂ) • stationaryOp hβ a τ w = _
      rw [beta_smul_stationaryOp hβ a τ w, CircleSobolev.halfWaveDampedOp_apply,
        shiftedAbsDerivEquiv_apply]
      dsimp only [K, B_op, σ, M_χ, ι]
      simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply,
        ContinuousLinearMap.id_apply]
      rw [Complex.ofReal_add, Complex.ofReal_one, neg_add_rev, add_smul, neg_smul, neg_smul,
        one_smul]
      abel
    exact congrArg (fun c : CircleSobolev 0 ℂ ↦ c.coeff n) h1
  set A : CircleSobolev 1 ℂ →L[ℂ] CircleSobolev 1 ℂ :=
    -(shiftedAbsDerivEquiv.symm.toContinuousLinearMap.comp K)
  have hA_comp : IsCompactOperator A := by
    have hK : IsCompactOperator K :=
      (CircleSobolev.isCompactOperator_inclusion (E := ℂ)
        (show (0 : ℝ) < 1 by norm_num)).clm_comp B_op
    have h1 : IsCompactOperator
        (fun w ↦ -((shiftedAbsDerivEquiv.symm.toContinuousLinearMap.comp K) w)) :=
      (hK.clm_comp shiftedAbsDerivEquiv.symm.toContinuousLinearMap).neg
    convert h1 using 1
  have hfactor : shiftedAbsDerivEquiv.toContinuousLinearMap.comp
      ((1 : CircleSobolev 1 ℂ →L[ℂ] CircleSobolev 1 ℂ) - A) = P_scaled := by
    ext w n
    have h1 : shiftedAbsDerivEquiv
        (((1 : CircleSobolev 1 ℂ →L[ℂ] CircleSobolev 1 ℂ) - A) w) = P_scaled w := by
      rw [sub_apply, one_apply_eq_self, hdecomp, add_apply]
      simp only [A, neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        sub_neg_eq_add, map_add, ContinuousLinearEquiv.apply_symm_apply]
    exact congrArg (fun c : CircleSobolev 0 ℂ ↦ c.coeff n) h1
  have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  have hinj_scaled : Function.Injective P_scaled := fun _ _ h ↦ hinj (smul_right_injective _ hβc h)
  have hno_eig : ¬ Module.End.HasEigenvalue (A : Module.End ℂ (CircleSobolev 1 ℂ)) 1 := by
    intro heig
    rw [Module.End.hasEigenvalue_iff] at heig
    obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot heig
    rw [Module.End.mem_eigenspace_iff, one_smul] at hv_mem
    have h0 : P_scaled v = 0 := by
      rw [← hfactor, ContinuousLinearMap.comp_apply, sub_apply, one_apply_eq_self]
      change shiftedAbsDerivEquiv (v - A v) = 0
      rw [show A v = v from hv_mem, sub_self, map_zero]
    exact hv_ne (hinj_scaled (h0.trans (map_zero _).symm))
  have hres : (1 : ℂ) ∈ resolventSet ℂ A :=
    (hA_comp.hasEigenvalue_or_mem_resolventSet one_ne_zero).resolve_left hno_eig
  rw [spectrum.mem_resolventSet_iff] at hres
  have hbij_scaled : Function.Bijective P_scaled := by
    rw [← hfactor]
    exact shiftedAbsDerivEquiv.bijective.comp
      (ContinuousLinearMap.isUnit_iff_bijective.1 (by simpa using hres))
  refine ⟨hinj, fun y ↦ ?_⟩
  obtain ⟨w, hw⟩ := hbij_scaled.2 ((β : ℂ) • y)
  exact ⟨w, smul_right_injective _ hβc hw⟩

/-- Continuous linear equivalence upgrading an injective `stationaryOp`. -/
def stationaryOpEquiv {β : ℝ} (hβ : 0 < β) (a : AddCircle (2 * Real.pi) → ℝ) (τ : ℝ)
    (hinj : Function.Injective (stationaryOp hβ a τ)) :
    CircleSobolev 1 ℂ ≃L[ℂ] CircleSobolev 0 ℂ :=
  ContinuousLinearEquiv.ofBijective (stationaryOp hβ a τ)
    (LinearMap.ker_eq_bot.2 hinj)
    (LinearMap.range_eq_top.2 (bijective_stationaryOp_of_injective hβ a τ hinj).2)

/-- Evaluation of `stationaryOpEquiv`. -/
@[simp]
theorem stationaryOpEquiv_apply {β : ℝ} (hβ : 0 < β) (a : AddCircle (2 * Real.pi) → ℝ) (τ : ℝ)
    (hinj : Function.Injective (stationaryOp hβ a τ)) (w : CircleSobolev 1 ℂ) :
    stationaryOpEquiv hβ a τ hinj w = stationaryOp hβ a τ w := by rfl

private theorem inner_stationaryOp_adj {β : ℝ} (hβ : 0 < β) {a : AddCircle (2 * Real.pi) → ℝ}
    (ha : ContDiff ℝ ∞ fun x : ℝ ↦ a x) (τ : ℝ) (u v : CircleSobolev 1 ℂ) :
    ⟪stationaryOp hβ a (-τ) u, CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 by norm_num) v⟫_ℂ =
      ⟪CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 by norm_num) u, stationaryOp hβ a τ v⟫_ℂ := by
  set ι := CircleSobolev.inclusion (E := ℂ) (show (0 : ℝ) ≤ 1 by norm_num)
  rw [stationaryOp_apply, stationaryOp_apply, inner_add_left, inner_sub_left, inner_add_right,
    inner_sub_right]
  have hL : ⟪Lβ hβ (show (0 : ℝ) + 1 ≤ 1 by norm_num) u, ι v⟫_ℂ =
      ⟪ι u, Lβ hβ (show (0 : ℝ) + 1 ≤ 1 by norm_num) v⟫_ℂ :=
    CircleSobolev.inner_inclusion_fourierMultiplier_of_real (show (0 : ℝ) ≤ 1 by norm_num)
      (weight_mul_norm_ellSymbol_le hβ (show (0 : ℝ) + 1 ≤ 1 by norm_num)) u v
  have hsq : ⟪(((-τ) ^ 2 : ℝ) : ℂ) • ι u, ι v⟫_ℂ = ⟪ι u, ((τ ^ 2 : ℝ) : ℂ) • ι v⟫_ℂ := by
    rw [neg_sq, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  have hM : ⟪(((-τ : ℝ) : ℂ) * Complex.I) • mulOp (fun x ↦ a x ^ 2) 0 (ι u), ι v⟫_ℂ =
      ⟪ι u, ((τ : ℂ) * Complex.I) • mulOp (fun x ↦ a x ^ 2) 0 (ι v)⟫_ℂ := by
    rw [inner_smul_left, inner_smul_right, inner_mulOp (ha.pow 2)]
    simp only [map_mul, Complex.conj_I, Complex.ofReal_neg, map_neg, Complex.conj_ofReal]; ring
  rw [hL, hsq, hM]

/-- Uniform high-frequency invertibility of `𝒫_τ = L_β - τ² + i τ a²` together with the unique
bounded `L²(𝕋)` extension `E` of `𝒫_τ⁻¹ K_β` satisfying `‖E‖ ≤ C |τ|`. -/
theorem exists_stationaryOpEquiv_and_Kβ_ext {β : ℝ} (hβ : 0 < β)
    {a : AddCircle (2 * Real.pi) → ℝ}
    (ha : ContDiff ℝ ∞ fun x : ℝ ↦ a x) (hane : ∃ x, a x ≠ 0) :
    ∃ C > 0, ∃ τ₀ > 0, ∀ τ : ℝ, τ₀ ≤ |τ| →
      ∃ (e : CircleSobolev 1 ℂ ≃L[ℂ] CircleSobolev 0 ℂ)
        (E : CircleSobolev 0 ℂ →L[ℂ] CircleSobolev 0 ℂ),
        (∀ w, e w = stationaryOp hβ a τ w) ∧
        ‖(CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 by norm_num)).comp
          e.symm.toContinuousLinearMap‖ ≤ C ∧
        (∀ g : CircleSobolev (1 / 2) ℂ,
          E (CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 / 2 by norm_num) g) =
            CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 by norm_num)
              (e.symm (Kβ hβ (show (0 : ℝ) + 1 / 2 ≤ 1 / 2 by norm_num) g))) ∧
        (∀ E' : CircleSobolev 0 ℂ →L[ℂ] CircleSobolev 0 ℂ,
          (∀ g : CircleSobolev (1 / 2) ℂ,
            E' (CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 / 2 by norm_num) g) =
              CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 by norm_num)
                (e.symm (Kβ hβ (show (0 : ℝ) + 1 / 2 ≤ 1 / 2 by norm_num) g))) →
          E' = E) ∧
        ‖E‖ ≤ C * |τ| := by
  obtain ⟨C₁, hC₁, τ₁, _, hbound⟩ := exists_norm_le_stationaryOp hβ ha hane
  refine ⟨C₁ + 1, by positivity, max 1 τ₁, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun τ hτ ↦ ?_⟩
  have hτ_one : 1 ≤ |τ| := (le_max_left _ _).trans hτ
  have hτ_ge : τ₁ ≤ |τ| := (le_max_right _ _).trans hτ
  have hneg_ge : τ₁ ≤ |-τ| := by rwa [abs_neg]
  have mk_inj : ∀ σ : ℝ, τ₁ ≤ |σ| → Function.Injective (stationaryOp hβ a σ) := by
    intro σ hσ w₁ w₂ h
    have hsub : stationaryOp hβ a σ (w₁ - w₂) = 0 := by rw [map_sub, h, sub_self]
    have hι0 : CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 by norm_num) (w₁ - w₂) = 0 :=
      norm_le_zero_iff.1 (by simpa [hsub] using hbound σ hσ (w₁ - w₂))
    exact sub_eq_zero.1
      (CircleSobolev.inclusion_injective (show (0 : ℝ) ≤ 1 by norm_num)
        (hι0.trans (map_zero _).symm))
  set e : CircleSobolev 1 ℂ ≃L[ℂ] CircleSobolev 0 ℂ := stationaryOpEquiv hβ a τ (mk_inj τ hτ_ge)
  set e_neg : CircleSobolev 1 ℂ ≃L[ℂ] CircleSobolev 0 ℂ :=
    stationaryOpEquiv hβ a (-τ) (mk_inj (-τ) hneg_ge)
  set ι := CircleSobolev.inclusion (E := ℂ) (show (0 : ℝ) ≤ 1 by norm_num)
  set S : CircleSobolev 0 ℂ →L[ℂ] CircleSobolev 0 ℂ :=
    (Kβ hβ (show (0 : ℝ) + 1 / 2 ≤ 1 by norm_num)).comp e_neg.symm.toContinuousLinearMap
  set E : CircleSobolev 0 ℂ →L[ℂ] CircleSobolev 0 ℂ := S.adjoint
  have he_norm : ‖ι.comp e.symm.toContinuousLinearMap‖ ≤ C₁ + 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun φ ↦ ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    have h1 := hbound τ hτ_ge (e.symm φ)
    rw [show stationaryOp hβ a τ (e.symm φ) = φ by
      simpa only [e, stationaryOpEquiv_apply] using e.apply_symm_apply φ] at h1
    nlinarith [norm_nonneg φ]
  have hS_norm : ‖S‖ ≤ (C₁ + 1) * |τ| := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun φ ↦ ?_
    set w : CircleSobolev 1 ℂ := e_neg.symm φ
    have hw_eq : stationaryOp hβ a (-τ) w = φ := by
      simpa only [e_neg, stationaryOpEquiv_apply] using e_neg.apply_symm_apply φ
    have hw_norm : ‖ι w‖ ≤ C₁ * ‖φ‖ := by have h1 := hbound (-τ) hneg_ge w; rwa [hw_eq] at h1
    have hre : (⟪ι w, φ⟫_ℂ).re =
        ‖Kβ hβ (show (0 : ℝ) + 1 / 2 ≤ 1 by norm_num) w‖ ^ 2 - τ ^ 2 * ‖ι w‖ ^ 2 := by
      have him_M : (⟪ι w, mulOp (fun x ↦ a x ^ 2) 0 (ι w)⟫_ℂ).im = 0 := by
        rw [mulOp_def]; exact CircleSobolev.im_inner_mulFourierSeries_eq_zero (ha.pow 2) (ι w)
      rw [← hw_eq, stationaryOp_apply, inner_add_right, inner_sub_right, Complex.add_re,
        Complex.sub_re, inner_Lβ_eq_norm_Kβ_sq hβ w, Kβ_inclusion, Complex.ofReal_re,
        inner_smul_right, inner_self_eq_norm_sq_to_K, inner_smul_right]
      change ‖Kβ hβ (show (0 : ℝ) + 1 / 2 ≤ 1 by norm_num) w‖ ^ 2 -
          ((((-τ) ^ 2 : ℝ) : ℂ) * ((‖ι w‖ : ℂ) ^ 2)).re +
          ((((-τ : ℝ) : ℂ) * Complex.I) * ⟪ι w, mulOp (fun x ↦ a x ^ 2) 0 (ι w)⟫_ℂ).re = _
      simp only [neg_sq, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, him_M]; ring
    have hK_sq : ‖Kβ hβ (show (0 : ℝ) + 1 / 2 ≤ 1 by norm_num) w‖ ^ 2 ≤
        ((C₁ + 1) * |τ| * ‖φ‖) ^ 2 := by
      have hcs : (⟪ι w, φ⟫_ℂ).re ≤ ‖ι w‖ * ‖φ‖ :=
        (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
      have h2 : τ ^ 2 * ‖ι w‖ ^ 2 ≤ τ ^ 2 * (C₁ * ‖φ‖) ^ 2 :=
        mul_le_mul_of_nonneg_left
          ((pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).2 hw_norm)
          (sq_nonneg _)
      have h3 : ‖ι w‖ * ‖φ‖ ≤ C₁ * ‖φ‖ ^ 2 := by nlinarith [hw_norm, norm_nonneg φ]
      have h4 : 1 ≤ τ ^ 2 := by nlinarith [sq_abs τ, hτ_one]
      have h5 : C₁ * ‖φ‖ ^ 2 ≤ τ ^ 2 * (C₁ * ‖φ‖ ^ 2) := by nlinarith [h4, sq_nonneg ‖φ‖, hC₁]
      have h7 : (C₁ ^ 2 + C₁) * (|τ| ^ 2 * ‖φ‖ ^ 2) ≤ (C₁ + 1) ^ 2 * (|τ| ^ 2 * ‖φ‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      calc
        ‖Kβ hβ (show (0 : ℝ) + 1 / 2 ≤ 1 by norm_num) w‖ ^ 2
          ≤ τ ^ 2 * (C₁ * ‖φ‖) ^ 2 + τ ^ 2 * (C₁ * ‖φ‖ ^ 2) := by linarith
        _ = (C₁ ^ 2 + C₁) * (|τ| ^ 2 * ‖φ‖ ^ 2) := by rw [← sq_abs τ]; ring
        _ ≤ (C₁ + 1) ^ 2 * (|τ| ^ 2 * ‖φ‖ ^ 2) := h7
        _ = ((C₁ + 1) * |τ| * ‖φ‖) ^ 2 := by ring
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hK_sq
  have hE_agree : ∀ g : CircleSobolev (1 / 2) ℂ,
      E (CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 / 2 by norm_num) g) =
        ι (e.symm (Kβ hβ (show (0 : ℝ) + 1 / 2 ≤ 1 / 2 by norm_num) g)) := by
    intro g
    refine ext_inner_left ℂ fun φ ↦ ?_
    set u : CircleSobolev 1 ℂ := e_neg.symm φ
    set v : CircleSobolev 1 ℂ := e.symm (Kβ hβ (show (0 : ℝ) + 1 / 2 ≤ 1 / 2 by norm_num) g)
    have hu_eq : stationaryOp hβ a (-τ) u = φ := by
      simpa only [e_neg, stationaryOpEquiv_apply] using e_neg.apply_symm_apply φ
    have hv_eq : stationaryOp hβ a τ v =
        Kβ hβ (show (0 : ℝ) + 1 / 2 ≤ 1 / 2 by norm_num) g := by
      simpa only [e, stationaryOpEquiv_apply] using e.apply_symm_apply _
    calc
      ⟪φ, E (CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 / 2 by norm_num) g)⟫_ℂ
        = ⟪S φ, CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 / 2 by norm_num) g⟫_ℂ :=
            ContinuousLinearMap.adjoint_inner_right S φ _
      _ = ⟪Kβ hβ (show (0 : ℝ) + 1 / 2 ≤ 1 / 2 by norm_num)
              (CircleSobolev.inclusion (show (1 / 2 : ℝ) ≤ 1 by norm_num) u),
            CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 / 2 by norm_num) g⟫_ℂ := by
            rw [Kβ_inclusion]; rfl
      _ = ⟪ι u, Kβ hβ (show (0 : ℝ) + 1 / 2 ≤ 1 / 2 by norm_num) g⟫_ℂ := by
            rw [inner_Kβ_symm hβ]; congr 1; ext k; simp [ι]
      _ = ⟪ι u, stationaryOp hβ a τ v⟫_ℂ := by rw [hv_eq]
      _ = ⟪stationaryOp hβ a (-τ) u, ι v⟫_ℂ := (inner_stationaryOp_adj hβ ha τ u v).symm
      _ = ⟪φ, ι v⟫_ℂ := by rw [hu_eq]
  refine ⟨e, E, fun w ↦ rfl, he_norm, hE_agree, fun E' hE' ↦ ?_, ?_⟩
  · ext q k
    have hlim : Tendsto (fun F : Finset ℤ ↦ ∑ j ∈ F, CircleSobolev.single (s := 0) j (q.coeff j))
        atTop (𝓝 q) := CircleSobolev.hasSum_single q
    have hE'_lim : Tendsto (fun F : Finset ℤ ↦
        E' (∑ j ∈ F, CircleSobolev.single (s := 0) j (q.coeff j))) atTop (𝓝 (E' q)) :=
      (E'.continuous.tendsto q).comp hlim
    have hE_lim : Tendsto (fun F : Finset ℤ ↦
        E (∑ j ∈ F, CircleSobolev.single (s := 0) j (q.coeff j))) atTop (𝓝 (E q)) :=
      (E.continuous.tendsto q).comp hlim
    have heq_fn : (fun F : Finset ℤ ↦
        E' (∑ j ∈ F, CircleSobolev.single (s := 0) j (q.coeff j))) =
        fun F : Finset ℤ ↦ E (∑ j ∈ F, CircleSobolev.single (s := 0) j (q.coeff j)) := by
      funext F
      have hsum : (∑ j ∈ F, CircleSobolev.single (s := 0) j (q.coeff j)) =
          CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 / 2 by norm_num)
            (∑ j ∈ F, CircleSobolev.single (s := 1 / 2) j (q.coeff j)) := by
        ext n
        simp [map_sum, CircleSobolev.coeff_single]
      rw [hsum, hE', hE_agree]
    rw [heq_fn] at hE'_lim
    exact congrArg (fun c : CircleSobolev 0 ℂ ↦ c.coeff k) (tendsto_nhds_unique hE'_lim hE_lim)
  · rw [show ‖E‖ = ‖S‖ from ContinuousLinearMap.adjoint.norm_map S]; exact hS_norm

/-! ### Step 3: High-frequency estimate for `P_β^{1/2} v` -/

private theorem norm_PβSqrt0_le {β : ℝ} (hβ : 0 < β) (u : CircleSobolev 0 ℂ) :
    ‖PβSqrt0 hβ u‖ ≤ ‖u‖ := by
  simpa using CircleSobolev.norm_le_of_forall_le (s := 0) (t := 0) (C := 1)
    (a := u) (b := PβSqrt0 hβ u) fun k ↦ by
      rw [CircleSobolev.weight_zero_left, one_mul, one_mul, one_mul, coeff_PβSqrt0, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.sqrt_le_one.mpr (pSymbol_le_one hβ k))

private theorem sqrt_pSymbol_le_of_abs_kappa_gt {β τ : ℝ} (hβ : 0 < β) (hτ : 0 < |τ|)
    {k : ℤ} (hk : |τ| / 2 < |kappa β k|) :
    √(pSymbol β k) ≤ 2 / (β * |τ|) := by
  have hk_ne : k ≠ 0 := by
    intro h0; subst h0; simp only [kappa_zero, abs_zero] at hk; linarith
  have hk_pos : 0 < |(k : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk_ne)
  have hkap_sq : (|τ| / 2) ^ 2 < |(k : ℝ)| / β := by
    have h1 : (|τ| / 2) ^ 2 < |kappa β k| ^ 2 := pow_lt_pow_left₀ hk (by positivity) two_ne_zero
    rw [sq_abs, kappa_sq_eq hβ k] at h1; exact h1.trans_le (ellSymbol_le_div hβ k)
  have hp_le : pSymbol β k ≤ (2 / (β * |τ|)) ^ 2 := by
    have hpeq : pSymbol β k = Real.tanh (β * |(k : ℝ)|) / (β * |(k : ℝ)|) := by
      rcases lt_or_gt_of_ne hk_ne with hneg | hpos
      · rw [abs_of_neg (by exact_mod_cast hneg), ← pSymbol_neg,
          pSymbol_of_ne_zero β (neg_ne_zero.mpr hk_ne)]; push_cast; rfl
      · rw [abs_of_pos (by exact_mod_cast hpos), pSymbol_of_ne_zero β hk_ne]
    rw [hpeq]
    have h1 : Real.tanh (β * |(k : ℝ)|) / (β * |(k : ℝ)|) ≤ 1 / (β * |(k : ℝ)|) :=
      div_le_div_of_nonneg_right (Real.tanh_lt_one _).le (by positivity)
    have h2 : β ^ 2 * |τ| ^ 2 / 4 < β * |(k : ℝ)| := by
      have hmul := mul_lt_mul_of_pos_left hkap_sq (mul_pos hβ hβ)
      have hl : β * β * (|τ| / 2) ^ 2 = β ^ 2 * |τ| ^ 2 / 4 := by ring
      have hr : β * β * (|(k : ℝ)| / β) = β * |(k : ℝ)| := by field_simp [hβ.ne']
      linarith
    refine h1.trans ?_
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  exact (Real.sqrt_le_sqrt hp_le).trans_eq (Real.sqrt_sq (by positivity))

/-- High-frequency gain estimate for `P_β^{1/2} v` in the transformed `L² × L²` resolvent
system. -/
theorem norm_PβSqrt0_v_le {β : ℝ} (hβ : 0 < β) {a b : AddCircle (2 * Real.pi) → ℝ} :
    ∃ C > 0, ∃ τ₀ > 0, ∀ (τ : ℝ), τ₀ ≤ |τ| →
      ∀ (h_half v_half : CircleSobolev (1 / 2) ℂ) (f q : CircleSobolev 0 ℂ),
        let h := CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 / 2 by norm_num) h_half
        let v := CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 / 2 by norm_num) v_half
        ((τ : ℂ) * Complex.I) • h +
          Complex.I • Kβ hβ (show (0 : ℝ) + 1 / 2 ≤ 1 / 2 by norm_num) v_half +
          mulOp (fun x ↦ a x ^ 2) 0 h = f →
        ((τ : ℂ) * Complex.I) • v +
          Complex.I • Kβ hβ (show (0 : ℝ) + 1 / 2 ≤ 1 / 2 by norm_num) h_half +
          Cb hβ b v = q →
        ‖PβSqrt0 hβ v‖ ≤
          (C / |τ|) * (‖WithLp.toLp 2 (h, v)‖ + ‖WithLp.toLp 2 (f, q)‖) := by
  set M₀ : ℝ := max ‖mulOp (fun x ↦ a x ^ 2) 0‖ ‖Cb hβ b‖
  have hM₀ : 0 ≤ M₀ := le_trans (norm_nonneg _) (le_max_left _ _)
  refine ⟨2 * (1 + M₀) + 2 / β, by positivity, 1, zero_lt_one,
    fun τ hτ h_half v_half f q hEq1 hEq2 ↦ ?_⟩
  set h := CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 / 2 by norm_num) h_half
  set v := CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 / 2 by norm_num) v_half
  have hτ_pos : 0 < |τ| := lt_of_lt_of_le zero_lt_one hτ
  set S : Set ℤ := {k : ℤ | |kappa β k| ≤ |τ| / 2}
  set r₁ : CircleSobolev 0 ℂ := f - mulOp (fun x ↦ a x ^ 2) 0 h
  set r₂ : CircleSobolev 0 ℂ := q - Cb hβ b v
  have hr₁ : ((τ : ℂ) * Complex.I) • h +
      Complex.I • Kβ hβ (show (0 : ℝ) + 1 / 2 ≤ 1 / 2 by norm_num) v_half = r₁ := by
    dsimp only [r₁]; rw [← hEq1]; abel
  have hr₂ : ((τ : ℂ) * Complex.I) • v +
      Complex.I • Kβ hβ (show (0 : ℝ) + 1 / 2 ≤ 1 / 2 by norm_num) h_half = r₂ := by
    dsimp only [r₂]; rw [← hEq2]; abel
  have hlow_coeff : ∀ k : ℤ,
      (|τ| / 2) ^ 2 * ‖(CircleSobolev.freqProj S v).coeff k‖ ^ 2 ≤
        ‖r₁.coeff k‖ ^ 2 + ‖r₂.coeff k‖ ^ 2 := by
    intro k
    by_cases hk : k ∈ S
    · rw [CircleSobolev.coeff_freqProj_of_mem _ hk]
      have hk_le : |kappa β k| ≤ |τ| / 2 := hk
      have hc1 : Complex.I * ((τ : ℂ) * h.coeff k + (kappa β k : ℂ) * v.coeff k) =
          r₁.coeff k := by
        have h1 := congrArg (fun c : CircleSobolev 0 ℂ ↦ c.coeff k) hr₁
        simp only [CircleSobolev.coeff_add, Pi.add_apply, CircleSobolev.coeff_smul, Pi.smul_apply,
          coeff_Kβ, smul_eq_mul] at h1
        rw [show v_half.coeff k = v.coeff k by simp [v]] at h1; linear_combination h1
      have hc2 : Complex.I * ((kappa β k : ℂ) * h.coeff k + (τ : ℂ) * v.coeff k) =
          r₂.coeff k := by
        have h2 := congrArg (fun c : CircleSobolev 0 ℂ ↦ c.coeff k) hr₂
        simp only [CircleSobolev.coeff_add, Pi.add_apply, CircleSobolev.coeff_smul, Pi.smul_apply,
          coeff_Kβ, smul_eq_mul] at h2
        rw [show h_half.coeff k = h.coeff k by simp [h]] at h2; linear_combination h2
      have hplus : Complex.I * (((τ + kappa β k : ℝ) : ℂ) * (h.coeff k + v.coeff k)) =
          r₁.coeff k + r₂.coeff k := by push_cast; linear_combination hc1 + hc2
      have hminus : Complex.I * (((τ - kappa β k : ℝ) : ℂ) * (h.coeff k - v.coeff k)) =
          r₁.coeff k - r₂.coeff k := by push_cast; linear_combination hc1 - hc2
      have hgap_p : |τ| / 2 ≤ |τ + kappa β k| := by
        have htri := abs_sub_abs_le_abs_sub τ (-kappa β k)
        rw [sub_neg_eq_add, abs_neg] at htri; linarith
      have hgap_m : |τ| / 2 ≤ |τ - kappa β k| := by
        linarith [abs_sub_abs_le_abs_sub τ (kappa β k)]
      have hnp : (|τ| / 2) ^ 2 * ‖h.coeff k + v.coeff k‖ ^ 2 ≤ ‖r₁.coeff k + r₂.coeff k‖ ^ 2 := by
        rw [← hplus, norm_mul, Complex.norm_I, one_mul, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, mul_pow]
        exact mul_le_mul_of_nonneg_right
          ((pow_le_pow_iff_left₀ (by positivity) (abs_nonneg _) two_ne_zero).2 hgap_p)
          (sq_nonneg _)
      have hnm : (|τ| / 2) ^ 2 * ‖h.coeff k - v.coeff k‖ ^ 2 ≤ ‖r₁.coeff k - r₂.coeff k‖ ^ 2 := by
        rw [← hminus, norm_mul, Complex.norm_I, one_mul, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, mul_pow]
        exact mul_le_mul_of_nonneg_right
          ((pow_le_pow_iff_left₀ (by positivity) (abs_nonneg _) two_ne_zero).2 hgap_m)
          (sq_nonneg _)
      have hp1 := parallelogram_law_with_norm ℂ (h.coeff k) (v.coeff k)
      have hp2 := parallelogram_law_with_norm ℂ (r₁.coeff k) (r₂.coeff k)
      nlinarith [sq_nonneg ‖h.coeff k‖, sq_nonneg (|τ| / 2)]
    · rw [CircleSobolev.coeff_freqProj_of_notMem _ hk, norm_zero, zero_pow two_ne_zero, mul_zero]
      positivity
  have hlow_v : ‖CircleSobolev.freqProj S v‖ ≤
      (2 / |τ|) * (‖WithLp.toLp 2 (f, q)‖ + M₀ * ‖WithLp.toLp 2 (h, v)‖) := by
    have hsum_v : Summable fun k : ℤ ↦
        (|τ| / 2) ^ 2 * ‖(CircleSobolev.freqProj S v).coeff k‖ ^ 2 :=
      ((CircleSobolev.hasSum_norm_sq (CircleSobolev.freqProj S v)).summable.congr
        fun k ↦ by simp).mul_left _
    have hsum_r₁ : Summable fun k : ℤ ↦ ‖r₁.coeff k‖ ^ 2 :=
      (CircleSobolev.hasSum_norm_sq r₁).summable.congr fun k ↦ by simp
    have hsum_r₂ : Summable fun k : ℤ ↦ ‖r₂.coeff k‖ ^ 2 :=
      (CircleSobolev.hasSum_norm_sq r₂).summable.congr fun k ↦ by simp
    have htsum_le : (|τ| / 2) ^ 2 * ‖CircleSobolev.freqProj S v‖ ^ 2 ≤ ‖r₁‖ ^ 2 + ‖r₂‖ ^ 2 := by
      have h1 := hsum_v.tsum_le_tsum hlow_coeff (hsum_r₁.add hsum_r₂)
      rw [tsum_mul_left, hsum_r₁.tsum_add hsum_r₂] at h1
      simpa only [CircleSobolev.norm_sq_eq_tsum, mul_zero, CircleSobolev.weight_zero_left,
        one_mul] using h1
    have hr_norm : ‖WithLp.toLp 2 (r₁, r₂)‖ ≤
        ‖WithLp.toLp 2 (f, q)‖ + M₀ * ‖WithLp.toLp 2 (h, v)‖ := by
      have hdiff : WithLp.toLp 2 (r₁, r₂) =
          WithLp.toLp 2 (f, q) - WithLp.toLp 2 (mulOp (fun x ↦ a x ^ 2) 0 h, Cb hβ b v) := by
        apply WithLp.ofLp_injective 2; rfl
      have hMC : ‖WithLp.toLp 2 (mulOp (fun x ↦ a x ^ 2) 0 h, Cb hβ b v)‖ ≤
          M₀ * ‖WithLp.toLp 2 (h, v)‖ := by
        refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
        rw [WithLp.prod_norm_sq_eq_of_L2, mul_pow, WithLp.prod_norm_sq_eq_of_L2]
        dsimp only [WithLp.toLp_fst, WithLp.toLp_snd]
        have ha_sq : ‖mulOp (fun x ↦ a x ^ 2) 0 h‖ ^ 2 ≤ M₀ ^ 2 * ‖h‖ ^ 2 := by
          rw [← mul_pow]
          exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).2 <|
            ((mulOp (fun x ↦ a x ^ 2) 0).le_opNorm h).trans
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
        have hb_sq : ‖Cb hβ b v‖ ^ 2 ≤ M₀ ^ 2 * ‖v‖ ^ 2 := by
          rw [← mul_pow]
          exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).2 <|
            ((Cb hβ b).le_opNorm v).trans
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
        linarith
      have hsub : ‖WithLp.toLp 2 (r₁, r₂)‖ ≤ ‖WithLp.toLp 2 (f, q)‖ +
          ‖WithLp.toLp 2 (mulOp (fun x ↦ a x ^ 2) 0 h, Cb hβ b v)‖ := by
        rw [hdiff]; exact norm_sub_le _ _
      linarith
    have hmul : (|τ| / 2) * ‖CircleSobolev.freqProj S v‖ ≤ ‖WithLp.toLp 2 (r₁, r₂)‖ := by
      refine (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 ?_
      rw [mul_pow, WithLp.prod_norm_sq_eq_of_L2]; exact htsum_le
    have hdiv := (le_div_iff₀' (by positivity : 0 < |τ| / 2)).2 (hmul.trans hr_norm)
    rwa [div_div_eq_mul_div, mul_comm _ (2 : ℝ), ← div_mul_eq_mul_div] at hdiv
  have hhigh : ‖PβSqrt0 hβ (CircleSobolev.freqProj Sᶜ v)‖ ≤ (2 / (β * |τ|)) * ‖v‖ := by
    refine CircleSobolev.norm_le_of_forall_le fun k ↦ ?_
    rw [CircleSobolev.weight_zero_left, one_mul, one_mul, coeff_PβSqrt0]
    by_cases hk : k ∈ Sᶜ
    · rw [CircleSobolev.coeff_freqProj_of_mem _ hk, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      have hgt : |τ| / 2 < |kappa β k| := by
        simpa only [S, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] using hk
      exact mul_le_mul_of_nonneg_right (sqrt_pSymbol_le_of_abs_kappa_gt hβ hτ_pos hgt)
        (norm_nonneg _)
    · rw [CircleSobolev.coeff_freqProj_of_notMem _ hk, mul_zero, norm_zero]; positivity
  have hv_le_W : ‖v‖ ≤ ‖WithLp.toLp 2 (h, v)‖ := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [WithLp.prod_norm_sq_eq_of_L2]; dsimp only [WithLp.toLp_fst, WithLp.toLp_snd]
    linarith [sq_nonneg ‖h‖]
  have hsplit : PβSqrt0 hβ v =
      PβSqrt0 hβ (CircleSobolev.freqProj S v) + PβSqrt0 hβ (CircleSobolev.freqProj Sᶜ v) := by
    have hv_sum : v = CircleSobolev.freqProj S v + CircleSobolev.freqProj Sᶜ v := by
      simpa using (congrArg (fun L ↦ L v)
        (CircleSobolev.freqProj_add_compl (s := 0) (E := ℂ) S)).symm
    conv_lhs => rw [hv_sum, map_add]
  have hlow_P : ‖PβSqrt0 hβ (CircleSobolev.freqProj S v)‖ ≤
      (2 / |τ|) * (‖WithLp.toLp 2 (f, q)‖ + M₀ * ‖WithLp.toLp 2 (h, v)‖) :=
    (norm_PβSqrt0_le hβ _).trans hlow_v
  have hhigh_W : ‖PβSqrt0 hβ (CircleSobolev.freqProj Sᶜ v)‖ ≤
      (2 / (β * |τ|)) * ‖WithLp.toLp 2 (h, v)‖ :=
    hhigh.trans (mul_le_mul_of_nonneg_left hv_le_W (by positivity))
  have htri : ‖PβSqrt0 hβ v‖ ≤
      (2 / |τ|) * (‖WithLp.toLp 2 (f, q)‖ + M₀ * ‖WithLp.toLp 2 (h, v)‖) +
        (2 / (β * |τ|)) * ‖WithLp.toLp 2 (h, v)‖ := by
    rw [hsplit]; exact (norm_add_le _ _).trans (add_le_add hlow_P hhigh_W)
  have h2 : (2 / |τ|) * (‖WithLp.toLp 2 (f, q)‖ + M₀ * ‖WithLp.toLp 2 (h, v)‖) +
        (2 / (β * |τ|)) * ‖WithLp.toLp 2 (h, v)‖ =
      (2 * M₀ + 2 / β) / |τ| * ‖WithLp.toLp 2 (h, v)‖ + (2 / |τ|) * ‖WithLp.toLp 2 (f, q)‖ := by
    rw [show 2 / (β * |τ|) = (2 / β) / |τ| by rw [div_div]]; ring
  have h3 : (2 * M₀ + 2 / β) / |τ| ≤ (2 * (1 + M₀) + 2 / β) / |τ| :=
    div_le_div_of_nonneg_right (by linarith) hτ_pos.le
  have h4 : 2 / |τ| ≤ (2 * (1 + M₀) + 2 / β) / |τ| :=
    div_le_div_of_nonneg_right (by linarith [show (0 : ℝ) ≤ 2 / β by positivity]) hτ_pos.le
  nlinarith [htri, h2, h3, h4, norm_nonneg (WithLp.toLp 2 (h, v)),
    norm_nonneg (WithLp.toLp 2 (f, q))]

end Papers.arxiv_2608_25226
