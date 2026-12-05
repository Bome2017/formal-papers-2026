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

public import PaperLib.Analysis.Semigroups.NonUniformStability
public import Papers.arxiv_2608_25226.StationaryResolvent
public import Papers.arxiv_2608_25226.WellPosedness

/-!
# Optimal High-Frequency Resolvent Upper Bound

This module formalizes the optimal high-frequency resolvent upper bound
`‖(i τ I - 𝒜_d)⁻¹‖ ≤ C |τ|` for the damped linearized periodic Whitham--Boussinesq generator `𝒜_d`
on `ℝ / (2πℤ)` with dispersion parameter `β > 0`, under standard Lean axioms.

## Main definitions and results

* `KβCb`, `inner_Kβ_Cb_eq`, `norm_KβCb_le`: bounded realization `K_β C_b = i T_β b² P_β^{1/2}` on
  `L²(𝕋)` and the estimate `‖K_β C_b v‖ ≤ C ‖P_β^{1/2} v‖`.
* `h_elimination_eq`: duality-based scalar elimination identity expressing `h` in terms of
  `𝒫_τ⁻¹ f`, the bounded extension of `𝒫_τ⁻¹ K_β` applied to `q`, and `𝒫_τ⁻¹ (K_β C_b v)`.
* `equipartition_eq`, `abs_norm_h_sub_norm_v_le`: energy equipartition identity
  `τ (‖h‖² - ‖v‖²) = Im ⟨h, f⟩ - Im ⟨v, q⟩` and the bound `|‖h‖ - ‖v‖| ≤ ‖(f, q)‖ / |τ|`.
* `exists_norm_le_mul_sub_dampedOp`, `linear_resolvent_upper_bound`: high-frequency a priori
  estimate `‖Z‖ ≤ C |τ| ‖(i τ I - 𝒜_d) Z‖` and optimal resolvent bound
  `i τ ∈ ρ(𝒜_d)` with `‖(i τ I - 𝒜_d)⁻¹‖ ≤ C |τ|` for `|τ| ≥ τ₀`.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_25226

open Complex Filter TauCeti TauCeti.Semigroups Topology
open scoped ContDiff InnerProductSpace TauCeti.CircleSobolev

/-! ### 1. Boundedness of `K_β C_b` on `L²(𝕋)` -/

/-- The bounded operator `K_β C_b = i T_β b² P_β^{1/2}` on `L²(𝕋)`, using the symbol identity
`κ_β(k) √(p_β(k)) = k p_β(k) = m_β(k)`. -/
def KβCb {β : ℝ} (hβ : 0 < β) (b : AddCircle (2 * Real.pi) → ℝ) :
    CircleSobolev 0 ℂ →L[ℂ] CircleSobolev 0 ℂ :=
  (Complex.I • Tβ hβ 0).comp ((mulOp (fun x ↦ b x ^ 2) 0).comp (PβSqrt0 hβ))

/-- Definitional expansion of `KβCb`. -/
theorem KβCb_def {β : ℝ} (hβ : 0 < β) (b : AddCircle (2 * Real.pi) → ℝ) :
    KβCb hβ b = (Complex.I • Tβ hβ 0).comp ((mulOp (fun x ↦ b x ^ 2) 0).comp (PβSqrt0 hβ)) := by
  rfl

/-- Evaluation of `KβCb`. -/
@[simp]
theorem KβCb_apply {β : ℝ} (hβ : 0 < β) (b : AddCircle (2 * Real.pi) → ℝ)
    (v : CircleSobolev 0 ℂ) :
    KβCb hβ b v = Complex.I • Tβ hβ 0 (mulOp (fun x ↦ b x ^ 2) 0 (PβSqrt0 hβ v)) := by
  rfl

private theorem coeff_KβCb {β : ℝ} (hβ : 0 < β) (b : AddCircle (2 * Real.pi) → ℝ)
    (v : CircleSobolev 0 ℂ) (k : ℤ) :
    (KβCb hβ b v).coeff k =
      (mSymbol β k : ℂ) * (mulOp (fun x ↦ b x ^ 2) 0 (PβSqrt0 hβ v)).coeff k := by
  rw [KβCb_apply, CircleSobolev.coeff_smul, Pi.smul_apply, coeff_Tβ, smul_eq_mul]
  calc
    Complex.I * ((-Complex.I) * (mSymbol β k : ℂ) *
        (mulOp (fun x ↦ b x ^ 2) 0 (PβSqrt0 hβ v)).coeff k)
      = (-(Complex.I * Complex.I)) * (mSymbol β k : ℂ) *
          (mulOp (fun x ↦ b x ^ 2) 0 (PβSqrt0 hβ v)).coeff k := by ring
    _ = (mSymbol β k : ℂ) * (mulOp (fun x ↦ b x ^ 2) 0 (PβSqrt0 hβ v)).coeff k := by
        rw [Complex.I_mul_I]; ring

/-- Duality identity `⟨K_β w, C_b v⟩_{L²} = ⟨w, K_β C_b v⟩_{L²}` for `w ∈ H¹(𝕋)` and
`v ∈ L²(𝕋)`. -/
theorem inner_Kβ_Cb_eq {β : ℝ} (hβ : 0 < β) (b : AddCircle (2 * Real.pi) → ℝ)
    (w : CircleSobolev 1 ℂ) (v : CircleSobolev 0 ℂ) :
    ⟪Kβ hβ (show (0 : ℝ) + 1 / 2 ≤ 1 by norm_num) w, Cb hβ b v⟫_ℂ =
      ⟪CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 by norm_num) w, KβCb hβ b v⟫_ℂ := by
  rw [CircleSobolev.inner_eq_tsum, CircleSobolev.inner_eq_tsum]
  refine tsum_congr fun k ↦ ?_
  simp only [mul_zero, CircleSobolev.weight_zero_left, Complex.ofReal_one, one_mul,
    coeff_Kβ, Cb_apply, coeff_PβSqrt0, CircleSobolev.coeff_inclusion, coeff_KβCb,
    RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  have hprod : (kappa β k : ℂ) * (√(pSymbol β k) : ℂ) = (mSymbol β k : ℂ) := by
    rw [← Complex.ofReal_mul, kappa_def, mul_assoc,
      Real.mul_self_sqrt (pSymbol_pos hβ k).le, mul_pSymbol_eq_mSymbol hβ k]
  calc
    (√(pSymbol β k) : ℂ) * (mulOp (fun x ↦ b x ^ 2) 0 (PβSqrt0 hβ v)).coeff k *
        ((kappa β k : ℂ) * starRingEnd ℂ (w.coeff k))
      = ((kappa β k : ℂ) * (√(pSymbol β k) : ℂ)) *
          (mulOp (fun x ↦ b x ^ 2) 0 (PβSqrt0 hβ v)).coeff k * starRingEnd ℂ (w.coeff k) := by
          ring
    _ = (mSymbol β k : ℂ) * (mulOp (fun x ↦ b x ^ 2) 0 (PβSqrt0 hβ v)).coeff k *
          starRingEnd ℂ (w.coeff k) := by rw [hprod]

/-- Boundedness estimate `‖K_β C_b v‖_{L²} ≤ C ‖P_β^{1/2} v‖_{L²}` for all `v ∈ L²(𝕋)`. -/
theorem norm_KβCb_le {β : ℝ} (hβ : 0 < β) (b : AddCircle (2 * Real.pi) → ℝ) :
    ∃ C > 0, ∀ v : CircleSobolev 0 ℂ, ‖KβCb hβ b v‖ ≤ C * ‖PβSqrt0 hβ v‖ := by
  set L : CircleSobolev 0 ℂ →L[ℂ] CircleSobolev 0 ℂ :=
    (Complex.I • Tβ hβ 0).comp (mulOp (fun x ↦ b x ^ 2) 0)
  refine ⟨‖L‖ + 1, by positivity, fun v ↦ ?_⟩
  have h1 : ‖KβCb hβ b v‖ ≤ ‖L‖ * ‖PβSqrt0 hβ v‖ := by
    simpa only [KβCb_def, ContinuousLinearMap.comp_apply, L] using L.le_opNorm (PβSqrt0 hβ v)
  nlinarith [norm_nonneg (PβSqrt0 hβ v)]

/-! ### 2. Duality-based scalar elimination identity for `h` -/

private theorem inner_Lβ_eq_inner_Kβ {β : ℝ} (hβ : 0 < β)
    (w : CircleSobolev 1 ℂ) (u : CircleSobolev (1 / 2) ℂ) :
    ⟪Lβ hβ (show (0 : ℝ) + 1 ≤ 1 by norm_num) w,
      CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 / 2 by norm_num) u⟫_ℂ =
      ⟪Kβ hβ (show (0 : ℝ) + 1 / 2 ≤ 1 by norm_num) w,
        Kβ hβ (show (0 : ℝ) + 1 / 2 ≤ 1 / 2 by norm_num) u⟫_ℂ := by
  rw [CircleSobolev.inner_eq_tsum, CircleSobolev.inner_eq_tsum]
  refine tsum_congr fun k ↦ ?_
  simp only [mul_zero, CircleSobolev.weight_zero_left, Complex.ofReal_one, one_mul,
    coeff_Lβ, coeff_Kβ, CircleSobolev.coeff_inclusion, RCLike.inner_apply, map_mul,
    Complex.conj_ofReal]
  have hsq : (kappa β k : ℂ) * (kappa β k : ℂ) = (ellSymbol β k : ℂ) := by
    rw [← Complex.ofReal_mul, ← sq, kappa_sq_eq hβ k]
  calc
    u.coeff k * ((ellSymbol β k : ℂ) * starRingEnd ℂ (w.coeff k))
      = u.coeff k * (((kappa β k : ℂ) * (kappa β k : ℂ)) * starRingEnd ℂ (w.coeff k)) := by
          rw [hsq]
    _ = (kappa β k : ℂ) * u.coeff k * ((kappa β k : ℂ) * starRingEnd ℂ (w.coeff k)) := by ring

private theorem inner_stationaryOp_adj' {β : ℝ} (hβ : 0 < β) {a : AddCircle (2 * Real.pi) → ℝ}
    (ha : ContDiff ℝ ∞ fun x : ℝ ↦ a x) (τ : ℝ) (u v : CircleSobolev 1 ℂ) :
    ⟪stationaryOp hβ a (-τ) u, CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 by norm_num) v⟫_ℂ =
      ⟪CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 by norm_num) u, stationaryOp hβ a τ v⟫_ℂ := by
  set ι := CircleSobolev.inclusion (E := ℂ) (show (0 : ℝ) ≤ 1 by norm_num)
  rw [stationaryOp_apply, stationaryOp_apply, inner_add_left, inner_sub_left, inner_add_right,
    inner_sub_right]
  have hL : ⟪Lβ hβ (show (0 : ℝ) + 1 ≤ 1 by norm_num) u, ι v⟫_ℂ =
      ⟪ι u, Lβ hβ (show (0 : ℝ) + 1 ≤ 1 by norm_num) v⟫_ℂ := by
    rw [CircleSobolev.inner_eq_tsum, CircleSobolev.inner_eq_tsum]
    refine tsum_congr fun k ↦ ?_
    simp only [mul_zero, CircleSobolev.weight_zero_left, Complex.ofReal_one, one_mul, coeff_Lβ,
      CircleSobolev.coeff_inclusion, RCLike.inner_apply, map_mul, Complex.conj_ofReal, ι]
    ring
  have hsq : ⟪(((-τ) ^ 2 : ℝ) : ℂ) • ι u, ι v⟫_ℂ = ⟪ι u, ((τ ^ 2 : ℝ) : ℂ) • ι v⟫_ℂ := by
    rw [neg_sq, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  have hM : ⟪(((-τ : ℝ) : ℂ) * Complex.I) • mulOp (fun x ↦ a x ^ 2) 0 (ι u), ι v⟫_ℂ =
      ⟪ι u, ((τ : ℂ) * Complex.I) • mulOp (fun x ↦ a x ^ 2) 0 (ι v)⟫_ℂ := by
    rw [inner_smul_left, inner_smul_right, inner_mulOp (ha.pow 2)]
    simp only [map_mul, Complex.conj_I, Complex.ofReal_neg, map_neg, Complex.conj_ofReal]
    ring
  rw [hL, hsq, hM]

private theorem inner_Kβ_symm_one {β : ℝ} (hβ : 0 < β)
    (w : CircleSobolev 1 ℂ) (v : CircleSobolev (1 / 2) ℂ) :
    ⟪CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 by norm_num) w,
      Kβ hβ (show (0 : ℝ) + 1 / 2 ≤ 1 / 2 by norm_num) v⟫_ℂ =
      ⟪Kβ hβ (show (0 : ℝ) + 1 / 2 ≤ 1 by norm_num) w,
        CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 / 2 by norm_num) v⟫_ℂ := by
  have hinc : CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 by norm_num) w =
      CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 / 2 by norm_num)
        (CircleSobolev.inclusion (show (1 / 2 : ℝ) ≤ 1 by norm_num) w) := by
    ext k; simp
  rw [hinc, ← inner_Kβ_symm hβ, Kβ_inclusion]

/-- Scalar elimination identity for the transformed resolvent system in `L²(𝕋)`: expressing `h`
via `𝒫_τ⁻¹ f`, the adjoint extension `E = (K_β 𝒫_{-τ}⁻¹)*` applied to `q`, and
`𝒫_τ⁻¹ (K_β C_b v)`. -/
theorem h_elimination_eq {β : ℝ} (hβ : 0 < β) {a b : AddCircle (2 * Real.pi) → ℝ}
    (ha : ContDiff ℝ ∞ fun x : ℝ ↦ a x) (τ : ℝ)
    (e e_neg : CircleSobolev 1 ℂ ≃L[ℂ] CircleSobolev 0 ℂ)
    (he : ∀ w, e w = stationaryOp hβ a τ w)
    (he_neg : ∀ w, e_neg w = stationaryOp hβ a (-τ) w)
    (h_half v_half : CircleSobolev (1 / 2) ℂ) (f q : CircleSobolev 0 ℂ)
    (hEq1 : ((τ : ℂ) * Complex.I) •
        CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 / 2 by norm_num) h_half +
        Complex.I • Kβ hβ (show (0 : ℝ) + 1 / 2 ≤ 1 / 2 by norm_num) v_half +
        mulOp (fun x ↦ a x ^ 2) 0
          (CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 / 2 by norm_num) h_half) = f)
    (hEq2 : ((τ : ℂ) * Complex.I) •
        CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 / 2 by norm_num) v_half +
        Complex.I • Kβ hβ (show (0 : ℝ) + 1 / 2 ≤ 1 / 2 by norm_num) h_half +
        Cb hβ b (CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 / 2 by norm_num) v_half) = q) :
    let ι := CircleSobolev.inclusion (E := ℂ) (show (0 : ℝ) ≤ 1 by norm_num)
    let E := ((Kβ hβ (show (0 : ℝ) + 1 / 2 ≤ 1 by norm_num)).comp
      e_neg.symm.toContinuousLinearMap).adjoint
    CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 / 2 by norm_num) h_half =
      ((τ : ℂ) * Complex.I) • ι (e.symm f) - Complex.I • E q +
        Complex.I • ι (e.symm (KβCb hβ b
          (CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 / 2 by norm_num) v_half))) := by
  intro ι E
  set h : CircleSobolev 0 ℂ := CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 / 2 by norm_num) h_half
  set v : CircleSobolev 0 ℂ := CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 / 2 by norm_num) v_half
  set S : CircleSobolev 0 ℂ →L[ℂ] CircleSobolev 0 ℂ :=
    (Kβ hβ (show (0 : ℝ) + 1 / 2 ≤ 1 by norm_num)).comp e_neg.symm.toContinuousLinearMap
  have h1_scaled : -((τ ^ 2 : ℝ) : ℂ) • h + ((τ : ℂ) * Complex.I) • mulOp (fun x ↦ a x ^ 2) 0 h =
      ((τ : ℂ) * Complex.I) • f + (τ : ℂ) • Kβ hβ (show (0 : ℝ) + 1 / 2 ≤ 1 / 2 by norm_num)
        v_half := by
    have hmul := congrArg (((τ : ℂ) * Complex.I) • ·) hEq1
    simp only [smul_add, smul_smul] at hmul
    have hc1 : (τ : ℂ) * Complex.I * ((τ : ℂ) * Complex.I) = -((τ ^ 2 : ℝ) : ℂ) := by
      push_cast
      calc
        (τ : ℂ) * Complex.I * ((τ : ℂ) * Complex.I)
          = (τ : ℂ) ^ 2 * (Complex.I * Complex.I) := by ring
        _ = -(τ : ℂ) ^ 2 := by rw [Complex.I_mul_I]; ring
    have hc2 : (τ : ℂ) * Complex.I * Complex.I = -(τ : ℂ) := by
      rw [mul_assoc, Complex.I_mul_I]; ring
    rw [hc1, hc2, neg_smul (τ : ℂ)] at hmul
    calc
      (-((τ ^ 2 : ℝ) : ℂ)) • h + ((τ : ℂ) * Complex.I) • mulOp (fun x ↦ a x ^ 2) 0 h
        = ((-((τ ^ 2 : ℝ) : ℂ)) • h + -((τ : ℂ) • Kβ hβ (show (0 : ℝ) + 1 / 2 ≤ 1 / 2 by norm_num)
            v_half) + ((τ : ℂ) * Complex.I) • mulOp (fun x ↦ a x ^ 2) 0 h) +
          (τ : ℂ) • Kβ hβ (show (0 : ℝ) + 1 / 2 ≤ 1 / 2 by norm_num) v_half := by abel
      _ = ((τ : ℂ) * Complex.I) • f +
          (τ : ℂ) • Kβ hβ (show (0 : ℝ) + 1 / 2 ≤ 1 / 2 by norm_num) v_half := by rw [hmul]
  have h2_scaled : Kβ hβ (show (0 : ℝ) + 1 / 2 ≤ 1 / 2 by norm_num) h_half + (τ : ℂ) • v =
      (-Complex.I) • q + Complex.I • Cb hβ b v := by
    have hmul := congrArg ((-Complex.I) • ·) hEq2
    simp only [smul_add, smul_smul] at hmul
    have hc1 : (-Complex.I) * ((τ : ℂ) * Complex.I) = (τ : ℂ) := by
      calc
        (-Complex.I) * ((τ : ℂ) * Complex.I) = (-(Complex.I * Complex.I)) * (τ : ℂ) := by ring
        _ = (τ : ℂ) := by rw [Complex.I_mul_I]; ring
    have hc2 : (-Complex.I) * Complex.I = 1 := by
      rw [neg_mul, Complex.I_mul_I, neg_neg]
    rw [hc1, hc2, one_smul, neg_smul] at hmul
    calc
      Kβ hβ (show (0 : ℝ) + 1 / 2 ≤ 1 / 2 by norm_num) h_half + (τ : ℂ) • v
        = ((τ : ℂ) • v + Kβ hβ (show (0 : ℝ) + 1 / 2 ≤ 1 / 2 by norm_num) h_half +
            -(Complex.I • Cb hβ b v)) + Complex.I • Cb hβ b v := by abel
      _ = (-Complex.I) • q + Complex.I • Cb hβ b v := by rw [hmul]
  refine ext_inner_left ℂ fun φ ↦ ?_
  set w : CircleSobolev 1 ℂ := e_neg.symm φ
  have hw_eq : stationaryOp hβ a (-τ) w = φ := by
    rw [← he_neg w]; exact e_neg.apply_symm_apply φ
  have hdual : ∀ g : CircleSobolev 0 ℂ, ⟪ι w, g⟫_ℂ = ⟪φ, ι (e.symm g)⟫_ℂ := fun g ↦ by
    have hg : stationaryOp hβ a τ (e.symm g) = g := by
      rw [← he]; exact e.apply_symm_apply g
    calc
      ⟪ι w, g⟫_ℂ = ⟪ι w, stationaryOp hβ a τ (e.symm g)⟫_ℂ := by rw [hg]
      _ = ⟪stationaryOp hβ a (-τ) w, ι (e.symm g)⟫_ℂ :=
          (inner_stationaryOp_adj' hβ ha τ w (e.symm g)).symm
      _ = ⟪φ, ι (e.symm g)⟫_ℂ := by rw [hw_eq]
  have hφ_h : ⟪φ, h⟫_ℂ =
      ⟪Kβ hβ (show (0 : ℝ) + 1 / 2 ≤ 1 by norm_num) w,
        Kβ hβ (show (0 : ℝ) + 1 / 2 ≤ 1 / 2 by norm_num) h_half⟫_ℂ +
      ⟪ι w, (-((τ ^ 2 : ℝ) : ℂ)) • h +
        ((τ : ℂ) * Complex.I) • mulOp (fun x ↦ a x ^ 2) 0 h⟫_ℂ := by
    rw [← hw_eq, stationaryOp_apply, inner_add_left, inner_sub_left,
      inner_Lβ_eq_inner_Kβ hβ w h_half, inner_add_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, inner_mulOp (ha.pow 2)]
    simp only [neg_sq, Complex.conj_ofReal, map_mul, Complex.ofReal_neg, map_neg, Complex.conj_I]
    ring
  have hstep1 : ⟪ι w, (-((τ ^ 2 : ℝ) : ℂ)) • h +
        ((τ : ℂ) * Complex.I) • mulOp (fun x ↦ a x ^ 2) 0 h⟫_ℂ =
      ⟪φ, ((τ : ℂ) * Complex.I) • ι (e.symm f)⟫_ℂ +
        ⟪Kβ hβ (show (0 : ℝ) + 1 / 2 ≤ 1 by norm_num) w, (τ : ℂ) • v⟫_ℂ := by
    rw [h1_scaled, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
      hdual f, inner_Kβ_symm_one hβ w v_half, inner_smul_right]
  have hstep2 : ⟪Kβ hβ (show (0 : ℝ) + 1 / 2 ≤ 1 by norm_num) w,
        Kβ hβ (show (0 : ℝ) + 1 / 2 ≤ 1 / 2 by norm_num) h_half⟫_ℂ +
      ⟪Kβ hβ (show (0 : ℝ) + 1 / 2 ≤ 1 by norm_num) w, (τ : ℂ) • v⟫_ℂ =
      ⟪φ, -(Complex.I • E q)⟫_ℂ + ⟪φ, Complex.I • ι (e.symm (KβCb hβ b v))⟫_ℂ := by
    rw [← inner_add_right, h2_scaled, inner_add_right]
    have hq : ⟪Kβ hβ (show (0 : ℝ) + 1 / 2 ≤ 1 by norm_num) w, (-Complex.I) • q⟫_ℂ =
        ⟪φ, -(Complex.I • E q)⟫_ℂ := by
      change ⟪S φ, (-Complex.I) • q⟫_ℂ = _
      rw [← ContinuousLinearMap.adjoint_inner_right, map_smul, neg_smul]
    have hcb : ⟪Kβ hβ (show (0 : ℝ) + 1 / 2 ≤ 1 by norm_num) w, Complex.I • Cb hβ b v⟫_ℂ =
        ⟪φ, Complex.I • ι (e.symm (KβCb hβ b v))⟫_ℂ := by
      rw [inner_smul_right, inner_Kβ_Cb_eq hβ b w v, hdual (KβCb hβ b v), inner_smul_right]
    rw [hq, hcb]
  rw [inner_neg_right] at hstep2
  rw [hφ_h, hstep1, inner_add_right, inner_sub_right]
  linear_combination hstep2

private theorem Kβ_ext_eq_adjoint {β : ℝ} (hβ : 0 < β) {a : AddCircle (2 * Real.pi) → ℝ}
    (ha : ContDiff ℝ ∞ fun x : ℝ ↦ a x) (τ : ℝ)
    (e e_neg : CircleSobolev 1 ℂ ≃L[ℂ] CircleSobolev 0 ℂ)
    (he : ∀ w, e w = stationaryOp hβ a τ w)
    (he_neg : ∀ w, e_neg w = stationaryOp hβ a (-τ) w)
    (E : CircleSobolev 0 ℂ →L[ℂ] CircleSobolev 0 ℂ)
    (hE : ∀ g : CircleSobolev (1 / 2) ℂ,
      E (CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 / 2 by norm_num) g) =
        CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 by norm_num)
          (e.symm (Kβ hβ (show (0 : ℝ) + 1 / 2 ≤ 1 / 2 by norm_num) g))) :
    E = ((Kβ hβ (show (0 : ℝ) + 1 / 2 ≤ 1 by norm_num)).comp
      e_neg.symm.toContinuousLinearMap).adjoint := by
  set S : CircleSobolev 0 ℂ →L[ℂ] CircleSobolev 0 ℂ :=
    (Kβ hβ (show (0 : ℝ) + 1 / 2 ≤ 1 by norm_num)).comp e_neg.symm.toContinuousLinearMap
  have hagree : ∀ g : CircleSobolev (1 / 2) ℂ,
      E (CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 / 2 by norm_num) g) =
        S.adjoint (CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 / 2 by norm_num) g) := by
    intro g
    rw [hE g]
    refine ext_inner_left ℂ fun φ ↦ ?_
    set u : CircleSobolev 1 ℂ := e_neg.symm φ
    set v : CircleSobolev 1 ℂ := e.symm (Kβ hβ (show (0 : ℝ) + 1 / 2 ≤ 1 / 2 by norm_num) g)
    have hu_eq : stationaryOp hβ a (-τ) u = φ := by
      rw [← he_neg u]; exact e_neg.apply_symm_apply φ
    have hv_eq : stationaryOp hβ a τ v = Kβ hβ (show (0 : ℝ) + 1 / 2 ≤ 1 / 2 by norm_num) g := by
      rw [← he v]; exact e.apply_symm_apply _
    calc
      ⟪φ, CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 by norm_num) v⟫_ℂ
        = ⟪stationaryOp hβ a (-τ) u,
            CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 by norm_num) v⟫_ℂ := by rw [hu_eq]
      _ = ⟪CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 by norm_num) u,
            stationaryOp hβ a τ v⟫_ℂ := inner_stationaryOp_adj' hβ ha τ u v
      _ = ⟪CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 by norm_num) u,
            Kβ hβ (show (0 : ℝ) + 1 / 2 ≤ 1 / 2 by norm_num) g⟫_ℂ := by rw [hv_eq]
      _ = ⟪Kβ hβ (show (0 : ℝ) + 1 / 2 ≤ 1 by norm_num) u,
            CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 / 2 by norm_num) g⟫_ℂ :=
          inner_Kβ_symm_one hβ u g
      _ = ⟪φ, S.adjoint (CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 / 2 by norm_num) g)⟫_ℂ :=
          (ContinuousLinearMap.adjoint_inner_right S φ _).symm
  ext q k
  have hlim : Tendsto (fun F : Finset ℤ ↦ ∑ j ∈ F, CircleSobolev.single (s := 0) j (q.coeff j))
      atTop (𝓝 q) := CircleSobolev.hasSum_single q
  have hE_lim : Tendsto (fun F : Finset ℤ ↦
      E (∑ j ∈ F, CircleSobolev.single (s := 0) j (q.coeff j))) atTop (𝓝 (E q)) :=
    (E.continuous.tendsto q).comp hlim
  have hS_lim : Tendsto (fun F : Finset ℤ ↦
      S.adjoint (∑ j ∈ F, CircleSobolev.single (s := 0) j (q.coeff j))) atTop (𝓝 (S.adjoint q)) :=
    (S.adjoint.continuous.tendsto q).comp hlim
  have heq_fn : (fun F : Finset ℤ ↦ E (∑ j ∈ F, CircleSobolev.single (s := 0) j (q.coeff j))) =
      fun F : Finset ℤ ↦ S.adjoint (∑ j ∈ F, CircleSobolev.single (s := 0) j (q.coeff j)) := by
    funext F
    have hsum : (∑ j ∈ F, CircleSobolev.single (s := 0) j (q.coeff j)) =
        CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 / 2 by norm_num)
          (∑ j ∈ F, CircleSobolev.single (s := 1 / 2) j (q.coeff j)) := by
      ext n
      simp [map_sum, CircleSobolev.coeff_single]
    rw [hsum, hagree]
  rw [heq_fn] at hE_lim
  exact congrArg (fun c : CircleSobolev 0 ℂ ↦ c.coeff k) (tendsto_nhds_unique hE_lim hS_lim)

/-! ### 3. Energy equipartition estimate -/

/-- Equipartition identity `τ (‖h‖² - ‖v‖²) = Im ⟨h, f⟩ - Im ⟨v, q⟩` for solutions of the
transformed `L² × L²` resolvent system. -/
theorem equipartition_eq {β : ℝ} (hβ : 0 < β) {a b : AddCircle (2 * Real.pi) → ℝ}
    (ha : ContDiff ℝ ∞ fun x : ℝ ↦ a x) (hb : ContDiff ℝ ∞ fun x : ℝ ↦ b x)
    (τ : ℝ) (h_half v_half : CircleSobolev (1 / 2) ℂ) (f q : CircleSobolev 0 ℂ)
    (hEq1 : ((τ : ℂ) * Complex.I) •
        CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 / 2 by norm_num) h_half +
        Complex.I • Kβ hβ (show (0 : ℝ) + 1 / 2 ≤ 1 / 2 by norm_num) v_half +
        mulOp (fun x ↦ a x ^ 2) 0
          (CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 / 2 by norm_num) h_half) = f)
    (hEq2 : ((τ : ℂ) * Complex.I) •
        CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 / 2 by norm_num) v_half +
        Complex.I • Kβ hβ (show (0 : ℝ) + 1 / 2 ≤ 1 / 2 by norm_num) h_half +
        Cb hβ b (CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 / 2 by norm_num) v_half) = q) :
    let h := CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 / 2 by norm_num) h_half
    let v := CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 / 2 by norm_num) v_half
    τ * (‖h‖ ^ 2 - ‖v‖ ^ 2) = (⟪h, f⟫_ℂ).im - (⟪v, q⟫_ℂ).im := by
  intro h v
  have him_a : (⟪h, mulOp (fun x ↦ a x ^ 2) 0 h⟫_ℂ).im = 0 := by
    rw [mulOp_def]; exact CircleSobolev.im_inner_mulFourierSeries_eq_zero (ha.pow 2) h
  have him_b : (⟪v, Cb hβ b v⟫_ℂ).im = 0 := im_inner_Cb_eq_zero hβ hb v
  have hre_K : (⟪h, Kβ hβ (show (0 : ℝ) + 1 / 2 ≤ 1 / 2 by norm_num) v_half⟫_ℂ).re =
      (⟪v, Kβ hβ (show (0 : ℝ) + 1 / 2 ≤ 1 / 2 by norm_num) h_half⟫_ℂ).re := by
    have hsymm : ⟪v, Kβ hβ (show (0 : ℝ) + 1 / 2 ≤ 1 / 2 by norm_num) h_half⟫_ℂ =
        starRingEnd ℂ ⟪h, Kβ hβ (show (0 : ℝ) + 1 / 2 ≤ 1 / 2 by norm_num) v_half⟫_ℂ := by
      rw [← inner_Kβ_symm hβ v_half h_half, inner_conj_symm]
    rw [hsymm, Complex.conj_re]
  have him1 : (⟪h, f⟫_ℂ).im = τ * ‖h‖ ^ 2 +
      (⟪h, Kβ hβ (show (0 : ℝ) + 1 / 2 ≤ 1 / 2 by norm_num) v_half⟫_ℂ).re := by
    rw [← hEq1, inner_add_right, inner_add_right, Complex.add_im, Complex.add_im, him_a, add_zero,
      inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
    change (((τ : ℂ) * Complex.I) * ((‖h‖ : ℂ) ^ 2)).im +
      (Complex.I * ⟪h, Kβ hβ (show (0 : ℝ) + 1 / 2 ≤ 1 / 2 by norm_num) v_half⟫_ℂ).im = _
    simp only [← Complex.ofReal_pow, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have him2 : (⟪v, q⟫_ℂ).im = τ * ‖v‖ ^ 2 +
      (⟪v, Kβ hβ (show (0 : ℝ) + 1 / 2 ≤ 1 / 2 by norm_num) h_half⟫_ℂ).re := by
    rw [← hEq2, inner_add_right, inner_add_right, Complex.add_im, Complex.add_im, him_b, add_zero,
      inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
    change (((τ : ℂ) * Complex.I) * ((‖v‖ : ℂ) ^ 2)).im +
      (Complex.I * ⟪v, Kβ hβ (show (0 : ℝ) + 1 / 2 ≤ 1 / 2 by norm_num) h_half⟫_ℂ).im = _
    simp only [← Complex.ofReal_pow, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [him1, him2, hre_K]
  ring

private theorem norm_fst_le_toLp_two {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (x : E) (y : F) : ‖x‖ ≤ ‖WithLp.toLp 2 (x, y)‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [WithLp.prod_norm_sq_eq_of_L2]
  dsimp only [WithLp.toLp_fst, WithLp.toLp_snd]
  linarith [sq_nonneg ‖y‖]

private theorem norm_snd_le_toLp_two {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (x : E) (y : F) : ‖y‖ ≤ ‖WithLp.toLp 2 (x, y)‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [WithLp.prod_norm_sq_eq_of_L2]
  dsimp only [WithLp.toLp_fst, WithLp.toLp_snd]
  linarith [sq_nonneg ‖x‖]

private theorem norm_toLp_two_le_add {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (x : E) (y : F) : ‖WithLp.toLp 2 (x, y)‖ ≤ ‖x‖ + ‖y‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [WithLp.prod_norm_sq_eq_of_L2]
  dsimp only [WithLp.toLp_fst, WithLp.toLp_snd]
  nlinarith [norm_nonneg x, norm_nonneg y]

/-- Equipartition norm bound `|‖h‖ - ‖v‖| ≤ ‖(f, q)‖ / |τ|` for `τ ≠ 0`. -/
theorem abs_norm_h_sub_norm_v_le {β : ℝ} (hβ : 0 < β) {a b : AddCircle (2 * Real.pi) → ℝ}
    (ha : ContDiff ℝ ∞ fun x : ℝ ↦ a x) (hb : ContDiff ℝ ∞ fun x : ℝ ↦ b x)
    {τ : ℝ} (hτ : τ ≠ 0) (h_half v_half : CircleSobolev (1 / 2) ℂ) (f q : CircleSobolev 0 ℂ)
    (hEq1 : ((τ : ℂ) * Complex.I) •
        CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 / 2 by norm_num) h_half +
        Complex.I • Kβ hβ (show (0 : ℝ) + 1 / 2 ≤ 1 / 2 by norm_num) v_half +
        mulOp (fun x ↦ a x ^ 2) 0
          (CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 / 2 by norm_num) h_half) = f)
    (hEq2 : ((τ : ℂ) * Complex.I) •
        CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 / 2 by norm_num) v_half +
        Complex.I • Kβ hβ (show (0 : ℝ) + 1 / 2 ≤ 1 / 2 by norm_num) h_half +
        Cb hβ b (CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 / 2 by norm_num) v_half) = q) :
    let h := CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 / 2 by norm_num) h_half
    let v := CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 / 2 by norm_num) v_half
    |‖h‖ - ‖v‖| ≤ ‖WithLp.toLp 2 (f, q)‖ / |τ| := by
  intro h v
  have hτ_pos : 0 < |τ| := abs_pos.mpr hτ
  by_cases hsum : ‖h‖ + ‖v‖ = 0
  · have hh0 : ‖h‖ = 0 := by linarith [norm_nonneg h, norm_nonneg v]
    have hv0 : ‖v‖ = 0 := by linarith [norm_nonneg h, norm_nonneg v]
    rw [hh0, hv0, sub_self, abs_zero]
    positivity
  · have hsum_pos : 0 < ‖h‖ + ‖v‖ := lt_of_le_of_ne (by positivity) (Ne.symm hsum)
    have heq := equipartition_eq hβ ha hb τ h_half v_half f q hEq1 hEq2
    have hprod : |τ| * |‖h‖ - ‖v‖| * (‖h‖ + ‖v‖) ≤ ‖WithLp.toLp 2 (f, q)‖ * (‖h‖ + ‖v‖) := by
      have hfac : |τ| * |‖h‖ - ‖v‖| * (‖h‖ + ‖v‖) = |τ * (‖h‖ ^ 2 - ‖v‖ ^ 2)| := by
        rw [abs_mul, show ‖h‖ ^ 2 - ‖v‖ ^ 2 = (‖h‖ - ‖v‖) * (‖h‖ + ‖v‖) by ring, abs_mul,
          abs_of_nonneg (by positivity : 0 ≤ ‖h‖ + ‖v‖), mul_assoc]
      rw [hfac, heq]
      have h1 : |(⟪h, f⟫_ℂ).im - (⟪v, q⟫_ℂ).im| ≤ |(⟪h, f⟫_ℂ).im| + |(⟪v, q⟫_ℂ).im| :=
        abs_sub _ _
      have h2 : |(⟪h, f⟫_ℂ).im| ≤ ‖h‖ * ‖f‖ :=
        (Complex.abs_im_le_norm _).trans (norm_inner_le_norm h f)
      have h3 : |(⟪v, q⟫_ℂ).im| ≤ ‖v‖ * ‖q‖ :=
        (Complex.abs_im_le_norm _).trans (norm_inner_le_norm v q)
      have hfG : ‖f‖ ≤ ‖WithLp.toLp 2 (f, q)‖ := norm_fst_le_toLp_two f q
      have hqG : ‖q‖ ≤ ‖WithLp.toLp 2 (f, q)‖ := norm_snd_le_toLp_two f q
      nlinarith [norm_nonneg h, norm_nonneg v]
    have hcancel : |τ| * |‖h‖ - ‖v‖| ≤ ‖WithLp.toLp 2 (f, q)‖ :=
      le_of_mul_le_mul_right hprod hsum_pos
    rw [le_div_iff₀ hτ_pos]
    linarith

/-! ### 4. Main high-frequency resolvent upper bound -/

/-- High-frequency a priori estimate `‖Z‖_ℋ ≤ C |τ| ‖(i τ I - 𝒜_d) Z‖_ℋ` for `Z ∈ D(𝒜_d)` and
`|τ| ≥ τ₀`. -/
theorem exists_norm_le_mul_sub_dampedOp {β : ℝ} (hβ : 0 < β)
    {a b : AddCircle (2 * Real.pi) → ℝ}
    (ha : ContDiff ℝ ∞ fun x : ℝ ↦ a x) (hane : ∃ x, a x ≠ 0)
    (hb : ContDiff ℝ ∞ fun x : ℝ ↦ b x) :
    ∃ C > 0, ∃ τ₀ > 0, ∀ τ : ℝ, τ₀ ≤ |τ| → ∀ Z : (dampedOp hβ a b).domain,
      ‖(Z : EnergySpace β hβ)‖ ≤
        C * |τ| * ‖((τ : ℂ) * Complex.I) • (Z : EnergySpace β hβ) - dampedOp hβ a b Z‖ := by
  obtain ⟨C_K, hC_K, hK_bound⟩ := norm_KβCb_le hβ b
  obtain ⟨C_S, hC_S, τ_S, _, hStat⟩ := exists_stationaryOpEquiv_and_Kβ_ext hβ ha hane
  obtain ⟨C_P, hC_P, τ_P, _, hP_bound⟩ := norm_PβSqrt0_v_le hβ (a := a) (b := b)
  set C₁ : ℝ := 2 * C_S + C_S * C_K * C_P
  set C₂ : ℝ := C_S * C_K * C_P
  set C_final : ℝ := 2 * (2 * C₁ + 1)
  set τ₀ : ℝ := max 1 (max τ_S (max τ_P (4 * C₂)))
  have hτ₀_pos : 0 < τ₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C_final, by positivity, τ₀, hτ₀_pos, fun τ hτ Z ↦ ?_⟩
  have hτ_one : 1 ≤ |τ| := (le_max_left _ _).trans hτ
  have hτ_pos : 0 < |τ| := lt_of_lt_of_le zero_lt_one hτ_one
  have hτ_ne : τ ≠ 0 := abs_pos.mp hτ_pos
  have hτ_S : τ_S ≤ |τ| := ((le_max_left _ _).trans (le_max_right _ _)).trans hτ
  have hneg_S : τ_S ≤ |-τ| := by rwa [abs_neg]
  have hτ_P : τ_P ≤ |τ| :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hτ
  have hτ_abs : 4 * C₂ ≤ |τ| :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hτ
  set F : EnergySpace β hβ := ((τ : ℂ) * Complex.I) • (Z : EnergySpace β hβ) - dampedOp hβ a b Z
  set h : CircleSobolev 0 ℂ := (Z : EnergySpace β hβ).h
  set v : CircleSobolev 0 ℂ :=
    CircleSobolev.inclusion (show (0 : ℝ) ≤ -1 / 2 + 1 / 2 by norm_num)
      (PβSqrt hβ (-1 / 2) (Z : EnergySpace β hβ).u)
  set f : CircleSobolev 0 ℂ := F.h
  set q : CircleSobolev 0 ℂ :=
    CircleSobolev.inclusion (show (0 : ℝ) ≤ -1 / 2 + 1 / 2 by norm_num)
      (PβSqrt hβ (-1 / 2) F.u)
  set W : ControlSpace := WithLp.toLp 2 (h, v)
  set G : ControlSpace := WithLp.toLp 2 (f, q)
  have hW_norm : ‖W‖ = ‖(Z : EnergySpace β hβ)‖ := by
    have hmap := (toL2Prod hβ).norm_map (Z : EnergySpace β hβ)
    simpa only [toL2Prod_apply, W, h, v] using hmap
  have hG_norm : ‖G‖ = ‖F‖ := by
    have hmap := (toL2Prod hβ).norm_map F
    simpa only [toL2Prod_apply, G, f, q] using hmap
  obtain ⟨h_half, v_half, hh_eq, hv_eq, hEq1, hEq2⟩ :=
    transformed_resolvent_system hβ ha hb τ Z F rfl
  rw [← hh_eq] at hEq1
  rw [← hv_eq] at hEq2
  obtain ⟨e, E_ext, he, he_norm, hE_ext, _, hE_norm⟩ := hStat τ hτ_S
  obtain ⟨e_neg, _, he_neg, _, _, _, _⟩ := hStat (-τ) hneg_S
  set ι := CircleSobolev.inclusion (E := ℂ) (show (0 : ℝ) ≤ 1 by norm_num)
  set E : CircleSobolev 0 ℂ →L[ℂ] CircleSobolev 0 ℂ :=
    ((Kβ hβ (show (0 : ℝ) + 1 / 2 ≤ 1 by norm_num)).comp e_neg.symm.toContinuousLinearMap).adjoint
  have hE_eq : E_ext = E := Kβ_ext_eq_adjoint hβ ha τ e e_neg he he_neg E_ext hE_ext
  rw [hE_eq] at hE_norm
  have hh_elim : h = ((τ : ℂ) * Complex.I) • ι (e.symm f) - Complex.I • E q +
      Complex.I • ι (e.symm (KβCb hβ b v)) := by
    have helim := h_elimination_eq hβ ha τ e e_neg he he_neg h_half v_half f q hEq1 hEq2
    simpa only [hh_eq, hv_eq] using helim
  have he_apply : ∀ g : CircleSobolev 0 ℂ, ‖ι (e.symm g)‖ ≤ C_S * ‖g‖ := fun g ↦ by
    have h1 := (ι.comp e.symm.toContinuousLinearMap).le_opNorm g
    exact h1.trans (mul_le_mul_of_nonneg_right he_norm (norm_nonneg g))
  have ht1 : ‖((τ : ℂ) * Complex.I) • ι (e.symm f)‖ ≤ C_S * |τ| * ‖G‖ := by
    rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    have hfG : ‖f‖ ≤ ‖G‖ := norm_fst_le_toLp_two f q
    calc
      |τ| * ‖ι (e.symm f)‖ ≤ |τ| * (C_S * ‖f‖) :=
        mul_le_mul_of_nonneg_left (he_apply f) hτ_pos.le
      _ ≤ |τ| * (C_S * ‖G‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfG hC_S.le) hτ_pos.le
      _ = C_S * |τ| * ‖G‖ := by ring
  have ht2 : ‖Complex.I • E q‖ ≤ C_S * |τ| * ‖G‖ := by
    rw [norm_smul, Complex.norm_I, one_mul]
    have hqG : ‖q‖ ≤ ‖G‖ := norm_snd_le_toLp_two f q
    calc
      ‖E q‖ ≤ C_S * |τ| * ‖q‖ :=
        (E.le_opNorm q).trans (mul_le_mul_of_nonneg_right hE_norm (norm_nonneg q))
      _ ≤ C_S * |τ| * ‖G‖ := mul_le_mul_of_nonneg_left hqG (by positivity)
  have ht3 : ‖Complex.I • ι (e.symm (KβCb hβ b v))‖ ≤ C_S * C_K * ‖PβSqrt0 hβ v‖ := by
    rw [norm_smul, Complex.norm_I, one_mul]
    calc
      ‖ι (e.symm (KβCb hβ b v))‖ ≤ C_S * ‖KβCb hβ b v‖ := he_apply _
      _ ≤ C_S * (C_K * ‖PβSqrt0 hβ v‖) :=
          mul_le_mul_of_nonneg_left (hK_bound v) hC_S.le
      _ = C_S * C_K * ‖PβSqrt0 hβ v‖ := by ring
  have hh_pre : ‖h‖ ≤ 2 * C_S * |τ| * ‖G‖ + C_S * C_K * ‖PβSqrt0 hβ v‖ := by
    have htri1 : ‖h‖ ≤ ‖((τ : ℂ) * Complex.I) • ι (e.symm f) - Complex.I • E q‖ +
        ‖Complex.I • ι (e.symm (KβCb hβ b v))‖ := by
      rw [hh_elim]; exact norm_add_le _ _
    have htri2 : ‖((τ : ℂ) * Complex.I) • ι (e.symm f) - Complex.I • E q‖ ≤
        ‖((τ : ℂ) * Complex.I) • ι (e.symm f)‖ + ‖Complex.I • E q‖ := norm_sub_le _ _
    linarith
  have hPv : ‖PβSqrt0 hβ v‖ ≤ (C_P / |τ|) * (‖W‖ + ‖G‖) := by
    have hP := hP_bound τ hτ_P h_half v_half f q hEq1 hEq2
    simpa only [hh_eq, hv_eq, W, G] using hP
  have hinv_le : 1 / |τ| ≤ |τ| := by
    rw [div_le_iff₀ hτ_pos]
    nlinarith [hτ_one]
  have hh_bound : ‖h‖ ≤ C₁ * |τ| * ‖G‖ + (C₂ / |τ|) * ‖W‖ := by
    have h1 : C_S * C_K * ‖PβSqrt0 hβ v‖ ≤ (C₂ / |τ|) * ‖W‖ + (C₂ / |τ|) * ‖G‖ := by
      have hmul := mul_le_mul_of_nonneg_left hPv (mul_nonneg hC_S.le hC_K.le)
      have hrw : C_S * C_K * ((C_P / |τ|) * (‖W‖ + ‖G‖)) =
          (C₂ / |τ|) * ‖W‖ + (C₂ / |τ|) * ‖G‖ := by
        dsimp only [C₂]; ring
      linarith
    have h2 : (C₂ / |τ|) * ‖G‖ ≤ C₂ * |τ| * ‖G‖ := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hinv_le (by positivity)) (norm_nonneg G)
    have hC1 : C₁ * |τ| * ‖G‖ = 2 * C_S * |τ| * ‖G‖ + C₂ * |τ| * ‖G‖ := by
      dsimp only [C₁, C₂]; ring
    linarith
  have hequip : |‖h‖ - ‖v‖| ≤ ‖G‖ / |τ| := by
    have heq := abs_norm_h_sub_norm_v_le hβ ha hb hτ_ne h_half v_half f q hEq1 hEq2
    simpa only [hh_eq, hv_eq, G] using heq
  have hv_le : ‖v‖ ≤ ‖h‖ + ‖G‖ / |τ| := by
    have h1 := (abs_le.1 hequip).1
    linarith
  have hW_le : ‖W‖ ≤ 2 * ‖h‖ + |τ| * ‖G‖ := by
    have h1 : ‖W‖ ≤ ‖h‖ + ‖v‖ := norm_toLp_two_le_add h v
    have h2 : ‖G‖ / |τ| ≤ |τ| * ‖G‖ := by
      rw [div_eq_mul_one_div, mul_comm ‖G‖]
      exact mul_le_mul_of_nonneg_right hinv_le (norm_nonneg G)
    linarith
  have habsorb : 2 * (C₂ / |τ|) ≤ 1 / 2 := by
    have h1 : 2 * (C₂ / |τ|) = (2 * C₂) / |τ| := by ring
    rw [h1, div_le_iff₀ hτ_pos]
    linarith [hτ_abs]
  have hW_final : ‖W‖ ≤ C_final * |τ| * ‖G‖ := by
    have h1 : ‖W‖ ≤ (2 * C₁ + 1) * |τ| * ‖G‖ + (2 * (C₂ / |τ|)) * ‖W‖ := by
      calc
        ‖W‖ ≤ 2 * ‖h‖ + |τ| * ‖G‖ := hW_le
        _ ≤ 2 * (C₁ * |τ| * ‖G‖ + (C₂ / |τ|) * ‖W‖) + |τ| * ‖G‖ := by linarith [hh_bound]
        _ = (2 * C₁ + 1) * |τ| * ‖G‖ + (2 * (C₂ / |τ|)) * ‖W‖ := by ring
    have h2 : (2 * (C₂ / |τ|)) * ‖W‖ ≤ (1 / 2) * ‖W‖ :=
      mul_le_mul_of_nonneg_right habsorb (norm_nonneg W)
    have hCf : C_final * |τ| * ‖G‖ = 2 * ((2 * C₁ + 1) * |τ| * ‖G‖) := by
      dsimp only [C_final]; ring
    linarith
  rwa [hW_norm, hG_norm] at hW_final

/-- Optimal high-frequency resolvent upper bound: there exist `C > 0` and `τ₀ > 0` such that
`i τ ∈ ρ(𝒜_d)` and `‖(i τ I - 𝒜_d)⁻¹‖ ≤ C |τ|` for all `|τ| ≥ τ₀`. -/
theorem linear_resolvent_upper_bound {β : ℝ} (hβ : 0 < β)
    {a b : AddCircle (2 * Real.pi) → ℝ}
    (ha : ContDiff ℝ ∞ fun x : ℝ ↦ a x) (hane : ∃ x, a x ≠ 0)
    (hb : ContDiff ℝ ∞ fun x : ℝ ↦ b x) :
    ∃ C > 0, ∃ τ₀ > 0, ∀ τ : ℝ, τ₀ ≤ |τ| →
      ((τ : ℂ) * Complex.I) ∈ (dampedOp hβ a b).resolventSet ∧
        ‖(dampedOp hβ a b).resolvent ((τ : ℂ) * Complex.I)‖ ≤ C * |τ| := by
  obtain ⟨C, hC, τ₀, hτ₀, hlb⟩ := exists_norm_le_mul_sub_dampedOp hβ ha hane hb
  refine ⟨C, hC, τ₀, hτ₀, fun τ hτ ↦ ?_⟩
  have hK : 0 < C * |τ| := mul_pos hC (lt_of_lt_of_le hτ₀ hτ)
  have hlb_τ := hlb τ hτ
  rw [← dampedSemigroup_complexGenerator hβ ha hb] at hlb_τ ⊢
  exact StronglyContinuousSemigroup.mem_resolventSet_and_norm_resolvent_le_of_imag_lower_bound
    (S := (dampedSemigroup hβ ha hb).toStronglyContinuousSemigroup)
    (dampedSemigroup_isComplexLinear hβ ha hb)
    (dampedSemigroup_hasGrowthBound_zero_one hβ ha hb) τ hK hlb_τ

end Papers.arxiv_2608_25226
