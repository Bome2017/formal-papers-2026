module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nangao Zhang, "Stability threshold of the
   Poiseuille flow in 2D Navier-Stokes Boussinesq equations", arXiv:2610.07598,
   https://arxiv.org/abs/2610.07598. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2610.07598/README.md.
-/

public import Papers.arxiv_2610_07598.EllipticBounds
public import Papers.arxiv_2610_07598.DiscreteHarmonic

import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Hypocoercive Mode Energy Coercivity, Upper Bounds, and `ℓ¹` Series Infrastructure

Single-mode coercivity lower bounds, dissipation domination of `modeOmegaEnergy` and
`modeThetaEnergy`, `\eqref{4.45}` and `\eqref{4.64}`, `pSeriesConst`, `ExpModeBound`,
`ExpL1Bound`, and `ℓ¹` / Hölder interpolation infrastructure for Nangao Zhang, *Stability threshold
of the Poiseuille flow in 2D Navier-Stokes Boussinesq equations* (`arXiv:2610.07598`,
`arXiv:2610.07598v1`), under standard Lean axioms.

## Source correspondence

Corresponds to `arXiv:2610.07598v1`, Section 2 (`\eqref{2.6}`–`\eqref{2.13}`) and Section 4
(`\eqref{4.45}`, `\eqref{4.64}`).
-/

public section

namespace Papers.arxiv_2610_07598

open MeasureTheory Set Filter Complex

/-! ### 1. Cross-Term Bounds, Single-Mode Coercivity, and Dissipation Bounds -/

private theorem abs_yInnerRe_I_mul_y_mul_dyFun_le {D : VerticalDomain} {k : ℤ} {g : ℝ → ℂ}
    (hgy : MemLp (fun y : ℝ ↦ (y : ℂ) * g y) 2 D.measure) (hdy : MemLp (dyFun g) 2 D.measure) :
    |yInnerRe D (fun y : ℝ ↦ Complex.I * (k : ℂ) * (y : ℂ) * g y) (dyFun g)| ≤
      |(k : ℝ)| * yNorm D (fun y : ℝ ↦ (y : ℂ) * g y) * yNorm D (dyFun g) := by
  have hfn : (fun y : ℝ ↦ Complex.I * (k : ℂ) * (y : ℂ) * g y) =
      fun y : ℝ ↦ (Complex.I * (k : ℂ)) * ((y : ℂ) * g y) := by ext y; ring
  have hnorm : yNorm D (fun y : ℝ ↦ Complex.I * (k : ℂ) * (y : ℂ) * g y) =
      |(k : ℝ)| * yNorm D (fun y : ℝ ↦ (y : ℂ) * g y) := by
    rw [yNorm_def, yNorm_def, yNormSq_def, yNormSq_def, show (fun y : ℝ ↦
        ‖Complex.I * (k : ℂ) * (y : ℂ) * g y‖ ^ 2) =
      fun y : ℝ ↦ |(k : ℝ)| ^ 2 * ‖(y : ℂ) * g y‖ ^ 2 from funext fun y ↦ by
        rw [show Complex.I * (k : ℂ) * (y : ℂ) * g y =
          (Complex.I * (k : ℂ)) * ((y : ℂ) * g y) by ring, norm_mul, norm_mul, Complex.norm_I,
          one_mul, Complex.norm_intCast, mul_pow],
      integral_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg _)]
  exact hnorm ▸ abs_yInnerRe_le_yNorm_mul_yNorm (hfn ▸ hgy.const_mul _) hdy

private theorem rpow_sq_eq {x p : ℝ} (hx : 0 ≤ x) : (x ^ p) ^ 2 = x ^ (2 * p) := by
  rw [← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul hx, mul_comm]

private theorem cross_term_scaled_le {D : VerticalDomain} {μ : ℝ} {k : ℤ} {g : ℝ → ℂ}
    (c₁ c₂ c : ℝ) (hc₁ : 0 < c₁) (hc : c ^ 2 ≤ 4 * c₁ * c₂) (hμ : 0 < μ) (hk : k ≠ 0)
    (hgy : MemLp (fun y : ℝ ↦ (y : ℂ) * g y) 2 D.measure) (hdy : MemLp (dyFun g) 2 D.measure) :
    |c * |(k : ℝ)|⁻¹ * yInnerRe D (fun y ↦ Complex.I * (k : ℂ) * (y : ℂ) * g y) (dyFun g)| ≤
      c₁ * μ ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) * yNormSq D (dyFun g) +
        c₂ * μ ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) *
          yNormSq D (fun y : ℝ ↦ (y : ℂ) * g y) := by
  have hk_pos : 0 < |(k : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk)
  set a := μ ^ (1 / 4 : ℝ) * |(k : ℝ)| ^ (-(1 / 4 : ℝ)) * yNorm D (dyFun g)
  set b := μ ^ (-(1 / 4 : ℝ)) * |(k : ℝ)| ^ (1 / 4 : ℝ) * yNorm D (fun y : ℝ ↦ (y : ℂ) * g y)
  have h1 : μ ^ (1 / 4 : ℝ) * μ ^ (-(1 / 4 : ℝ)) = 1 := by rw [← Real.rpow_add hμ]; norm_num
  have h2 : |(k : ℝ)| ^ (-(1 / 4 : ℝ)) * |(k : ℝ)| ^ (1 / 4 : ℝ) = 1 := by
    rw [← Real.rpow_add hk_pos]; norm_num
  have hab : a * b = yNorm D (dyFun g) * yNorm D (fun y : ℝ ↦ (y : ℂ) * g y) := by
    dsimp [a, b]
    calc _ = (μ ^ (1 / 4 : ℝ) * μ ^ (-(1 / 4 : ℝ))) *
          (|(k : ℝ)| ^ (-(1 / 4 : ℝ)) * |(k : ℝ)| ^ (1 / 4 : ℝ)) *
          (yNorm D (dyFun g) * yNorm D (fun y : ℝ ↦ (y : ℂ) * g y)) := by ring
      _ = _ := by rw [h1, h2, one_mul, one_mul]
  have ha2 : a ^ 2 = μ ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) * yNormSq D (dyFun g) := by
    dsimp [a]; rw [mul_pow, mul_pow, rpow_sq_eq hμ.le, rpow_sq_eq hk_pos.le, sq_yNorm]; norm_num
  have hb2 : b ^ 2 = μ ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) *
      yNormSq D (fun y : ℝ ↦ (y : ℂ) * g y) := by
    dsimp [b]; rw [mul_pow, mul_pow, rpow_sq_eq hμ.le, rpow_sq_eq hk_pos.le, sq_yNorm]; norm_num
  have hyoung : |c| * (a * b) ≤ c₁ * a ^ 2 + c₂ * b ^ 2 := by
    have : |c| ^ 2 * b ^ 2 ≤ 4 * c₁ * c₂ * b ^ 2 :=
      (sq_abs c).symm ▸ mul_le_mul_of_nonneg_right hc (sq_nonneg b)
    nlinarith [sq_nonneg (2 * c₁ * a - |c| * b), sq_abs c]
  have hcs := abs_yInnerRe_I_mul_y_mul_dyFun_le (k := k) hgy hdy
  rw [abs_mul, abs_mul, abs_inv, abs_abs, mul_assoc]
  calc _ ≤ |c| * (|(k : ℝ)|⁻¹ *
          (|(k : ℝ)| * yNorm D (fun y ↦ (y : ℂ) * g y) * yNorm D (dyFun g))) := by gcongr
    _ = |c| * ((|(k : ℝ)|⁻¹ * |(k : ℝ)|) * (a * b)) := by rw [hab]; ring
    _ ≤ c₁ * a ^ 2 + c₂ * b ^ 2 := by rwa [inv_mul_cancel₀ hk_pos.ne', one_mul]
    _ = _ := by rw [ha2, hb2]; ring

private theorem kappaMin_sqrt_mul_le_self {κ α : ℝ} {k : ℤ} {c Y : ℝ}
    (hα : 0 < α) (hκ0 : 0 ≤ κ) (hκα : κ ≤ α) (hk : k ≠ 0) (hc : 0 ≤ c) (hY : 0 ≤ Y) :
    κ ^ (1 / 2 : ℝ) * (c * Y) ≤ c * (α ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (1 / 2 : ℝ) * Y) := by
  have h1 : κ ^ (1 / 2 : ℝ) ≤ α ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (1 / 2 : ℝ) :=
    (Real.rpow_le_rpow hκ0 hκα (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans
      (le_mul_of_one_le_right (Real.rpow_nonneg hα.le _)
        (Real.one_le_rpow (by exact_mod_cast Int.one_le_abs hk) (by norm_num)))
  exact (mul_le_mul_of_nonneg_right h1 (mul_nonneg hc hY)).trans_eq (by ring)

private theorem kappaMin_sqrt_mul_dy_le {κ μ : ℝ} {k : ℤ} {Y Z : ℝ}
    (hμ : 0 < μ) (hκ0 : 0 ≤ κ) (hκ : κ ≤ μ) (hk : k ≠ 0) (hY : 0 ≤ Y) (hYZ : Y ≤ Z) :
    κ ^ (1 / 2 : ℝ) * (μ ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) * Y) ≤ μ * Z := by
  have hkm : |(k : ℝ)| ^ (-(1 / 2 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast Int.one_le_abs hk) (by norm_num)
  have hκs := Real.rpow_le_rpow hκ0 hκ (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hμ_sq : μ ^ (1 / 2 : ℝ) * μ ^ (1 / 2 : ℝ) = μ := by rw [← Real.rpow_add hμ]; norm_num
  calc _ ≤ μ ^ (1 / 2 : ℝ) * (μ ^ (1 / 2 : ℝ) * 1 * Z) := by gcongr
    _ = μ * Z := by rw [mul_one, ← mul_assoc, hμ_sq]

private theorem kappaMin_sqrt_mul_inv_le {κ μ : ℝ} {k : ℤ} {X : ℝ}
    (hμ : 0 < μ) (hκ0 : 0 ≤ κ) (hκ : κ ≤ μ) (hk : k ≠ 0) (hX : 0 ≤ X) :
    κ ^ (1 / 2 : ℝ) * (μ ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) * X) ≤ |(k : ℝ)| * X := by
  have hk_le : |(k : ℝ)| ^ (1 / 2 : ℝ) ≤ |(k : ℝ)| := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Int.one_le_abs hk)
      (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hκs := Real.rpow_le_rpow hκ0 hκ (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hμ_inv : μ ^ (1 / 2 : ℝ) * μ ^ (-(1 / 2 : ℝ)) = 1 := by rw [← Real.rpow_add hμ]; norm_num
  calc _ ≤ μ ^ (1 / 2 : ℝ) * (μ ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| * X) := by gcongr
    _ = |(k : ℝ)| * X := by rw [← mul_assoc, ← mul_assoc, hμ_inv, one_mul]

private theorem le_inv_rpow_mul {c α a X E : ℝ} (hc : 0 < c) (hα : 0 < α)
    (hle : c * α ^ a * X ≤ E) : X ≤ c⁻¹ * α ^ (-a) * E :=
  ((le_inv_mul_iff₀ (by positivity)).mpr hle).trans_eq (by rw [mul_inv, ← Real.rpow_neg hα.le])

private theorem modeEnergy_pieces_nn {D : VerticalDomain} {α : ℝ} {k : ℤ} (hα : 0 < α)
    (g φ : ℝ → ℂ) : 0 ≤ yNormSq D g ∧
      0 ≤ α ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) * yNormSq D (dyFun g) ∧
      0 ≤ α ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) * yNormSq D (fun y : ℝ ↦ (y : ℂ) * g y) ∧
      0 ≤ α ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) * modeGradSq D k φ :=
  ⟨yNormSq_nonneg D g, mul_nonneg (by positivity) (yNormSq_nonneg D _),
    mul_nonneg (by positivity) (yNormSq_nonneg D _),
    mul_nonneg (by positivity) (modeGradSq_nonneg D k φ)⟩

theorem two_mul_modeThetaEnergy_ge {D : VerticalDomain} {μ : ℝ} {k : ℤ} {θ : ℝ → ℂ}
    (hμ : 0 < μ) (hk : k ≠ 0) (hθy : MemLp (fun y : ℝ ↦ (y : ℂ) * θ y) 2 D.measure)
    (hθdy : MemLp (dyFun θ) 2 D.measure) :
    yNormSq D θ +
      (2 : ℝ) ^ (-8 : ℤ) * μ ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) * yNormSq D (dyFun θ) +
      (2 : ℝ) ^ (-10 : ℤ) * μ ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) *
        yNormSq D (fun y ↦ (y : ℂ) * θ y) ≤ 2 * modeThetaEnergy D μ k θ := by
  have hcr := (abs_le.mp (cross_term_scaled_le ((2 : ℝ) ^ (-11 : ℤ)) ((2 : ℝ) ^ (-11 : ℤ))
    ((2 : ℝ) ^ (-10 : ℤ)) (by positivity) (by norm_num) hμ hk hθy hθdy)).1
  obtain ⟨_, hA, hB, _⟩ := modeEnergy_pieces_nn (k := k) hμ θ θ
  rw [modeThetaEnergy_def]
  set Y₀ := yNormSq D θ
  set A := μ ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) * yNormSq D (dyFun θ)
  set B := μ ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) * yNormSq D (fun y ↦ (y : ℂ) * θ y)
  set C := (2 : ℝ) ^ (-10 : ℤ) * |(k : ℝ)|⁻¹ *
    yInnerRe D (fun y ↦ Complex.I * (k : ℂ) * (y : ℂ) * θ y) (dyFun θ)
  have hcr' : -((2 : ℝ) ^ (-11 : ℤ) * A + (2 : ℝ) ^ (-11 : ℤ) * B) ≤ C := by
    simpa [A, B, C, mul_assoc] using hcr
  have h1 : Y₀ + (2 : ℝ) ^ (-8 : ℤ) * A + (2 : ℝ) ^ (-10 : ℤ) * B ≤
      Y₀ + (2 : ℝ) ^ (-7 : ℤ) * A - ((2 : ℝ) ^ (-11 : ℤ) * A + (2 : ℝ) ^ (-11 : ℤ) * B) +
        (2 : ℝ) ^ (-9 : ℤ) * B := by
    have hA_le : (2 : ℝ) ^ (-8 : ℤ) * A ≤ (2 : ℝ) ^ (-7 : ℤ) * A - (2 : ℝ) ^ (-11 : ℤ) * A := by
      have : ((2 : ℝ) ^ (-8 : ℤ)) ≤ (2 : ℝ) ^ (-7 : ℤ) - (2 : ℝ) ^ (-11 : ℤ) := by norm_num
      exact (mul_le_mul_of_nonneg_right this hA).trans_eq (sub_mul _ _ _)
    have hB_le : (2 : ℝ) ^ (-10 : ℤ) * B ≤ (2 : ℝ) ^ (-9 : ℤ) * B - (2 : ℝ) ^ (-11 : ℤ) * B := by
      have : ((2 : ℝ) ^ (-10 : ℤ)) ≤ (2 : ℝ) ^ (-9 : ℤ) - (2 : ℝ) ^ (-11 : ℤ) := by norm_num
      exact (mul_le_mul_of_nonneg_right this hB).trans_eq (sub_mul _ _ _)
    calc Y₀ + (2 : ℝ) ^ (-8 : ℤ) * A + (2 : ℝ) ^ (-10 : ℤ) * B
        ≤ Y₀ + ((2 : ℝ) ^ (-7 : ℤ) * A - (2 : ℝ) ^ (-11 : ℤ) * A) +
            ((2 : ℝ) ^ (-9 : ℤ) * B - (2 : ℝ) ^ (-11 : ℤ) * B) :=
          add_le_add (add_le_add_right hA_le _) hB_le
      _ = _ := by ring
  calc Y₀ + (2 : ℝ) ^ (-8 : ℤ) * μ ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) *
        yNormSq D (dyFun θ) +
      (2 : ℝ) ^ (-10 : ℤ) * μ ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) *
        yNormSq D (fun y ↦ (y : ℂ) * θ y)
      = Y₀ + (2 : ℝ) ^ (-8 : ℤ) * A + (2 : ℝ) ^ (-10 : ℤ) * B := by dsimp [A, B]; ring
    _ ≤ Y₀ + (2 : ℝ) ^ (-7 : ℤ) * A - ((2 : ℝ) ^ (-11 : ℤ) * A + (2 : ℝ) ^ (-11 : ℤ) * B) +
          (2 : ℝ) ^ (-9 : ℤ) * B := h1
    _ ≤ Y₀ + (2 : ℝ) ^ (-7 : ℤ) * A + C + (2 : ℝ) ^ (-9 : ℤ) * B := by
          have hsub : Y₀ + (2 : ℝ) ^ (-7 : ℤ) * A -
              ((2 : ℝ) ^ (-11 : ℤ) * A + (2 : ℝ) ^ (-11 : ℤ) * B) ≤
              Y₀ + (2 : ℝ) ^ (-7 : ℤ) * A + C :=
            (add_le_add le_rfl hcr').trans_eq' (sub_eq_add_neg _ _)
          exact add_le_add hsub le_rfl
    _ = 2 * ((1 / 2 : ℝ) * (Y₀ + (2 : ℝ) ^ (-7 : ℤ) * μ ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) *
          yNormSq D (dyFun θ) + C + (2 : ℝ) ^ (-9 : ℤ) * μ ^ (-(1 / 2 : ℝ)) *
          |(k : ℝ)| ^ (1 / 2 : ℝ) * yNormSq D (fun y ↦ (y : ℂ) * θ y))) := by
          dsimp [A, B]; ring

theorem modeThetaEnergy_nonneg {D : VerticalDomain} {μ : ℝ} {k : ℤ} {θ : ℝ → ℂ}
    (hμ : 0 < μ) (hk : k ≠ 0) (hθy : MemLp (fun y : ℝ ↦ (y : ℂ) * θ y) 2 D.measure)
    (hθdy : MemLp (dyFun θ) 2 D.measure) : 0 ≤ modeThetaEnergy D μ k θ := by
  have hge := two_mul_modeThetaEnergy_ge hμ hk hθy hθdy
  have h1 : 0 ≤ yNormSq D θ := yNormSq_nonneg D θ
  have h2 : 0 ≤ (2 : ℝ) ^ (-8 : ℤ) * μ ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) *
      yNormSq D (dyFun θ) := mul_nonneg (by positivity) (yNormSq_nonneg D _)
  have h3 : 0 ≤ (2 : ℝ) ^ (-10 : ℤ) * μ ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) *
      yNormSq D (fun y ↦ (y : ℂ) * θ y) := mul_nonneg (by positivity) (yNormSq_nonneg D _)
  exact nonneg_of_mul_nonneg_right ((add_nonneg (add_nonneg h1 h2) h3).trans hge) zero_lt_two

theorem modeThetaEnergy_le {D : VerticalDomain} {μ : ℝ} {k : ℤ} {θ : ℝ → ℂ}
    (hμ : 0 < μ) (hk : k ≠ 0) (hθy : MemLp (fun y : ℝ ↦ (y : ℂ) * θ y) 2 D.measure)
    (hθdy : MemLp (dyFun θ) 2 D.measure) :
    modeThetaEnergy D μ k θ ≤
      (1 / 2 : ℝ) * yNormSq D θ +
        (2 : ℝ) ^ (-7 : ℤ) * μ ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) * yNormSq D (dyFun θ) +
        (2 : ℝ) ^ (-9 : ℤ) * μ ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) *
          yNormSq D (fun y ↦ (y : ℂ) * θ y) := by
  have hcr := (abs_le.mp (cross_term_scaled_le ((2 : ℝ) ^ (-11 : ℤ)) ((2 : ℝ) ^ (-11 : ℤ))
    ((2 : ℝ) ^ (-10 : ℤ)) (by positivity) (by norm_num) hμ hk hθy hθdy)).2
  obtain ⟨_, hA, hB, _⟩ := modeEnergy_pieces_nn (D := D) (k := k) hμ θ θ
  rw [modeThetaEnergy_def]
  set Y₀ := yNormSq D θ
  set A := μ ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) * yNormSq D (dyFun θ)
  set B := μ ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) * yNormSq D (fun y ↦ (y : ℂ) * θ y)
  set C := (2 : ℝ) ^ (-10 : ℤ) * |(k : ℝ)|⁻¹ *
    yInnerRe D (fun y ↦ Complex.I * (k : ℂ) * (y : ℂ) * θ y) (dyFun θ)
  have hcr' : C ≤ (2 : ℝ) ^ (-11 : ℤ) * A + (2 : ℝ) ^ (-11 : ℤ) * B := by
    simpa [A, B, C, mul_assoc] using hcr
  have h1 : (1 / 2 : ℝ) * (Y₀ + (2 : ℝ) ^ (-7 : ℤ) * A + C + (2 : ℝ) ^ (-9 : ℤ) * B) ≤
      (1 / 2 : ℝ) * (Y₀ + ((2 : ℝ) ^ (-7 : ℤ) + (2 : ℝ) ^ (-11 : ℤ)) * A +
        ((2 : ℝ) ^ (-9 : ℤ) + (2 : ℝ) ^ (-11 : ℤ)) * B) := by
    calc (1 / 2 : ℝ) * (Y₀ + (2 : ℝ) ^ (-7 : ℤ) * A + C + (2 : ℝ) ^ (-9 : ℤ) * B)
        ≤ (1 / 2 : ℝ) * (Y₀ + (2 : ℝ) ^ (-7 : ℤ) * A +
            ((2 : ℝ) ^ (-11 : ℤ) * A + (2 : ℝ) ^ (-11 : ℤ) * B) + (2 : ℝ) ^ (-9 : ℤ) * B) :=
          mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl hcr') le_rfl) (by norm_num)
      _ = _ := by ring
  have h2 : (1 / 2 : ℝ) * (Y₀ + ((2 : ℝ) ^ (-7 : ℤ) + (2 : ℝ) ^ (-11 : ℤ)) * A +
        ((2 : ℝ) ^ (-9 : ℤ) + (2 : ℝ) ^ (-11 : ℤ)) * B) ≤
      (1 / 2 : ℝ) * Y₀ + (2 : ℝ) ^ (-7 : ℤ) * A + (2 : ℝ) ^ (-9 : ℤ) * B := by
    have hcA : (1 / 2 : ℝ) * ((2 : ℝ) ^ (-7 : ℤ) + (2 : ℝ) ^ (-11 : ℤ)) ≤ (2 : ℝ) ^ (-7 : ℤ) := by
      norm_num
    have hcB : (1 / 2 : ℝ) * ((2 : ℝ) ^ (-9 : ℤ) + (2 : ℝ) ^ (-11 : ℤ)) ≤ (2 : ℝ) ^ (-9 : ℤ) := by
      norm_num
    calc (1 / 2 : ℝ) * (Y₀ + ((2 : ℝ) ^ (-7 : ℤ) + (2 : ℝ) ^ (-11 : ℤ)) * A +
            ((2 : ℝ) ^ (-9 : ℤ) + (2 : ℝ) ^ (-11 : ℤ)) * B)
        = (1 / 2 : ℝ) * Y₀ + ((1 / 2 : ℝ) * ((2 : ℝ) ^ (-7 : ℤ) + (2 : ℝ) ^ (-11 : ℤ))) * A +
            ((1 / 2 : ℝ) * ((2 : ℝ) ^ (-9 : ℤ) + (2 : ℝ) ^ (-11 : ℤ))) * B := by ring
      _ ≤ (1 / 2 : ℝ) * Y₀ + (2 : ℝ) ^ (-7 : ℤ) * A + (2 : ℝ) ^ (-9 : ℤ) * B :=
            add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hcA hA))
              (mul_le_mul_of_nonneg_right hcB hB)
  calc (1 / 2 : ℝ) * (Y₀ + (2 : ℝ) ^ (-7 : ℤ) * μ ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) *
          yNormSq D (dyFun θ) + C + (2 : ℝ) ^ (-9 : ℤ) * μ ^ (-(1 / 2 : ℝ)) *
          |(k : ℝ)| ^ (1 / 2 : ℝ) * yNormSq D (fun y ↦ (y : ℂ) * θ y))
      = (1 / 2 : ℝ) * (Y₀ + (2 : ℝ) ^ (-7 : ℤ) * A + C + (2 : ℝ) ^ (-9 : ℤ) * B) := by
          dsimp [A, B]; ring
    _ ≤ (1 / 2 : ℝ) * Y₀ + (2 : ℝ) ^ (-7 : ℤ) * A + (2 : ℝ) ^ (-9 : ℤ) * B := h1.trans h2
    _ = _ := by dsimp [A, B]; ring

theorem kappaMin_sqrt_mul_modeThetaEnergy_le {D : VerticalDomain} {ν μ : ℝ} {k : ℤ} {θ : ℝ → ℂ}
    (hν : 0 < ν) (hμ : 0 < μ) (hk : k ≠ 0) (hθy : MemLp (fun y : ℝ ↦ (y : ℂ) * θ y) 2 D.measure)
    (hθdy : MemLp (dyFun θ) 2 D.measure) :
    (kappaMin ν μ) ^ (1 / 2 : ℝ) * modeThetaEnergy D μ k θ ≤
      (1 / 2 : ℝ) * modeThetaDissipation D μ k θ := by
  have hκ0 : 0 ≤ kappaMin ν μ := by rw [kappaMin_apply]; exact le_min hν.le hμ.le
  have hκμ : kappaMin ν μ ≤ μ := by rw [kappaMin_apply]; exact min_le_right ν μ
  have h1 := kappaMin_sqrt_mul_le_self hμ hκ0 hκμ hk (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (yNormSq_nonneg D θ)
  have hle_dy : yNormSq D (dyFun θ) ≤ modeGradSq D k θ := by
    rw [modeGradSq_def]
    exact le_add_of_le_of_nonneg le_rfl (mul_nonneg (sq_nonneg _) (yNormSq_nonneg D θ))
  have h2 := mul_le_mul (by norm_num : (2 : ℝ) ^ (-7 : ℤ) ≤ 1 / 2)
    (kappaMin_sqrt_mul_dy_le hμ hκ0 hκμ hk (yNormSq_nonneg D (dyFun θ)) hle_dy)
    (by positivity [yNormSq_nonneg D (dyFun θ)]) (by norm_num)
  have h3 := mul_le_mul (by norm_num : (2 : ℝ) ^ (-9 : ℤ) ≤ 1 / 2)
    (kappaMin_sqrt_mul_inv_le hμ hκ0 hκμ hk (yNormSq_nonneg D (fun y : ℝ ↦ (y : ℂ) * θ y)))
    (by positivity [yNormSq_nonneg D fun y : ℝ ↦ (y : ℂ) * θ y]) (by norm_num)
  have hmul := mul_le_mul_of_nonneg_left (modeThetaEnergy_le hμ hk hθy hθdy)
    (Real.rpow_nonneg hκ0 (1 / 2 : ℝ))
  have h4 : 0 ≤ μ ^ (3 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) * modeGradSq D k (dyFun θ) :=
    by positivity [modeGradSq_nonneg D k (dyFun θ)]
  have h5 : 0 ≤ μ ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (1 / 2 : ℝ) * weightedModeGradSq D k θ :=
    by positivity [weightedModeGradSq_nonneg D k θ]
  rw [modeThetaDissipation_def]
  calc (kappaMin ν μ) ^ (1 / 2 : ℝ) * modeThetaEnergy D μ k θ
      ≤ (kappaMin ν μ) ^ (1 / 2 : ℝ) * ((1 / 2 : ℝ) * yNormSq D θ) +
          (2 : ℝ) ^ (-7 : ℤ) * ((kappaMin ν μ) ^ (1 / 2 : ℝ) *
            (μ ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) * yNormSq D (dyFun θ))) +
          (2 : ℝ) ^ (-9 : ℤ) * ((kappaMin ν μ) ^ (1 / 2 : ℝ) *
            (μ ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) *
              yNormSq D (fun y ↦ (y : ℂ) * θ y))) := hmul.trans_eq (by ring)
    _ ≤ (1 / 2 : ℝ) * (μ ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (1 / 2 : ℝ) * yNormSq D θ) +
          (1 / 2 : ℝ) * (μ * modeGradSq D k θ) +
          (1 / 2 : ℝ) * (|(k : ℝ)| * yNormSq D (fun y ↦ (y : ℂ) * θ y)) :=
          add_le_add (add_le_add h1 h2) h3
    _ = (1 / 2 : ℝ) * (μ ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (1 / 2 : ℝ) * yNormSq D θ +
          μ * modeGradSq D k θ + |(k : ℝ)| * yNormSq D (fun y ↦ (y : ℂ) * θ y)) := by ring
    _ ≤ (1 / 2 : ℝ) * (μ ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (1 / 2 : ℝ) * yNormSq D θ +
          μ * modeGradSq D k θ +
          μ ^ (3 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) * modeGradSq D k (dyFun θ) +
          |(k : ℝ)| * yNormSq D (fun y ↦ (y : ℂ) * θ y) +
          μ ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (1 / 2 : ℝ) * weightedModeGradSq D k θ) :=
          mul_le_mul_of_nonneg_left (le_add_of_le_of_nonneg
            (add_le_add (le_add_of_le_of_nonneg le_rfl h4) le_rfl) h5) (by norm_num)

theorem modeOmegaEnergy_lower_bounds {D : VerticalDomain} {ν : ℝ} {k : ℤ} {ω φ : ℝ → ℂ}
    (hν : 0 < ν) (hk : k ≠ 0) (hωy : MemLp (fun y : ℝ ↦ (y : ℂ) * ω y) 2 D.measure)
    (hωdy : MemLp (dyFun ω) 2 D.measure) :
    (1 / 2 : ℝ) * yNormSq D ω +
      (1 / 4 : ℝ) * ν ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) * yNormSq D (dyFun ω) +
      40 * ν ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) * yNormSq D (fun y ↦ (y : ℂ) * ω y) +
      100 * ν ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) * modeGradSq D k φ ≤
      modeOmegaEnergy D ν k ω φ := by
  have hcr := (abs_le.mp (cross_term_scaled_le (1 / 2) (25 / 2) 5
    (by norm_num) (by norm_num) hν hk hωy hωdy)).1
  obtain ⟨_, hA, hB, _⟩ := modeEnergy_pieces_nn (D := D) (k := k) hν ω φ
  rw [modeOmegaEnergy_def]
  set Y₀ := yNormSq D ω
  set A := ν ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) * yNormSq D (dyFun ω)
  set B := ν ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) * yNormSq D (fun y ↦ (y : ℂ) * ω y)
  set C := 5 * |(k : ℝ)|⁻¹ * yInnerRe D (fun y ↦ Complex.I * (k : ℂ) * (y : ℂ) * ω y) (dyFun ω)
  set G := ν ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) * modeGradSq D k φ
  have hcr' : -((1 / 2 : ℝ) * A + (25 / 2 : ℝ) * B) ≤ C := by
    simpa [A, B, C, mul_assoc] using hcr
  have h1 : Y₀ + (1 / 2 : ℝ) * A + 80 * B + 200 * G ≤
      Y₀ + A - ((1 / 2 : ℝ) * A + (25 / 2 : ℝ) * B) + 100 * B + 200 * G := by
    have hB' : 80 * B ≤ 100 * B - (25 / 2 : ℝ) * B := by
      have : (80 : ℝ) ≤ 100 - 25 / 2 := by norm_num
      exact (mul_le_mul_of_nonneg_right this hB).trans_eq (sub_mul _ _ _)
    calc Y₀ + (1 / 2 : ℝ) * A + 80 * B + 200 * G
        ≤ Y₀ + (1 / 2 : ℝ) * A + (100 * B - (25 / 2 : ℝ) * B) + 200 * G :=
          add_le_add (add_le_add le_rfl hB') le_rfl
      _ = _ := by ring
  calc (1 / 2 : ℝ) * yNormSq D ω +
        (1 / 4 : ℝ) * ν ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) * yNormSq D (dyFun ω) +
        40 * ν ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) * yNormSq D (fun y ↦ (y : ℂ) * ω y) +
        100 * ν ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) * modeGradSq D k φ
      = (1 / 2 : ℝ) * (Y₀ + (1 / 2 : ℝ) * A + 80 * B + 200 * G) := by dsimp [A, B, G]; ring
    _ ≤ (1 / 2 : ℝ) * (Y₀ + A - ((1 / 2 : ℝ) * A + (25 / 2 : ℝ) * B) + 100 * B + 200 * G) :=
          mul_le_mul_of_nonneg_left h1 (by norm_num)
    _ ≤ (1 / 2 : ℝ) * (Y₀ + A + C + 100 * B + 200 * G) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          have hsub : Y₀ + A - ((1 / 2 : ℝ) * A + (25 / 2 : ℝ) * B) ≤ Y₀ + A + C :=
            (add_le_add le_rfl hcr').trans_eq' (sub_eq_add_neg _ _)
          exact add_le_add (add_le_add hsub le_rfl) le_rfl
    _ = _ := by dsimp [A, B, G]; ring

theorem modeOmegaEnergy_nonneg {D : VerticalDomain} {ν : ℝ} {k : ℤ} {ω φ : ℝ → ℂ}
    (hν : 0 < ν) (hk : k ≠ 0) (hωy : MemLp (fun y : ℝ ↦ (y : ℂ) * ω y) 2 D.measure)
    (hωdy : MemLp (dyFun ω) 2 D.measure) : 0 ≤ modeOmegaEnergy D ν k ω φ := by
  have hge := modeOmegaEnergy_lower_bounds (φ := φ) hν hk hωy hωdy
  have h1 : 0 ≤ (1 / 2 : ℝ) * yNormSq D ω := mul_nonneg (by norm_num) (yNormSq_nonneg D ω)
  have h2 : 0 ≤ (1 / 4 : ℝ) * ν ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) * yNormSq D (dyFun ω) :=
    mul_nonneg (by positivity) (yNormSq_nonneg D _)
  have h3 : 0 ≤ 40 * ν ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) *
      yNormSq D (fun y ↦ (y : ℂ) * ω y) := mul_nonneg (by positivity) (yNormSq_nonneg D _)
  have h4 : 0 ≤ 100 * ν ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) * modeGradSq D k φ :=
    mul_nonneg (by positivity) (modeGradSq_nonneg D k φ)
  exact (add_nonneg (add_nonneg (add_nonneg h1 h2) h3) h4).trans hge

theorem modeOmegaEnergy_le {D : VerticalDomain} {ν : ℝ} {k : ℤ} {ω φ : ℝ → ℂ}
    (hν : 0 < ν) (hk : k ≠ 0) (hωy : MemLp (fun y : ℝ ↦ (y : ℂ) * ω y) 2 D.measure)
    (hωdy : MemLp (dyFun ω) 2 D.measure) :
    modeOmegaEnergy D ν k ω φ ≤
      (1 / 2 : ℝ) * yNormSq D ω +
        (3 / 4 : ℝ) * ν ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) * yNormSq D (dyFun ω) +
        (225 / 4 : ℝ) * ν ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) *
          yNormSq D (fun y ↦ (y : ℂ) * ω y) +
        100 * ν ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) * modeGradSq D k φ := by
  have hcr := (abs_le.mp (cross_term_scaled_le (1 / 2) (25 / 2) 5
    (by norm_num) (by norm_num) hν hk hωy hωdy)).2
  rw [modeOmegaEnergy_def]
  set Y₀ := yNormSq D ω
  set A := ν ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) * yNormSq D (dyFun ω)
  set B := ν ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) * yNormSq D (fun y ↦ (y : ℂ) * ω y)
  set C := 5 * |(k : ℝ)|⁻¹ * yInnerRe D (fun y ↦ Complex.I * (k : ℂ) * (y : ℂ) * ω y) (dyFun ω)
  set G := ν ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) * modeGradSq D k φ
  have hcr' : C ≤ (1 / 2 : ℝ) * A + (25 / 2 : ℝ) * B := by simpa [A, B, C, mul_assoc] using hcr
  calc (1 / 2 : ℝ) * (Y₀ + ν ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) * yNormSq D (dyFun ω) + C +
          100 * ν ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) *
            (yNormSq D (fun y ↦ (y : ℂ) * ω y) + 2 * modeGradSq D k φ))
      = (1 / 2 : ℝ) * (Y₀ + A + C + 100 * B + 200 * G) := by dsimp [A, B, G]; ring
    _ ≤ (1 / 2 : ℝ) * (Y₀ + A + ((1 / 2 : ℝ) * A + (25 / 2 : ℝ) * B) + 100 * B + 200 * G) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (add_le_add (add_le_add le_rfl hcr') le_rfl) le_rfl) (by norm_num)
    _ = _ := by dsimp [A, B, G]; ring

theorem kappaMin_sqrt_mul_modeOmegaEnergy_le {D : VerticalDomain} {ν μ : ℝ} {k : ℤ} {ω φ : ℝ → ℂ}
    (hν : 0 < ν) (hμ : 0 < μ) (hk : k ≠ 0) (hωy : MemLp (fun y : ℝ ↦ (y : ℂ) * ω y) 2 D.measure)
    (hωdy : MemLp (dyFun ω) 2 D.measure) :
    (kappaMin ν μ) ^ (1 / 2 : ℝ) * modeOmegaEnergy D ν k ω φ ≤
      100 * modeOmegaDissipation D ν k ω φ := by
  have hκ0 : 0 ≤ kappaMin ν μ := by rw [kappaMin_apply]; exact le_min hν.le hμ.le
  have hκν : kappaMin ν μ ≤ ν := by rw [kappaMin_apply]; exact min_le_left ν μ
  have h1 := kappaMin_sqrt_mul_le_self hν hκ0 hκν hk (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (yNormSq_nonneg D ω)
  have hle_dy : yNormSq D (dyFun ω) ≤ modeGradSq D k ω := by
    rw [modeGradSq_def]
    exact le_add_of_le_of_nonneg le_rfl (mul_nonneg (sq_nonneg _) (yNormSq_nonneg D ω))
  have h2 := mul_le_mul_of_nonneg_left (kappaMin_sqrt_mul_dy_le hν hκ0 hκν hk
    (yNormSq_nonneg D (dyFun ω)) hle_dy) (by norm_num : (0 : ℝ) ≤ 3 / 4)
  have h3 := mul_le_mul_of_nonneg_left (kappaMin_sqrt_mul_inv_le hν hκ0 hκν hk
    (yNormSq_nonneg D (fun y : ℝ ↦ (y : ℂ) * ω y))) (by norm_num : (0 : ℝ) ≤ 225 / 4)
  have h4 := mul_le_mul_of_nonneg_left (kappaMin_sqrt_mul_inv_le hν hκ0 hκν hk
    (modeGradSq_nonneg D k φ)) (by norm_num : (0 : ℝ) ≤ 100)
  have hmul := mul_le_mul_of_nonneg_left (modeOmegaEnergy_le (φ := φ) hν hk hωy hωdy)
    (Real.rpow_nonneg hκ0 (1 / 2 : ℝ))
  have hnn1 : 0 ≤ ν ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (1 / 2 : ℝ) * yNormSq D ω :=
    by positivity [yNormSq_nonneg D ω]
  have hmg := mul_nonneg hν.le (modeGradSq_nonneg D k ω)
  have hyk := mul_nonneg (abs_nonneg (k : ℝ)) (yNormSq_nonneg D (fun y : ℝ ↦ (y : ℂ) * ω y))
  have h5 : 0 ≤ ν ^ (3 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) * modeGradSq D k (dyFun ω) :=
    by positivity [modeGradSq_nonneg D k (dyFun ω)]
  have h6 : 0 ≤ ν ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (1 / 2 : ℝ) * weightedModeGradSq D k ω :=
    by positivity [weightedModeGradSq_nonneg D k ω]
  rw [modeOmegaDissipation_def]
  calc (kappaMin ν μ) ^ (1 / 2 : ℝ) * modeOmegaEnergy D ν k ω φ
      ≤ (kappaMin ν μ) ^ (1 / 2 : ℝ) * ((1 / 2 : ℝ) * yNormSq D ω) +
          (3 / 4 : ℝ) * ((kappaMin ν μ) ^ (1 / 2 : ℝ) *
            (ν ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) * yNormSq D (dyFun ω))) +
          (225 / 4 : ℝ) * ((kappaMin ν μ) ^ (1 / 2 : ℝ) *
            (ν ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) *
              yNormSq D (fun y ↦ (y : ℂ) * ω y))) +
          100 * ((kappaMin ν μ) ^ (1 / 2 : ℝ) *
            (ν ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) * modeGradSq D k φ)) :=
        hmul.trans_eq (by ring)
    _ ≤ (1 / 2 : ℝ) * (ν ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (1 / 2 : ℝ) * yNormSq D ω) +
          (3 / 4 : ℝ) * (ν * modeGradSq D k ω) +
          (225 / 4 : ℝ) * (|(k : ℝ)| * yNormSq D (fun y ↦ (y : ℂ) * ω y)) +
          100 * (|(k : ℝ)| * modeGradSq D k φ) := add_le_add (add_le_add (add_le_add h1 h2) h3) h4
    _ ≤ 100 * (ν ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (1 / 2 : ℝ) * yNormSq D ω +
          ν * modeGradSq D k ω +
          ν ^ (3 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) * modeGradSq D k (dyFun ω) +
          |(k : ℝ)| * yNormSq D (fun y ↦ (y : ℂ) * ω y) +
          |(k : ℝ)| * modeGradSq D k φ +
          ν ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (1 / 2 : ℝ) * weightedModeGradSq D k ω) := by
          have s1 : (1 / 2 : ℝ) * (ν ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (1 / 2 : ℝ) * yNormSq D ω) ≤
              100 * (ν ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (1 / 2 : ℝ) * yNormSq D ω) :=
            mul_le_mul_of_nonneg_right (by norm_num) hnn1
          have s2 : (3 / 4 : ℝ) * (ν * modeGradSq D k ω) ≤ 100 * (ν * modeGradSq D k ω) :=
            mul_le_mul_of_nonneg_right (by norm_num) hmg
          have s3 : (225 / 4 : ℝ) * (|(k : ℝ)| * yNormSq D (fun y ↦ (y : ℂ) * ω y)) ≤
              100 * (|(k : ℝ)| * yNormSq D (fun y ↦ (y : ℂ) * ω y)) :=
            mul_le_mul_of_nonneg_right (by norm_num) hyk
          calc _ ≤ 100 * (ν ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (1 / 2 : ℝ) * yNormSq D ω) +
                100 * (ν * modeGradSq D k ω) +
                100 * (|(k : ℝ)| * yNormSq D (fun y ↦ (y : ℂ) * ω y)) +
                100 * (|(k : ℝ)| * modeGradSq D k φ) :=
                add_le_add (add_le_add (add_le_add s1 s2) s3) le_rfl
            _ = 100 * (ν ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (1 / 2 : ℝ) * yNormSq D ω +
                  ν * modeGradSq D k ω + |(k : ℝ)| * yNormSq D (fun y ↦ (y : ℂ) * ω y) +
                  |(k : ℝ)| * modeGradSq D k φ) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left (by
                calc _ ≤ ν ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (1 / 2 : ℝ) * yNormSq D ω +
                        ν * modeGradSq D k ω +
                        ν ^ (3 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) * modeGradSq D k (dyFun ω) +
                        |(k : ℝ)| * yNormSq D (fun y ↦ (y : ℂ) * ω y) +
                        |(k : ℝ)| * modeGradSq D k φ :=
                      add_le_add (add_le_add (le_add_of_le_of_nonneg le_rfl h5) le_rfl) le_rfl
                  _ ≤ _ := le_add_of_le_of_nonneg le_rfl h6) (by norm_num)

theorem modeThetaDissipation_nonneg {D : VerticalDomain} {μ : ℝ} (hμ : 0 ≤ μ) (k : ℤ)
    (θ : ℝ → ℂ) : 0 ≤ modeThetaDissipation D μ k θ := by
  rw [modeThetaDissipation_def]; positivity [yNormSq_nonneg D θ, modeGradSq_nonneg D k θ,
    modeGradSq_nonneg D k (dyFun θ), yNormSq_nonneg D (fun y : ℝ ↦ (y : ℂ) * θ y),
    weightedModeGradSq_nonneg D k θ]

theorem modeOmegaDissipation_nonneg {D : VerticalDomain} {ν : ℝ} (hν : 0 ≤ ν) (k : ℤ)
    (ω φ : ℝ → ℂ) : 0 ≤ modeOmegaDissipation D ν k ω φ := by
  rw [modeOmegaDissipation_def]; positivity [yNormSq_nonneg D ω, modeGradSq_nonneg D k ω,
    modeGradSq_nonneg D k (dyFun ω), yNormSq_nonneg D (fun y : ℝ ↦ (y : ℂ) * ω y),
    modeGradSq_nonneg D k φ, weightedModeGradSq_nonneg D k ω]

theorem yNormSq_le_two_mul_modeThetaEnergy_of_memLp {D : VerticalDomain} {μ : ℝ} {k : ℤ}
    {θ : ℝ → ℂ} (hμ : 0 < μ) (hk : k ≠ 0) (hθy : MemLp (fun y : ℝ ↦ (y : ℂ) * θ y) 2 D.measure)
    (hθdy : MemLp (dyFun θ) 2 D.measure) : yNormSq D θ ≤ 2 * modeThetaEnergy D μ k θ := by
  have h := two_mul_modeThetaEnergy_ge hμ hk hθy hθdy
  have h2' : 0 ≤ (2 : ℝ) ^ (-8 : ℤ) * μ ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) *
      yNormSq D (dyFun θ) := mul_nonneg (by positivity) (yNormSq_nonneg D _)
  have h3' : 0 ≤ (2 : ℝ) ^ (-10 : ℤ) * μ ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) *
      yNormSq D (fun y ↦ (y : ℂ) * θ y) := mul_nonneg (by positivity) (yNormSq_nonneg D _)
  exact (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg le_rfl h2') h3').trans h

theorem yNormSq_dyFun_le_modeThetaEnergy {D : VerticalDomain} {μ : ℝ} {k : ℤ} {θ : ℝ → ℂ}
    (hμ : 0 < μ) (hk : k ≠ 0) (hθy : MemLp (fun y : ℝ ↦ (y : ℂ) * θ y) 2 D.measure)
    (hθdy : MemLp (dyFun θ) 2 D.measure) :
    |(k : ℝ)| ^ (-(1 / 2 : ℝ)) * yNormSq D (dyFun θ) ≤
      (2 : ℝ) ^ 9 * μ ^ (-(1 / 2 : ℝ)) * modeThetaEnergy D μ k θ := by
  have h := two_mul_modeThetaEnergy_ge hμ hk hθy hθdy
  have h1 : 0 ≤ yNormSq D θ := yNormSq_nonneg D θ
  have h3 : 0 ≤ (2 : ℝ) ^ (-10 : ℤ) * μ ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) *
      yNormSq D (fun y ↦ (y : ℂ) * θ y) := by positivity [yNormSq_nonneg D (fun y ↦ (y : ℂ) * θ y)]
  have hstep : (2 : ℝ) ^ (-8 : ℤ) * μ ^ (1 / 2 : ℝ) *
      (|(k : ℝ)| ^ (-(1 / 2 : ℝ)) * yNormSq D (dyFun θ)) ≤
      yNormSq D θ + (2 : ℝ) ^ (-8 : ℤ) * μ ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) *
        yNormSq D (dyFun θ) + (2 : ℝ) ^ (-10 : ℤ) * μ ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) *
        yNormSq D (fun y ↦ (y : ℂ) * θ y) :=
    calc _ = 0 + (2 : ℝ) ^ (-8 : ℤ) * μ ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) *
            yNormSq D (dyFun θ) + 0 := by ring
      _ ≤ _ := add_le_add (add_le_add h1 le_rfl) h3
  have hle : (2 : ℝ) ^ (-8 : ℤ) * μ ^ (1 / 2 : ℝ) *
      (|(k : ℝ)| ^ (-(1 / 2 : ℝ)) * yNormSq D (dyFun θ)) ≤ 2 * modeThetaEnergy D μ k θ :=
    hstep.trans h
  have hres := le_inv_rpow_mul (by positivity) hμ (a := (1 / 2 : ℝ)) hle
  norm_num at hres ⊢
  exact hres.trans_eq (by ring)

theorem yNormSq_y_le_modeThetaEnergy {D : VerticalDomain} {μ : ℝ} {k : ℤ} {θ : ℝ → ℂ}
    (hμ : 0 < μ) (hk : k ≠ 0) (hθy : MemLp (fun y : ℝ ↦ (y : ℂ) * θ y) 2 D.measure)
    (hθdy : MemLp (dyFun θ) 2 D.measure) :
    |(k : ℝ)| ^ (1 / 2 : ℝ) * yNormSq D (fun y : ℝ ↦ (y : ℂ) * θ y) ≤
      (2 : ℝ) ^ 11 * μ ^ (1 / 2 : ℝ) * modeThetaEnergy D μ k θ := by
  have h := two_mul_modeThetaEnergy_ge hμ hk hθy hθdy
  have h1 : 0 ≤ yNormSq D θ := yNormSq_nonneg D θ
  have h2 : 0 ≤ (2 : ℝ) ^ (-8 : ℤ) * μ ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) *
      yNormSq D (dyFun θ) := by positivity [yNormSq_nonneg D (dyFun θ)]
  have hle : (2 : ℝ) ^ (-10 : ℤ) * μ ^ (-(1 / 2 : ℝ)) *
      (|(k : ℝ)| ^ (1 / 2 : ℝ) * yNormSq D (fun y ↦ (y : ℂ) * θ y)) ≤
      2 * modeThetaEnergy D μ k θ :=
    ((le_add_of_nonneg_of_le (add_nonneg h1 h2) le_rfl).trans h).trans_eq' (by ring)
  have hres := le_inv_rpow_mul (by positivity) hμ (a := -(1 / 2 : ℝ)) hle
  norm_num at hres ⊢
  exact hres.trans_eq (by ring)

private theorem modeOmegaEnergy_lower_assoc {D : VerticalDomain} {ν : ℝ} {k : ℤ} {ω φ : ℝ → ℂ}
    (hν : 0 < ν) (hk : k ≠ 0) (hωy : MemLp (fun y : ℝ ↦ (y : ℂ) * ω y) 2 D.measure)
    (hωdy : MemLp (dyFun ω) 2 D.measure) :
    (1 / 2 : ℝ) * yNormSq D ω +
      (1 / 4 : ℝ) * (ν ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) * yNormSq D (dyFun ω)) +
      40 * (ν ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) *
        yNormSq D (fun y ↦ (y : ℂ) * ω y)) +
      100 * (ν ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) * modeGradSq D k φ) ≤
      modeOmegaEnergy D ν k ω φ :=
  (modeOmegaEnergy_lower_bounds (φ := φ) hν hk hωy hωdy).trans_eq' (by ring)

theorem yNormSq_le_two_mul_modeOmegaEnergy_of_memLp {D : VerticalDomain} {ν : ℝ} {k : ℤ}
    {ω φ : ℝ → ℂ} (hν : 0 < ν) (hk : k ≠ 0) (hωy : MemLp (fun y : ℝ ↦ (y : ℂ) * ω y) 2 D.measure)
    (hωdy : MemLp (dyFun ω) 2 D.measure) : yNormSq D ω ≤ 2 * modeOmegaEnergy D ν k ω φ := by
  have h := modeOmegaEnergy_lower_assoc (φ := φ) hν hk hωy hωdy
  obtain ⟨_, h2, h3, h4⟩ := modeEnergy_pieces_nn (D := D) (k := k) hν ω φ
  have h1' : (1 / 2 : ℝ) * yNormSq D ω ≤ modeOmegaEnergy D ν k ω φ :=
    (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg le_rfl
      (mul_nonneg (by norm_num) h2)) (mul_nonneg (by norm_num) h3))
      (mul_nonneg (by norm_num) h4)).trans h
  exact ((mul_le_mul_of_nonneg_left h1' zero_le_two).trans_eq' (by ring))

theorem yNormSq_dyFun_le_modeOmegaEnergy {D : VerticalDomain} {ν : ℝ} {k : ℤ} {ω φ : ℝ → ℂ}
    (hν : 0 < ν) (hk : k ≠ 0) (hωy : MemLp (fun y : ℝ ↦ (y : ℂ) * ω y) 2 D.measure)
    (hωdy : MemLp (dyFun ω) 2 D.measure) :
    |(k : ℝ)| ^ (-(1 / 2 : ℝ)) * yNormSq D (dyFun ω) ≤
      4 * ν ^ (-(1 / 2 : ℝ)) * modeOmegaEnergy D ν k ω φ := by
  have h := modeOmegaEnergy_lower_assoc (φ := φ) hν hk hωy hωdy
  obtain ⟨h1, _, h3, h4⟩ := modeEnergy_pieces_nn (D := D) (k := k) hν ω φ
  have hle : (1 / 4 : ℝ) * ν ^ (1 / 2 : ℝ) *
      (|(k : ℝ)| ^ (-(1 / 2 : ℝ)) * yNormSq D (dyFun ω)) ≤ modeOmegaEnergy D ν k ω φ :=
    ((le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_add_of_nonneg_of_le
      (mul_nonneg (by norm_num) h1) le_rfl) (mul_nonneg (by norm_num) h3))
      (mul_nonneg (by norm_num) h4)).trans h).trans_eq' (by ring)
  simpa [one_div] using le_inv_rpow_mul (by norm_num : (0 : ℝ) < 1 / 4) hν (a := (1 / 2 : ℝ)) hle

theorem yNormSq_y_le_modeOmegaEnergy {D : VerticalDomain} {ν : ℝ} {k : ℤ} {ω φ : ℝ → ℂ}
    (hν : 0 < ν) (hk : k ≠ 0) (hωy : MemLp (fun y : ℝ ↦ (y : ℂ) * ω y) 2 D.measure)
    (hωdy : MemLp (dyFun ω) 2 D.measure) :
    |(k : ℝ)| ^ (1 / 2 : ℝ) * yNormSq D (fun y : ℝ ↦ (y : ℂ) * ω y) ≤
      ν ^ (1 / 2 : ℝ) * modeOmegaEnergy D ν k ω φ := by
  have h := modeOmegaEnergy_lower_assoc (φ := φ) hν hk hωy hωdy
  obtain ⟨h1, h2, _, h4⟩ := modeEnergy_pieces_nn (D := D) (k := k) hν ω φ
  set X := |(k : ℝ)| ^ (1 / 2 : ℝ) * yNormSq D (fun y ↦ (y : ℂ) * ω y)
  have hX : 0 ≤ X := mul_nonneg (by positivity) (yNormSq_nonneg D _)
  have hle1 : 1 * ν ^ (-(1 / 2 : ℝ)) * X ≤ 40 * (ν ^ (-(1 / 2 : ℝ)) * X) :=
    calc 1 * ν ^ (-(1 / 2 : ℝ)) * X = 1 * (ν ^ (-(1 / 2 : ℝ)) * X) := by ring
      _ ≤ 40 * (ν ^ (-(1 / 2 : ℝ)) * X) :=
        mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg (by positivity) hX)
  have hle : 1 * ν ^ (-(1 / 2 : ℝ)) * X ≤ modeOmegaEnergy D ν k ω φ :=
    hle1.trans ((le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (add_nonneg
      (mul_nonneg (by norm_num) h1) (mul_nonneg (by norm_num) h2)) le_rfl)
      (mul_nonneg (by norm_num) h4)).trans h |>.trans_eq' (by dsimp [X]; ring))
  simpa [X] using le_inv_rpow_mul one_pos hν (a := -(1 / 2 : ℝ)) hle

theorem abs_rpow_half_mul_modeGradSq_le_modeOmegaEnergy {D : VerticalDomain} {ν : ℝ} {k : ℤ}
    {ω φ : ℝ → ℂ} (hν : 0 < ν) (hk : k ≠ 0) (hωy : MemLp (fun y : ℝ ↦ (y : ℂ) * ω y) 2 D.measure)
    (hωdy : MemLp (dyFun ω) 2 D.measure) :
    |(k : ℝ)| ^ (1 / 2 : ℝ) * modeGradSq D k φ ≤
      ν ^ (1 / 2 : ℝ) * modeOmegaEnergy D ν k ω φ := by
  have h := modeOmegaEnergy_lower_assoc (φ := φ) hν hk hωy hωdy
  obtain ⟨h1, h2, h3, _⟩ := modeEnergy_pieces_nn (D := D) (k := k) hν ω φ
  set X := |(k : ℝ)| ^ (1 / 2 : ℝ) * modeGradSq D k φ
  have hX : 0 ≤ X := mul_nonneg (by positivity) (modeGradSq_nonneg D k φ)
  have hle1 : 1 * ν ^ (-(1 / 2 : ℝ)) * X ≤ 100 * (ν ^ (-(1 / 2 : ℝ)) * X) :=
    calc 1 * ν ^ (-(1 / 2 : ℝ)) * X = 1 * (ν ^ (-(1 / 2 : ℝ)) * X) := by ring
      _ ≤ 100 * (ν ^ (-(1 / 2 : ℝ)) * X) :=
        mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg (by positivity) hX)
  have hle : 1 * ν ^ (-(1 / 2 : ℝ)) * X ≤ modeOmegaEnergy D ν k ω φ :=
    hle1.trans ((le_add_of_nonneg_of_le (add_nonneg (add_nonneg (mul_nonneg (by norm_num) h1)
      (mul_nonneg (by norm_num) h2)) (mul_nonneg (by norm_num) h3)) le_rfl).trans h
      |>.trans_eq' (by dsimp [X]; ring))
  simpa [X] using le_inv_rpow_mul one_pos hν (a := -(1 / 2 : ℝ)) hle

theorem modeGradSq_le_modeOmegaEnergy {D : VerticalDomain} {ν : ℝ} {k : ℤ} {ω φ : ℝ → ℂ}
    (hν : 0 < ν) (hk : k ≠ 0) (regω : ModeProfileDecay D ω) :
    ν ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) * modeGradSq D k φ ≤
      (1 / 100 : ℝ) * modeOmegaEnergy D ν k ω φ := by
  have h := modeOmegaEnergy_lower_assoc (φ := φ) hν hk regω.memLp_y_g regω.memLp_dy
  obtain ⟨h1, h2, h3, _⟩ := modeEnergy_pieces_nn (D := D) (k := k) hν ω φ
  have h100 : 100 * (ν ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) * modeGradSq D k φ) ≤
      modeOmegaEnergy D ν k ω φ :=
    (le_add_of_nonneg_of_le (add_nonneg (add_nonneg (mul_nonneg (by norm_num) h1)
      (mul_nonneg (by norm_num) h2)) (mul_nonneg (by norm_num) h3)) le_rfl).trans h
  exact (mul_le_mul_of_nonneg_left h100 (by norm_num : (0 : ℝ) ≤ 1 / 100)).trans_eq' (by ring)

private theorem energy_t1_le {D : VerticalDomain} {α : ℝ} {k : ℤ} (hα : 0 < α) (hk : k ≠ 0)
    (g : ℝ → ℂ) :
    yNormSq D g ≤
      α ^ (-(1 / 2 : ℝ)) * (α ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (1 / 2 : ℝ) * yNormSq D g) := by
  have hk1 : (1 : ℝ) ≤ |(k : ℝ)| ^ (1 / 2 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast Int.one_le_abs hk) (by norm_num)
  have hinv : α ^ (-(1 / 2 : ℝ)) * α ^ (1 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add hα, neg_add_cancel, Real.rpow_zero]
  have h0 := yNormSq_nonneg D g
  calc yNormSq D g = (α ^ (-(1 / 2 : ℝ)) * α ^ (1 / 2 : ℝ)) * 1 * yNormSq D g := by rw [hinv]; ring
    _ ≤ (α ^ (-(1 / 2 : ℝ)) * α ^ (1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) * yNormSq D g := by gcongr
    _ = _ := by ring

private theorem energy_t2_le {D : VerticalDomain} {α : ℝ} {k : ℤ} (hα : 0 < α) (hk : k ≠ 0)
    (g : ℝ → ℂ) :
    α ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) * yNormSq D (dyFun g) ≤
      α ^ (-(1 / 2 : ℝ)) * (α * modeGradSq D k g) := by
  have hkm : |(k : ℝ)| ^ (-(1 / 2 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast Int.one_le_abs hk) (by norm_num)
  have hαeq : α ^ (-(1 / 2 : ℝ)) * α = α ^ (1 / 2 : ℝ) := by
    conv_lhs => rhs; rw [← Real.rpow_one α]
    rw [← Real.rpow_add hα]; norm_num
  have hdy : yNormSq D (dyFun g) ≤ modeGradSq D k g := by
    rw [modeGradSq_def]
    exact le_add_of_le_of_nonneg le_rfl (mul_nonneg (sq_nonneg _) (yNormSq_nonneg D g))
  have h0 := yNormSq_nonneg D (dyFun g)
  calc α ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) * yNormSq D (dyFun g)
      ≤ α ^ (1 / 2 : ℝ) * 1 * modeGradSq D k g := by gcongr
    _ = _ := by rw [← hαeq]; ring

private theorem rpow_half_mul_le_abs {α : ℝ} {k : ℤ} (hα : 0 ≤ α) (hk : k ≠ 0) {v : ℝ}
    (hv : 0 ≤ v) :
    α ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) * v ≤ α ^ (-(1 / 2 : ℝ)) * (|(k : ℝ)| * v) := by
  have hk_le : |(k : ℝ)| ^ (1 / 2 : ℝ) ≤ |(k : ℝ)| := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Int.one_le_abs hk)
      (by norm_num : (1 / 2 : ℝ) ≤ 1)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk_le hv) (Real.rpow_nonneg hα _)

private theorem modeOmegaDissipation_pieces_nn {D : VerticalDomain} {ν : ℝ} {k : ℤ}
    (hν : 0 ≤ ν) (ωk φk : ℝ → ℂ) :
    0 ≤ ν ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (1 / 2 : ℝ) * yNormSq D ωk ∧
      0 ≤ ν * modeGradSq D k ωk ∧
      0 ≤ ν ^ (3 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) * modeGradSq D k (dyFun ωk) ∧
      0 ≤ |(k : ℝ)| * yNormSq D (fun y : ℝ ↦ (y : ℂ) * ωk y) ∧
      0 ≤ |(k : ℝ)| * modeGradSq D k φk ∧
      0 ≤ ν ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (1 / 2 : ℝ) * weightedModeGradSq D k ωk :=
  ⟨mul_nonneg (by positivity) (yNormSq_nonneg D ωk), mul_nonneg hν (modeGradSq_nonneg D k ωk),
    mul_nonneg (by positivity) (modeGradSq_nonneg D k (dyFun ωk)),
    mul_nonneg (abs_nonneg (k : ℝ)) (yNormSq_nonneg D _),
    mul_nonneg (abs_nonneg (k : ℝ)) (modeGradSq_nonneg D k φk),
    mul_nonneg (by positivity) (weightedModeGradSq_nonneg D k ωk)⟩

theorem modeOmegaEnergy_le_mul_modeOmegaDissipation {D : VerticalDomain} {ν : ℝ} {k : ℤ}
    {ωk φk : ℝ → ℂ} (hν : 0 < ν) (hk : k ≠ 0) (regω : ModeProfileDecay D ωk) :
    modeOmegaEnergy D ν k ωk φk ≤
      (ν ^ (-(1 / 2 : ℝ)) * 200) * modeOmegaDissipation D ν k ωk φk := by
  have hcross := (abs_le.mp (cross_term_scaled_le (1 / 2) (25 / 2) 5
    (by norm_num) (by norm_num) hν hk regω.memLp_y_g regω.memLp_dy)).2
  have ht1 := energy_t1_le (D := D) hν hk ωk
  have ht2 := energy_t2_le (D := D) hν hk ωk
  have ht3 := rpow_half_mul_le_abs hν.le hk (yNormSq_nonneg D (fun y : ℝ ↦ (y : ℂ) * ωk y))
  have ht4 := rpow_half_mul_le_abs hν.le hk (modeGradSq_nonneg D k φk)
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := modeOmegaDissipation_pieces_nn hν.le ωk φk
  set A := ν ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) * yNormSq D (dyFun ωk)
  set B := ν ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) * yNormSq D (fun y ↦ (y : ℂ) * ωk y)
  set C := 5 * |(k : ℝ)|⁻¹ * yInnerRe D (fun y ↦ Complex.I * (k : ℂ) * (y : ℂ) * ωk y) (dyFun ωk)
  set G := ν ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) * modeGradSq D k φk
  set P1 := ν ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (1 / 2 : ℝ) * yNormSq D ωk
  set P2 := ν * modeGradSq D k ωk
  set P3 := ν ^ (3 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) * modeGradSq D k (dyFun ωk)
  set P4 := |(k : ℝ)| * yNormSq D (fun y : ℝ ↦ (y : ℂ) * ωk y)
  set P5 := |(k : ℝ)| * modeGradSq D k φk
  set P6 := ν ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (1 / 2 : ℝ) * weightedModeGradSq D k ωk
  have hcross' : C ≤ (1 / 2 : ℝ) * A + (25 / 2 : ℝ) * B := by
    simpa [A, B, C, mul_assoc] using hcross
  set c := ν ^ (-(1 / 2 : ℝ))
  have hc : 0 ≤ c := Real.rpow_nonneg hν.le _
  have h1' : yNormSq D ωk ≤ c * P1 := ht1
  have h2' : (3 / 2 : ℝ) * A ≤ (3 / 2 : ℝ) * (c * P2) := mul_le_mul_of_nonneg_left ht2 (by norm_num)
  have h3' : (225 / 2 : ℝ) * B ≤ (225 / 2 : ℝ) * (c * P4) :=
    mul_le_mul_of_nonneg_left ht3 (by norm_num)
  have h4' : 200 * G ≤ 200 * (c * P5) := mul_le_mul_of_nonneg_left ht4 (by norm_num)
  have hsum_le : (1 / 2 : ℝ) * P1 + (3 / 4 : ℝ) * P2 + (225 / 4 : ℝ) * P4 + 100 * P5 ≤
      200 * (P1 + P2 + P3 + P4 + P5 + P6) := by
    have s1 : (1 / 2 : ℝ) * P1 ≤ 200 * P1 := mul_le_mul_of_nonneg_right (by norm_num) p1
    have s2 : (3 / 4 : ℝ) * P2 ≤ 200 * P2 := mul_le_mul_of_nonneg_right (by norm_num) p2
    have s4 : (225 / 4 : ℝ) * P4 ≤ 200 * P4 := mul_le_mul_of_nonneg_right (by norm_num) p4
    have s5 : 100 * P5 ≤ 200 * P5 := mul_le_mul_of_nonneg_right (by norm_num) p5
    have s36 : (0 : ℝ) ≤ 200 * P3 + 200 * P6 :=
      add_nonneg (mul_nonneg (by norm_num) p3) (mul_nonneg (by norm_num) p6)
    calc (1 / 2 : ℝ) * P1 + (3 / 4 : ℝ) * P2 + (225 / 4 : ℝ) * P4 + 100 * P5
        ≤ 200 * P1 + 200 * P2 + 200 * P4 + 200 * P5 :=
          add_le_add (add_le_add (add_le_add s1 s2) s4) s5
      _ ≤ 200 * P1 + 200 * P2 + 200 * P4 + 200 * P5 + (200 * P3 + 200 * P6) :=
          le_add_of_le_of_nonneg le_rfl s36
      _ = 200 * (P1 + P2 + P3 + P4 + P5 + P6) := by ring
  rw [modeOmegaEnergy_def, modeOmegaDissipation_def]
  calc (1 / 2 : ℝ) * (yNormSq D ωk +
          ν ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) * yNormSq D (dyFun ωk) + C +
          100 * ν ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) *
            (yNormSq D (fun y ↦ (y : ℂ) * ωk y) + 2 * modeGradSq D k φk))
      = (1 / 2 : ℝ) * (yNormSq D ωk + A + C + 100 * B + 200 * G) := by dsimp [A, B, G]; ring
    _ ≤ (1 / 2 : ℝ) * (yNormSq D ωk + (3 / 2 : ℝ) * A + (225 / 2 : ℝ) * B + 200 * G) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          calc yNormSq D ωk + A + C + 100 * B + 200 * G
              ≤ yNormSq D ωk + A + ((1 / 2 : ℝ) * A + (25 / 2 : ℝ) * B) + 100 * B + 200 * G :=
                add_le_add (add_le_add (add_le_add le_rfl hcross') le_rfl) le_rfl
            _ = _ := by ring
    _ ≤ (1 / 2 : ℝ) * (c * P1 + (3 / 2 : ℝ) * (c * P2) + (225 / 2 : ℝ) * (c * P4) +
          200 * (c * P5)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact add_le_add (add_le_add (add_le_add h1' h2') h3') h4'
    _ = c * ((1 / 2 : ℝ) * P1 + (3 / 4 : ℝ) * P2 + (225 / 4 : ℝ) * P4 + 100 * P5) := by ring
    _ ≤ c * (200 * (P1 + P2 + P3 + P4 + P5 + P6)) := mul_le_mul_of_nonneg_left hsum_le hc
    _ = _ := by dsimp [P1, P2, P3, P4, P5, P6, c]; ring

theorem modeThetaEnergy_le_mul_modeThetaDissipation {D : VerticalDomain} {μ : ℝ} {k : ℤ}
    {θk : ℝ → ℂ} (hμ : 0 < μ) (hk : k ≠ 0) (regθ : ModeProfileDecay D θk) :
    modeThetaEnergy D μ k θk ≤
      μ ^ (-(1 / 2 : ℝ)) * modeThetaDissipation D μ k θk := by
  have hcross := (abs_le.mp (cross_term_scaled_le ((2 : ℝ) ^ (-11 : ℤ)) ((2 : ℝ) ^ (-11 : ℤ))
    ((2 : ℝ) ^ (-10 : ℤ)) (by positivity) (by norm_num) hμ hk regθ.memLp_y_g regθ.memLp_dy)).2
  have ht1 := energy_t1_le (D := D) hμ hk θk
  have ht2 := energy_t2_le (D := D) hμ hk θk
  have ht3 := rpow_half_mul_le_abs hμ.le hk (yNormSq_nonneg D (fun y : ℝ ↦ (y : ℂ) * θk y))
  obtain ⟨p1, p2, p3, p4, _, p6⟩ := modeOmegaDissipation_pieces_nn hμ.le θk θk
  obtain ⟨_, hA, hB, _⟩ := modeEnergy_pieces_nn (D := D) (k := k) hμ θk θk
  set A := μ ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) * yNormSq D (dyFun θk)
  set B := μ ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) * yNormSq D (fun y ↦ (y : ℂ) * θk y)
  set C := (2 : ℝ) ^ (-10 : ℤ) * |(k : ℝ)|⁻¹ *
    yInnerRe D (fun y ↦ Complex.I * (k : ℂ) * (y : ℂ) * θk y) (dyFun θk)
  set P1 := μ ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (1 / 2 : ℝ) * yNormSq D θk
  set P2 := μ * modeGradSq D k θk
  set P3 := μ ^ (3 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) * modeGradSq D k (dyFun θk)
  set P4 := |(k : ℝ)| * yNormSq D (fun y : ℝ ↦ (y : ℂ) * θk y)
  set P6 := μ ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (1 / 2 : ℝ) * weightedModeGradSq D k θk
  have hcross' : C ≤ (2 : ℝ) ^ (-11 : ℤ) * A + (2 : ℝ) ^ (-11 : ℤ) * B := by
    simpa [A, B, C, mul_assoc] using hcross
  set c := μ ^ (-(1 / 2 : ℝ))
  have hc : 0 ≤ c := Real.rpow_nonneg hμ.le _
  have hcA : ((2 : ℝ) ^ (-7 : ℤ) + (2 : ℝ) ^ (-11 : ℤ)) ≤ 1 := by norm_num
  have hcB : ((2 : ℝ) ^ (-9 : ℤ) + (2 : ℝ) ^ (-11 : ℤ)) ≤ 1 := by norm_num
  have hE1 : (2 : ℝ) ^ (-7 : ℤ) * A + C + (2 : ℝ) ^ (-9 : ℤ) * B ≤ A + B := by
    calc (2 : ℝ) ^ (-7 : ℤ) * A + C + (2 : ℝ) ^ (-9 : ℤ) * B
        ≤ (2 : ℝ) ^ (-7 : ℤ) * A + ((2 : ℝ) ^ (-11 : ℤ) * A + (2 : ℝ) ^ (-11 : ℤ) * B) +
            (2 : ℝ) ^ (-9 : ℤ) * B := add_le_add (add_le_add le_rfl hcross') le_rfl
      _ = ((2 : ℝ) ^ (-7 : ℤ) + (2 : ℝ) ^ (-11 : ℤ)) * A +
            ((2 : ℝ) ^ (-9 : ℤ) + (2 : ℝ) ^ (-11 : ℤ)) * B := by ring
      _ ≤ 1 * A + 1 * B :=
          add_le_add (mul_le_mul_of_nonneg_right hcA hA) (mul_le_mul_of_nonneg_right hcB hB)
      _ = A + B := by ring
  have hsum : (1 / 2 : ℝ) * (P1 + P2 + P4) ≤ P1 + P2 + P3 + P4 + P6 := by
    have h12 : (1 / 2 : ℝ) * (P1 + P2 + P4) ≤ P1 + P2 + P4 :=
      mul_le_of_le_one_left (add_nonneg (add_nonneg p1 p2) p4) (by norm_num)
    calc (1 / 2 : ℝ) * (P1 + P2 + P4) ≤ P1 + P2 + P4 := h12
      _ = (P1 + P2 + 0 + P4) + 0 := by ring
      _ ≤ (P1 + P2 + P3 + P4) + P6 :=
        add_le_add (add_le_add (add_le_add le_rfl p3) le_rfl) p6
  rw [modeThetaEnergy_def, modeThetaDissipation_def]
  calc (1 / 2 : ℝ) * (yNormSq D θk +
          (2 : ℝ) ^ (-7 : ℤ) * μ ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) *
            yNormSq D (dyFun θk) + C +
          (2 : ℝ) ^ (-9 : ℤ) * μ ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) *
            yNormSq D (fun y ↦ (y : ℂ) * θk y))
      = (1 / 2 : ℝ) * (yNormSq D θk + ((2 : ℝ) ^ (-7 : ℤ) * A + C + (2 : ℝ) ^ (-9 : ℤ) * B)) := by
          dsimp [A, B]; ring
    _ ≤ (1 / 2 : ℝ) * (yNormSq D θk + (A + B)) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl hE1) (by norm_num)
    _ ≤ (1 / 2 : ℝ) * (c * P1 + (c * P2 + c * P4)) :=
          mul_le_mul_of_nonneg_left (add_le_add ht1 (add_le_add ht2 ht3)) (by norm_num)
    _ = c * ((1 / 2 : ℝ) * (P1 + P2 + P4)) := by ring
    _ ≤ c * (P1 + P2 + P3 + P4 + P6) := mul_le_mul_of_nonneg_left hsum hc

end Papers.arxiv_2610_07598
