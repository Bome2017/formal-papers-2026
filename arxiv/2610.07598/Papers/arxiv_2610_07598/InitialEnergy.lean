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

public import Papers.arxiv_2610_07598.EnergyNorms

import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Initial Energy Equivalence Between `total{Omega,Theta}Energy(0)` and `initial{Omega,Theta}Norm`

Bounds the `t = 0` values of `totalOmegaEnergy`, `totalThetaEnergy`, `channelOmegaEnergy`, and
`channelThetaEnergySharp` by explicit multiples of `initialOmegaNorm ^ 2` and
`initialThetaNorm ^ 2`, together with `‖u_{0,in}^1‖ ≤ initialOmegaNorm`, for Nangao Zhang,
*Stability threshold of the Poiseuille flow in 2D Navier-Stokes Boussinesq equations*
(`arXiv:2610.07598`, `arXiv:2610.07598v1`), under standard Lean axioms.

## Source correspondence

Corresponds to `arXiv:2610.07598v1`, Sections 1 and 2 (`\eqref{1.4}`–`\eqref{1.5}`,
`\eqref{2.18}`–`\eqref{2.19}`, `\eqref{2.26}`–`\eqref{2.27}`).
-/

public section

namespace Papers.arxiv_2610_07598

open MeasureTheory Set Complex Filter

private theorem summable_int_split_zero {f : ℤ → ℝ}
    (hf_sub : Summable fun k : {k : ℤ // k ≠ 0} ↦ f k.1) :
    Summable f ∧ ∑' k : ℤ, f k = f 0 + ∑' k : {k : ℤ // k ≠ 0}, f k.1 := by
  let g : ℤ → ℝ := fun k ↦ if k = 0 then 0 else f k
  have hsupp : Function.support g ⊆ {k : ℤ | k ≠ 0} := by
    intro k hk
    simp only [Function.mem_support, g] at hk
    intro hk0
    simp [hk0] at hk
  have hg_sub : g ∘ Subtype.val = fun k : {k : ℤ // k ≠ 0} ↦ f k.1 := by
    ext k
    simp [g, k.2]
  have hhas_g : HasSum g (∑' k : {k : ℤ // k ≠ 0}, f k.1) :=
    (hasSum_subtype_iff_of_support_subset hsupp).mp (hg_sub ▸ hf_sub.hasSum)
  have hhas_0 : HasSum (fun k : ℤ ↦ if k = 0 then f 0 else 0) (f 0) :=
    hasSum_ite_eq (0 : ℤ) (f 0)
  have hadd : (fun k : ℤ ↦ (if k = 0 then f 0 else 0) + g k) = f := by
    ext k
    by_cases hk : k = 0
    · simp [g, hk]
    · simp [g, hk]
  have hhas : HasSum f (f 0 + ∑' k : {k : ℤ // k ≠ 0}, f k.1) := by
    simpa [hadd] using hhas_0.add hhas_g
  exact ⟨hhas.summable, hhas.tsum_eq⟩

private theorem dyFun_ofReal_zeroMode {g : ℝ → ℝ} (hg : Differentiable ℝ g) :
    dyFun (fun y ↦ (g y : ℂ)) = fun y ↦ ((dyFun g y : ℝ) : ℂ) := by
  ext y
  rw [dyFun_apply, dyFun_apply]
  exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y (hg y).hasDerivAt).deriv

private theorem abs_two_rpow_le_japBracket_sq {p : ℝ} (hp : 0 ≤ p) (k : ℤ) :
    |(k : ℝ)| ^ (2 * p) ≤ (japBracket (k : ℝ) ^ p) ^ 2 := by
  have h1 := Real.rpow_le_rpow (abs_nonneg _) (abs_le_japBracket (k : ℝ)) hp
  have h2 := pow_le_pow_left₀ (Real.rpow_nonneg (abs_nonneg _) _) h1 2
  have heq : (|(k : ℝ)| ^ p) ^ 2 = |(k : ℝ)| ^ (2 * p) := by
    rw [← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul (abs_nonneg _), mul_comm]
  exact heq ▸ h2

private theorem japBracket_sq_le_two_rpow {p : ℝ} (hp : 0 ≤ p) {k : ℤ} (hk : k ≠ 0) :
    (japBracket (k : ℝ) ^ p) ^ 2 ≤ (2 : ℝ) ^ p * |(k : ℝ)| ^ (2 * p) := by
  have hk_pos : 0 < |(k : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk)
  have h1 := Real.rpow_le_rpow (japBracket_pos (k : ℝ)).le
    (japBracket_le_sqrt_two_mul_abs hk) hp
  have h2 := pow_le_pow_left₀ (Real.rpow_nonneg (japBracket_pos (k : ℝ)).le p) h1 2
  have h2a : ((Real.sqrt 2) ^ p) ^ 2 = (2 : ℝ) ^ p := by
    rw [sq, ← Real.rpow_add (Real.sqrt_pos.mpr zero_lt_two), ← two_mul,
      Real.rpow_mul (Real.sqrt_nonneg 2), Real.rpow_two, Real.sq_sqrt zero_le_two]
  have h2b : (|(k : ℝ)| ^ p) ^ 2 = |(k : ℝ)| ^ (2 * p) := by
    rw [sq, ← Real.rpow_add hk_pos, ← two_mul]
  calc (japBracket (k : ℝ) ^ p) ^ 2
      ≤ ((Real.sqrt 2 * |(k : ℝ)|) ^ p) ^ 2 := h2
    _ = ((Real.sqrt 2) ^ p) ^ 2 * (|(k : ℝ)| ^ p) ^ 2 := by
        rw [Real.mul_rpow (Real.sqrt_nonneg 2) hk_pos.le, mul_pow]
    _ = (2 : ℝ) ^ p * |(k : ℝ)| ^ (2 * p) := by rw [h2a, h2b]

private theorem weightedPlancherelNorm_sq_components {D : VerticalDomain} {p : ℝ} (hp : 0 ≤ p)
    {g₀ : ℝ → ℝ} {gk : ℤ → ℝ → ℂ} (h0 : gk 0 = fun y ↦ (g₀ y : ℂ))
    (hsum : Summable fun k : {k : ℤ // k ≠ 0} ↦ |(k.1 : ℝ)| ^ (2 * p) * yNormSq D (gk k.1)) :
    yNormSq D g₀ ≤ weightedPlancherelNorm D (fun k ↦ japBracket (k : ℝ) ^ p) gk ^ 2 ∧
      ∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * p) * yNormSq D (gk k.1) ≤
        weightedPlancherelNorm D (fun k ↦ japBracket (k : ℝ) ^ p) gk ^ 2 := by
  let f : ℤ → ℝ := fun k ↦ (japBracket (k : ℝ) ^ p) ^ 2 * yNormSq D (gk k)
  have hf_nn : ∀ k : ℤ, 0 ≤ f k := fun k ↦ mul_nonneg (sq_nonneg _) (yNormSq_nonneg D _)
  have hsub_le : ∀ k : {k : ℤ // k ≠ 0},
      f k.1 ≤ (2 : ℝ) ^ p * (|(k.1 : ℝ)| ^ (2 * p) * yNormSq D (gk k.1)) := fun k ↦ by
    dsimp only [f]
    calc (japBracket (k.1 : ℝ) ^ p) ^ 2 * yNormSq D (gk k.1)
        ≤ ((2 : ℝ) ^ p * |(k.1 : ℝ)| ^ (2 * p)) * yNormSq D (gk k.1) :=
          mul_le_mul_of_nonneg_right (japBracket_sq_le_two_rpow hp k.2) (yNormSq_nonneg D _)
      _ = _ := by ring
  have hf_sub : Summable fun k : {k : ℤ // k ≠ 0} ↦ f k.1 :=
    Summable.of_nonneg_of_le (fun k ↦ hf_nn k.1) hsub_le (hsum.mul_left ((2 : ℝ) ^ p))
  obtain ⟨_, hsplit⟩ := summable_int_split_zero hf_sub
  have hf0 : f 0 = yNormSq D g₀ := by
    dsimp only [f]
    rw [Int.cast_zero, japBracket_zero, Real.one_rpow, one_pow, one_mul, h0, yNormSq_ofReal]
  have hPsq : weightedPlancherelNorm D (fun k ↦ japBracket (k : ℝ) ^ p) gk ^ 2 =
      yNormSq D g₀ + ∑' k : {k : ℤ // k ≠ 0}, f k.1 := by
    rw [weightedPlancherelNorm_def, Real.sq_sqrt (tsum_nonneg hf_nn), hsplit, hf0]
  have hts_nn : 0 ≤ ∑' k : {k : ℤ // k ≠ 0}, f k.1 := tsum_nonneg fun k ↦ hf_nn k.1
  have hmono : ∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * p) * yNormSq D (gk k.1) ≤
      ∑' k : {k : ℤ // k ≠ 0}, f k.1 :=
    hsum.tsum_mono hf_sub fun k ↦
      mul_le_mul_of_nonneg_right (abs_two_rpow_le_japBracket_sq hp k.1) (yNormSq_nonneg D _)
  refine ⟨?_, ?_⟩
  · linarith [yNormSq_nonneg D g₀]
  · linarith [yNormSq_nonneg D g₀]

private theorem rpow_quarter_sq_eq_half {α : ℝ} (hα : 0 ≤ α) :
    (α ^ (1 / 4 : ℝ)) ^ 2 = α ^ (1 / 2 : ℝ) := by
  rw [← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul hα]; congr 1; norm_num

private theorem rpow_neg_quarter_sq_eq_neg_half {α : ℝ} (hα : 0 ≤ α) :
    (α ^ (-(1 / 4 : ℝ))) ^ 2 = α ^ (-(1 / 2 : ℝ)) := by
  rw [← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul hα]; congr 1; norm_num

private theorem weightedPlancherelNorm_nonneg (D : VerticalDomain) (w : ℤ → ℝ) (gk : ℤ → ℝ → ℂ) :
    0 ≤ weightedPlancherelNorm D w gk := by
  rw [weightedPlancherelNorm_def]; exact Real.sqrt_nonneg _

private theorem nonzeroPlancherelNorm_nonneg (D : VerticalDomain) (w : ℤ → ℝ) (gk : ℤ → ℝ → ℂ) :
    0 ≤ nonzeroPlancherelNorm D w gk := by
  rw [nonzeroPlancherelNorm_def]; exact Real.sqrt_nonneg _

private theorem nonzeroGradStreamNorm_nonneg (D : VerticalDomain) (s : ℝ) (φk : ℤ → ℝ → ℂ) :
    0 ≤ nonzeroGradStreamNorm D s φk := by
  rw [nonzeroGradStreamNorm_def]; exact Real.sqrt_nonneg _

/-- Zero-mode initial energy bound from `yNormSq`, weighted `yNormSq (dyFun)`, and
`yNormSq (y * dyFun)`. -/
private theorem zeroScalarEnergy_le_of_bounds {D : VerticalDomain} {α N : ℝ}
    {g₀ : ℝ → ℝ}
    (h1 : yNormSq D g₀ ≤ N ^ 2)
    (h2 : yNormSq D (fun y ↦ y * dyFun g₀ y) ≤ N ^ 2)
    (h3 : α ^ (1 / 2 : ℝ) * yNormSq D (dyFun g₀) ≤ N ^ 2) :
    (1 / 4 : ℝ) * (2 * yNormSq D g₀ + yNormSq D (fun y ↦ y * dyFun g₀ y) +
      2 * α ^ (1 / 2 : ℝ) * yNormSq D (dyFun g₀)) ≤ (5 / 4 : ℝ) * N ^ 2 := by
  have h3' : 2 * α ^ (1 / 2 : ℝ) * yNormSq D (dyFun g₀) ≤ 2 * N ^ 2 := by
    calc 2 * α ^ (1 / 2 : ℝ) * yNormSq D (dyFun g₀)
        = 2 * (α ^ (1 / 2 : ℝ) * yNormSq D (dyFun g₀)) := by ring
      _ ≤ 2 * N ^ 2 := mul_le_mul_of_nonneg_left h3 zero_le_two
  linarith

/-- Nonzero-mode `yNormSq (y * gk)` bound from `nonzeroPlancherelNorm` at exponent `m + 1/4`. -/
private theorem nonzeroPlancherel_y_rpow_sq_le {D : VerticalDomain} {α m N : ℝ} (hα : 0 < α)
    {gk : ℤ → ℝ → ℂ}
    (hN : α ^ (-(1 / 4 : ℝ)) * nonzeroPlancherelNorm D (fun k ↦ |(k : ℝ)| ^ (m + 1 / 4 : ℝ))
      (fun k y ↦ (y : ℂ) * gk k y) ≤ N) :
    α ^ (-(1 / 2 : ℝ)) * ∑' k : {k : ℤ // k ≠ 0},
      |(k.1 : ℝ)| ^ (2 * m + 1 / 2) * yNormSq D (fun y : ℝ ↦ (y : ℂ) * gk k.1 y) ≤ N ^ 2 := by
  have hsq : ∀ k : {k : ℤ // k ≠ 0},
      (|(k.1 : ℝ)| ^ (m + 1 / 4 : ℝ)) ^ 2 = |(k.1 : ℝ)| ^ (2 * m + 1 / 2) := fun k ↦ by
    rw [← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul (abs_nonneg _)]
    congr 1; ring
  have hP_sq : nonzeroPlancherelNorm D (fun k ↦ |(k : ℝ)| ^ (m + 1 / 4 : ℝ))
      (fun k y ↦ (y : ℂ) * gk k y) ^ 2 =
      ∑' k : {k : ℤ // k ≠ 0},
        |(k.1 : ℝ)| ^ (2 * m + 1 / 2) * yNormSq D (fun y : ℝ ↦ (y : ℂ) * gk k.1 y) := by
    rw [nonzeroPlancherelNorm_def, Real.sq_sqrt (tsum_nonneg fun k ↦
      mul_nonneg (sq_nonneg _) (yNormSq_nonneg D _))]
    refine tsum_congr fun k ↦ by rw [hsq k]
  calc α ^ (-(1 / 2 : ℝ)) * ∑' k : {k : ℤ // k ≠ 0},
        |(k.1 : ℝ)| ^ (2 * m + 1 / 2) * yNormSq D (fun y : ℝ ↦ (y : ℂ) * gk k.1 y)
      = (α ^ (-(1 / 4 : ℝ)) * nonzeroPlancherelNorm D (fun k ↦ |(k : ℝ)| ^ (m + 1 / 4 : ℝ))
          (fun k y ↦ (y : ℂ) * gk k y)) ^ 2 := by
        rw [mul_pow, rpow_neg_quarter_sq_eq_neg_half hα.le, hP_sq]
    _ ≤ N ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg hα.le _)
          (nonzeroPlancherelNorm_nonneg _ _ _)) hN 2

/-- Nonzero-mode streamgradient bound from `nonzeroGradStreamNorm` at exponent `m + 1/4`. -/
private theorem nonzeroGradStreamNorm_rpow_sq_le {D : VerticalDomain} {ν m N : ℝ} (hν : 0 < ν)
    {φk : ℤ → ℝ → ℂ}
    (hN : ν ^ (-(1 / 4 : ℝ)) * nonzeroGradStreamNorm D (m + 1 / 4 : ℝ) φk ≤ N) :
    ν ^ (-(1 / 2 : ℝ)) * ∑' k : {k : ℤ // k ≠ 0},
      |(k.1 : ℝ)| ^ (2 * m + 1 / 2) * modeGradSq D k.1 (φk k.1) ≤ N ^ 2 := by
  have hP_sq : nonzeroGradStreamNorm D (m + 1 / 4 : ℝ) φk ^ 2 =
      ∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m + 1 / 2) * modeGradSq D k.1 (φk k.1) := by
    rw [nonzeroGradStreamNorm_def, Real.sq_sqrt (tsum_nonneg fun k ↦
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (modeGradSq_nonneg D _ _))]
    refine tsum_congr fun k ↦ by
      rw [show 2 * (m + 1 / 4 : ℝ) = 2 * m + 1 / 2 by ring]
  calc ν ^ (-(1 / 2 : ℝ)) * ∑' k : {k : ℤ // k ≠ 0},
        |(k.1 : ℝ)| ^ (2 * m + 1 / 2) * modeGradSq D k.1 (φk k.1)
      = (ν ^ (-(1 / 4 : ℝ)) * nonzeroGradStreamNorm D (m + 1 / 4 : ℝ) φk) ^ 2 := by
        rw [mul_pow, rpow_neg_quarter_sq_eq_neg_half hν.le, hP_sq]
    _ ≤ N ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg hν.le _)
          (nonzeroGradStreamNorm_nonneg _ _ _)) hN 2

theorem yNorm_u01_zero_le_initialOmegaNorm {D : VerticalDomain} {ν : ℝ} (hν : 0 ≤ ν) (m : ℝ)
    (u₀₁ ω₀ : ℝ → ℝ) (ωk φk : ℤ → ℝ → ℂ) :
    yNorm D u₀₁ ≤ initialOmegaNorm D ν m u₀₁ ω₀ ωk φk := by
  rw [initialOmegaNorm_def]
  have h1 := yNorm_nonneg D (fun y ↦ y * dyFun ω₀ y)
  have h2 := weightedPlancherelNorm_nonneg D (fun k ↦ japBracket (k : ℝ) ^ m) ωk
  have h3 := mul_nonneg (Real.rpow_nonneg hν (1 / 4 : ℝ))
    (weightedPlancherelNorm_nonneg D (fun k ↦ japBracket (k : ℝ) ^ (m - 1 / 4 : ℝ))
      (fun k ↦ dyFun (ωk k)))
  have h4 := mul_nonneg (Real.rpow_nonneg hν (-(1 / 4 : ℝ)))
    (add_nonneg (nonzeroPlancherelNorm_nonneg D (fun k ↦ |(k : ℝ)| ^ (m + 1 / 4 : ℝ))
        (fun k y ↦ (y : ℂ) * ωk k y))
      (nonzeroGradStreamNorm_nonneg D (m + 1 / 4 : ℝ) φk))
  linarith

theorem totalOmegaEnergy_zero_le {D : VerticalDomain} {ν μ m δ₀ : ℝ}
    (hν : 0 < ν) (hm : 1 / 2 < m)
    {u : ℝ → Torus2Pi → ℝ → ℝ × ℝ} {ω φ θ : ℝ → Torus2Pi → ℝ → ℝ}
    (hsol : IsPoiseuilleNSBSolution D ν μ m u ω φ θ) :
    totalOmegaEnergy D ν μ m δ₀ (fun s ↦ zeroModeReal (ω s))
        (fun s ↦ xMode (ω s)) (fun s ↦ xMode (φ s)) 0 ≤
      200 * (initialOmegaNorm D ν m (zeroModeReal fun x y ↦ (u 0 x y).1)
        (zeroModeReal (ω 0)) (xMode (ω 0)) (xMode (φ 0))) ^ 2 := by
  let N := initialOmegaNorm D ν m (zeroModeReal fun x y ↦ (u 0 x y).1)
    (zeroModeReal (ω 0)) (xMode (ω 0)) (xMode (φ 0))
  have hsumE := summable_modeOmegaEnergy_of_dissipation hsol hν le_rfl
  have hsum0 : Summable fun k : {k : ℤ // k ≠ 0} ↦
      |(k.1 : ℝ)| ^ (2 * m) * yNormSq D (xMode (ω 0) k.1) :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (by positivity) (yNormSq_nonneg D _))
      (fun k ↦ by
        have hreg := (hsol.isSingleModeEvolution k.2).reg_ω 0 le_rfl
        have hlo := yNormSq_le_two_mul_modeOmegaEnergy_of_memLp hν k.2 hreg.memLp_y_g hreg.memLp_dy
          (φ := xMode (φ 0) k.1)
        exact (mul_le_mul_of_nonneg_left hlo (by positivity)).trans_eq (by ring))
      (hsumE.mul_left 2)
  have hsum1 : Summable fun k : {k : ℤ // k ≠ 0} ↦
      |(k.1 : ℝ)| ^ (2 * (m - 1 / 4 : ℝ)) * yNormSq D (dyFun (xMode (ω 0) k.1)) :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (by positivity) (yNormSq_nonneg D _))
      (fun k ↦ by
        have hreg := (hsol.isSingleModeEvolution k.2).reg_ω 0 le_rfl
        have hlo := yNormSq_dyFun_le_modeOmegaEnergy hν k.2 hreg.memLp_y_g hreg.memLp_dy
          (φ := xMode (φ 0) k.1)
        rw [show (2 * (m - 1 / 4 : ℝ)) = 2 * m + -(1 / 2 : ℝ) by ring,
          Real.rpow_add (abs_pos.mpr (Int.cast_ne_zero.mpr k.2)), mul_assoc]
        exact (mul_le_mul_of_nonneg_left hlo (by positivity)).trans_eq (by ring))
      (hsumE.mul_left (4 * ν ^ (-(1 / 2 : ℝ))))
  have hsum2 : Summable fun k : {k : ℤ // k ≠ 0} ↦
      |(k.1 : ℝ)| ^ (2 * m + 1 / 2) * yNormSq D (fun y : ℝ ↦ (y : ℂ) * xMode (ω 0) k.1 y) :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (by positivity) (yNormSq_nonneg D _))
      (fun k ↦ by
        have hreg := (hsol.isSingleModeEvolution k.2).reg_ω 0 le_rfl
        have hlo := yNormSq_y_le_modeOmegaEnergy hν k.2 hreg.memLp_y_g hreg.memLp_dy
          (φ := xMode (φ 0) k.1)
        rw [Real.rpow_add (abs_pos.mpr (Int.cast_ne_zero.mpr k.2)), mul_assoc]
        exact (mul_le_mul_of_nonneg_left hlo (by positivity)).trans_eq (by ring))
      (hsumE.mul_left (ν ^ (1 / 2 : ℝ)))
  have hsum3 : Summable fun k : {k : ℤ // k ≠ 0} ↦
      |(k.1 : ℝ)| ^ (2 * m + 1 / 2) * modeGradSq D k.1 (xMode (φ 0) k.1) :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (by positivity) (modeGradSq_nonneg D _ _))
      (fun k ↦ by
        have hreg := (hsol.isSingleModeEvolution k.2).reg_ω 0 le_rfl
        have hlo := abs_rpow_half_mul_modeGradSq_le_modeOmegaEnergy hν k.2 hreg.memLp_y_g
          hreg.memLp_dy (φ := xMode (φ 0) k.1)
        rw [Real.rpow_add (abs_pos.mpr (Int.cast_ne_zero.mpr k.2)), mul_assoc]
        exact (mul_le_mul_of_nonneg_left hlo (by positivity)).trans_eq (by ring))
      (hsumE.mul_left (ν ^ (1 / 2 : ℝ)))
  have hP0_le : weightedPlancherelNorm D (fun k ↦ japBracket (k : ℝ) ^ m) (xMode (ω 0)) ≤ N := by
    dsimp [N]; rw [initialOmegaNorm_def]
    have ha := yNorm_nonneg D (zeroModeReal fun x y ↦ (u 0 x y).1)
    have hb := yNorm_nonneg D (fun y ↦ y * dyFun (zeroModeReal (ω 0)) y)
    have hc := mul_nonneg (Real.rpow_nonneg hν.le (1 / 4 : ℝ))
      (weightedPlancherelNorm_nonneg D (fun k ↦ japBracket (k : ℝ) ^ (m - 1 / 4 : ℝ))
        (fun k ↦ dyFun (xMode (ω 0) k)))
    have hd := mul_nonneg (Real.rpow_nonneg hν.le (-(1 / 4 : ℝ)))
      (add_nonneg (nonzeroPlancherelNorm_nonneg D (fun k ↦ |(k : ℝ)| ^ (m + 1 / 4 : ℝ))
          (fun k y ↦ (y : ℂ) * xMode (ω 0) k y))
        (nonzeroGradStreamNorm_nonneg D (m + 1 / 4 : ℝ) (xMode (φ 0))))
    linarith
  have hP1_le : ν ^ (1 / 4 : ℝ) * weightedPlancherelNorm D
      (fun k ↦ japBracket (k : ℝ) ^ (m - 1 / 4 : ℝ)) (fun k ↦ dyFun (xMode (ω 0) k)) ≤ N := by
    dsimp [N]; rw [initialOmegaNorm_def]
    have ha := yNorm_nonneg D (zeroModeReal fun x y ↦ (u 0 x y).1)
    have hb := yNorm_nonneg D (fun y ↦ y * dyFun (zeroModeReal (ω 0)) y)
    have hc := weightedPlancherelNorm_nonneg D (fun k ↦ japBracket (k : ℝ) ^ m) (xMode (ω 0))
    have hd := mul_nonneg (Real.rpow_nonneg hν.le (-(1 / 4 : ℝ)))
      (add_nonneg (nonzeroPlancherelNorm_nonneg D (fun k ↦ |(k : ℝ)| ^ (m + 1 / 4 : ℝ))
          (fun k y ↦ (y : ℂ) * xMode (ω 0) k y))
        (nonzeroGradStreamNorm_nonneg D (m + 1 / 4 : ℝ) (xMode (φ 0))))
    linarith
  have hPy_le : ν ^ (-(1 / 4 : ℝ)) * nonzeroPlancherelNorm D (fun k ↦ |(k : ℝ)| ^ (m + 1 / 4 : ℝ))
      (fun k y ↦ (y : ℂ) * xMode (ω 0) k y) ≤ N := by
    dsimp [N]; rw [initialOmegaNorm_def]
    have ha := yNorm_nonneg D (zeroModeReal fun x y ↦ (u 0 x y).1)
    have hb := yNorm_nonneg D (fun y ↦ y * dyFun (zeroModeReal (ω 0)) y)
    have hc := weightedPlancherelNorm_nonneg D (fun k ↦ japBracket (k : ℝ) ^ m) (xMode (ω 0))
    have hd := mul_nonneg (Real.rpow_nonneg hν.le (1 / 4 : ℝ))
      (weightedPlancherelNorm_nonneg D (fun k ↦ japBracket (k : ℝ) ^ (m - 1 / 4 : ℝ))
        (fun k ↦ dyFun (xMode (ω 0) k)))
    have he := mul_nonneg (Real.rpow_nonneg hν.le (-(1 / 4 : ℝ)))
      (nonzeroGradStreamNorm_nonneg D (m + 1 / 4 : ℝ) (xMode (φ 0)))
    linarith
  have hG_le : ν ^ (-(1 / 4 : ℝ)) * nonzeroGradStreamNorm D (m + 1 / 4 : ℝ) (xMode (φ 0)) ≤ N := by
    dsimp [N]; rw [initialOmegaNorm_def]
    have ha := yNorm_nonneg D (zeroModeReal fun x y ↦ (u 0 x y).1)
    have hb := yNorm_nonneg D (fun y ↦ y * dyFun (zeroModeReal (ω 0)) y)
    have hc := weightedPlancherelNorm_nonneg D (fun k ↦ japBracket (k : ℝ) ^ m) (xMode (ω 0))
    have hd := mul_nonneg (Real.rpow_nonneg hν.le (1 / 4 : ℝ))
      (weightedPlancherelNorm_nonneg D (fun k ↦ japBracket (k : ℝ) ^ (m - 1 / 4 : ℝ))
        (fun k ↦ dyFun (xMode (ω 0) k)))
    have he := mul_nonneg (Real.rpow_nonneg hν.le (-(1 / 4 : ℝ)))
      (nonzeroPlancherelNorm_nonneg D (fun k ↦ |(k : ℝ)| ^ (m + 1 / 4 : ℝ))
        (fun k y ↦ (y : ℂ) * xMode (ω 0) k y))
    linarith
  have hydy_le : yNormSq D (fun y ↦ y * dyFun (zeroModeReal (ω 0)) y) ≤ N ^ 2 := by
    have h1 : yNorm D (fun y ↦ y * dyFun (zeroModeReal (ω 0)) y) ≤ N := by
      dsimp [N]; rw [initialOmegaNorm_def]
      have ha := yNorm_nonneg D (zeroModeReal fun x y ↦ (u 0 x y).1)
      have hc := weightedPlancherelNorm_nonneg D (fun k ↦ japBracket (k : ℝ) ^ m) (xMode (ω 0))
      have hd := mul_nonneg (Real.rpow_nonneg hν.le (1 / 4 : ℝ))
        (weightedPlancherelNorm_nonneg D (fun k ↦ japBracket (k : ℝ) ^ (m - 1 / 4 : ℝ))
          (fun k ↦ dyFun (xMode (ω 0) k)))
      have he := mul_nonneg (Real.rpow_nonneg hν.le (-(1 / 4 : ℝ)))
        (add_nonneg (nonzeroPlancherelNorm_nonneg D (fun k ↦ |(k : ℝ)| ^ (m + 1 / 4 : ℝ))
            (fun k y ↦ (y : ℂ) * xMode (ω 0) k y))
          (nonzeroGradStreamNorm_nonneg D (m + 1 / 4 : ℝ) (xMode (φ 0))))
      linarith
    rw [← sq_yNorm]
    exact pow_le_pow_left₀ (yNorm_nonneg D _) h1 2
  have hω0_eq : xMode (ω 0) 0 = fun y ↦ (zeroModeReal (ω 0) y : ℂ) :=
    funext (xMode_zero_eq_zeroModeReal (ω 0))
  have hdy_eq : dyFun (xMode (ω 0) 0) = fun y ↦ ((dyFun (zeroModeReal (ω 0)) y : ℝ) : ℂ) := by
    rw [hω0_eq]
    exact dyFun_ofReal_zeroMode ((hsol.reg_ω0 hν.ne' le_rfl).diff_g)
  obtain ⟨h0_z, h0_nz⟩ := weightedPlancherelNorm_sq_components (by linarith) hω0_eq hsum0
  obtain ⟨h1_z, h1_nz⟩ := weightedPlancherelNorm_sq_components (p := m - 1 / 4) (by linarith)
    (g₀ := dyFun (zeroModeReal (ω 0))) (gk := fun k ↦ dyFun (xMode (ω 0) k)) hdy_eq hsum1
  have h0_z' : yNormSq D (zeroModeReal (ω 0)) ≤ N ^ 2 :=
    h0_z.trans (pow_le_pow_left₀ (weightedPlancherelNorm_nonneg _ _ _) hP0_le 2)
  have h0_nz' : ∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) * yNormSq D (xMode (ω 0) k.1) ≤
      N ^ 2 := h0_nz.trans (pow_le_pow_left₀ (weightedPlancherelNorm_nonneg _ _ _) hP0_le 2)
  have h1_z' : ν ^ (1 / 2 : ℝ) * yNormSq D (dyFun (zeroModeReal (ω 0))) ≤ N ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left h1_z (Real.rpow_nonneg hν.le (1 / 2 : ℝ))
    refine hmul.trans ?_
    rw [← rpow_quarter_sq_eq_half hν.le, ← mul_pow]
    exact pow_le_pow_left₀
      (mul_nonneg (Real.rpow_nonneg hν.le _) (weightedPlancherelNorm_nonneg _ _ _)) hP1_le 2
  have h1_nz' : ν ^ (1 / 2 : ℝ) * ∑' k : {k : ℤ // k ≠ 0},
      |(k.1 : ℝ)| ^ (2 * (m - 1 / 4 : ℝ)) * yNormSq D (dyFun (xMode (ω 0) k.1)) ≤ N ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left h1_nz (Real.rpow_nonneg hν.le (1 / 2 : ℝ))
    refine hmul.trans ?_
    rw [← rpow_quarter_sq_eq_half hν.le, ← mul_pow]
    exact pow_le_pow_left₀
      (mul_nonneg (Real.rpow_nonneg hν.le _) (weightedPlancherelNorm_nonneg _ _ _)) hP1_le 2
  have h2_nz' := nonzeroPlancherel_y_rpow_sq_le hν hPy_le
  have h3_nz' := nonzeroGradStreamNorm_rpow_sq_le hν hG_le
  have hZ : zeroOmegaEnergy D ν (zeroModeReal (ω 0)) ≤ (5 / 4 : ℝ) * N ^ 2 := by
    rw [zeroOmegaEnergy_def]
    exact zeroScalarEnergy_le_of_bounds h0_z' hydy_le h1_z'
  let S0 := ∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) * yNormSq D (xMode (ω 0) k.1)
  let S1 := ∑' k : {k : ℤ // k ≠ 0},
    |(k.1 : ℝ)| ^ (2 * (m - 1 / 4 : ℝ)) * yNormSq D (dyFun (xMode (ω 0) k.1))
  let S2 := ∑' k : {k : ℤ // k ≠ 0},
    |(k.1 : ℝ)| ^ (2 * m + 1 / 2) * yNormSq D (fun y : ℝ ↦ (y : ℂ) * xMode (ω 0) k.1 y)
  let S3 := ∑' k : {k : ℤ // k ≠ 0},
    |(k.1 : ℝ)| ^ (2 * m + 1 / 2) * modeGradSq D k.1 (xMode (φ 0) k.1)
  have hpt : ∀ k : {k : ℤ // k ≠ 0},
      |(k.1 : ℝ)| ^ (2 * m) * modeOmegaEnergy D ν k.1 (xMode (ω 0) k.1) (xMode (φ 0) k.1) ≤
      (1 / 2 : ℝ) * (|(k.1 : ℝ)| ^ (2 * m) * yNormSq D (xMode (ω 0) k.1)) +
      (3 / 4 : ℝ) * ν ^ (1 / 2 : ℝ) *
        (|(k.1 : ℝ)| ^ (2 * (m - 1 / 4 : ℝ)) * yNormSq D (dyFun (xMode (ω 0) k.1))) +
      (225 / 4 : ℝ) * ν ^ (-(1 / 2 : ℝ)) * (|(k.1 : ℝ)| ^ (2 * m + 1 / 2) *
        yNormSq D (fun y : ℝ ↦ (y : ℂ) * xMode (ω 0) k.1 y)) +
      100 * ν ^ (-(1 / 2 : ℝ)) *
        (|(k.1 : ℝ)| ^ (2 * m + 1 / 2) * modeGradSq D k.1 (xMode (φ 0) k.1)) := fun k ↦ by
    have hk_pos : 0 < |(k.1 : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr k.2)
    have hreg := (hsol.isSingleModeEvolution k.2).reg_ω 0 le_rfl
    have hme := modeOmegaEnergy_le (φ := xMode (φ 0) k.1) hν k.2 hreg.memLp_y_g hreg.memLp_dy
    have hm1 : |(k.1 : ℝ)| ^ (2 * m) * |(k.1 : ℝ)| ^ (-(1 / 2 : ℝ)) =
        |(k.1 : ℝ)| ^ (2 * (m - 1 / 4 : ℝ)) := by
      rw [← Real.rpow_add hk_pos]; congr 1; ring
    have hm2 : |(k.1 : ℝ)| ^ (2 * m) * |(k.1 : ℝ)| ^ (1 / 2 : ℝ) =
        |(k.1 : ℝ)| ^ (2 * m + 1 / 2) := by
      rw [← Real.rpow_add hk_pos]
    calc |(k.1 : ℝ)| ^ (2 * m) * modeOmegaEnergy D ν k.1 (xMode (ω 0) k.1) (xMode (φ 0) k.1)
        ≤ |(k.1 : ℝ)| ^ (2 * m) * ((1 / 2 : ℝ) * yNormSq D (xMode (ω 0) k.1) +
            (3 / 4 : ℝ) * ν ^ (1 / 2 : ℝ) * |(k.1 : ℝ)| ^ (-(1 / 2 : ℝ)) *
              yNormSq D (dyFun (xMode (ω 0) k.1)) +
            (225 / 4 : ℝ) * ν ^ (-(1 / 2 : ℝ)) * |(k.1 : ℝ)| ^ (1 / 2 : ℝ) *
              yNormSq D (fun y ↦ (y : ℂ) * xMode (ω 0) k.1 y) +
            100 * ν ^ (-(1 / 2 : ℝ)) * |(k.1 : ℝ)| ^ (1 / 2 : ℝ) *
              modeGradSq D k.1 (xMode (φ 0) k.1)) :=
          mul_le_mul_of_nonneg_left hme (by positivity)
      _ = (1 / 2 : ℝ) * (|(k.1 : ℝ)| ^ (2 * m) * yNormSq D (xMode (ω 0) k.1)) +
            (3 / 4 : ℝ) * ν ^ (1 / 2 : ℝ) * ((|(k.1 : ℝ)| ^ (2 * m) *
              |(k.1 : ℝ)| ^ (-(1 / 2 : ℝ))) * yNormSq D (dyFun (xMode (ω 0) k.1))) +
            (225 / 4 : ℝ) * ν ^ (-(1 / 2 : ℝ)) * ((|(k.1 : ℝ)| ^ (2 * m) *
              |(k.1 : ℝ)| ^ (1 / 2 : ℝ)) * yNormSq D (fun y ↦ (y : ℂ) * xMode (ω 0) k.1 y)) +
            100 * ν ^ (-(1 / 2 : ℝ)) * ((|(k.1 : ℝ)| ^ (2 * m) * |(k.1 : ℝ)| ^ (1 / 2 : ℝ)) *
              modeGradSq D k.1 (xMode (φ 0) k.1)) := by ring
      _ = _ := by rw [hm1, hm2]
  have hs0' := hsum0.mul_left (1 / 2 : ℝ)
  have hs1' := hsum1.mul_left ((3 / 4 : ℝ) * ν ^ (1 / 2 : ℝ))
  have hs2' := hsum2.mul_left ((225 / 4 : ℝ) * ν ^ (-(1 / 2 : ℝ)))
  have hs3' := hsum3.mul_left (100 * ν ^ (-(1 / 2 : ℝ)))
  have hNZ : nonzeroOmegaEnergy D ν μ m δ₀ 0 (xMode (ω 0)) (xMode (φ 0)) ≤
      (1 / 2 : ℝ) * S0 + (3 / 4 : ℝ) * (ν ^ (1 / 2 : ℝ) * S1) +
        (225 / 4 : ℝ) * (ν ^ (-(1 / 2 : ℝ)) * S2) + 100 * (ν ^ (-(1 / 2 : ℝ)) * S3) := by
    rw [nonzeroOmegaEnergy_def, mul_zero, Real.exp_zero, one_mul]
    refine (hsumE.tsum_mono (((hs0'.add hs1').add hs2').add hs3') hpt).trans_eq ?_
    rw [((hs0'.add hs1').add hs2').tsum_add hs3', (hs0'.add hs1').tsum_add hs2',
      hs0'.tsum_add hs1', tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_mul_left]
    dsimp [S0, S1, S2, S3]
    ring
  have hNZ' : nonzeroOmegaEnergy D ν μ m δ₀ 0 (xMode (ω 0)) (xMode (φ 0)) ≤
      (1 / 2 + 3 / 4 + 225 / 4 + 100 : ℝ) * N ^ 2 := by
    calc nonzeroOmegaEnergy D ν μ m δ₀ 0 (xMode (ω 0)) (xMode (φ 0))
        ≤ (1 / 2 : ℝ) * S0 + (3 / 4 : ℝ) * (ν ^ (1 / 2 : ℝ) * S1) +
            (225 / 4 : ℝ) * (ν ^ (-(1 / 2 : ℝ)) * S2) +
            100 * (ν ^ (-(1 / 2 : ℝ)) * S3) := hNZ
      _ ≤ (1 / 2 : ℝ) * N ^ 2 + (3 / 4 : ℝ) * N ^ 2 +
            (225 / 4 : ℝ) * N ^ 2 + 100 * N ^ 2 := by gcongr
      _ = (1 / 2 + 3 / 4 + 225 / 4 + 100 : ℝ) * N ^ 2 := by ring
  rw [totalOmegaEnergy_def, integral_Icc_zero_self, mul_zero, add_zero]
  have hsq_nn : 0 ≤ N ^ 2 := sq_nonneg N
  dsimp only [N] at hZ hNZ' hsq_nn
  linarith

theorem totalThetaEnergy_zero_le {D : VerticalDomain} {ν μ m δ₀ : ℝ}
    (hμ : 0 < μ) (hm : 1 / 2 < m)
    {u : ℝ → Torus2Pi → ℝ → ℝ × ℝ} {ω φ θ : ℝ → Torus2Pi → ℝ → ℝ}
    (hsol : IsPoiseuilleNSBSolution D ν μ m u ω φ θ) :
    totalThetaEnergy D ν μ m δ₀ (fun s ↦ zeroModeReal (θ s)) (fun s ↦ xMode (θ s)) 0 ≤
      2 * (initialThetaNorm D μ m (zeroModeReal (θ 0)) (xMode (θ 0))) ^ 2 := by
  let N := initialThetaNorm D μ m (zeroModeReal (θ 0)) (xMode (θ 0))
  have hsumE := summable_modeThetaEnergy_of_dissipation hsol hμ le_rfl
  have hsum0 : Summable fun k : {k : ℤ // k ≠ 0} ↦
      |(k.1 : ℝ)| ^ (2 * m) * yNormSq D (xMode (θ 0) k.1) :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (by positivity) (yNormSq_nonneg D _))
      (fun k ↦ by
        have hreg := (hsol.isSingleModeEvolution k.2).reg_θ 0 le_rfl
        have hlo := yNormSq_le_two_mul_modeThetaEnergy_of_memLp hμ k.2 hreg.memLp_y_g hreg.memLp_dy
        exact (mul_le_mul_of_nonneg_left hlo (by positivity)).trans_eq (by ring))
      (hsumE.mul_left 2)
  have hsum1 : Summable fun k : {k : ℤ // k ≠ 0} ↦
      |(k.1 : ℝ)| ^ (2 * (m - 1 / 4 : ℝ)) * yNormSq D (dyFun (xMode (θ 0) k.1)) :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (by positivity) (yNormSq_nonneg D _))
      (fun k ↦ by
        have hreg := (hsol.isSingleModeEvolution k.2).reg_θ 0 le_rfl
        have hlo := yNormSq_dyFun_le_modeThetaEnergy hμ k.2 hreg.memLp_y_g hreg.memLp_dy
        rw [show (2 * (m - 1 / 4 : ℝ)) = 2 * m + -(1 / 2 : ℝ) by ring,
          Real.rpow_add (abs_pos.mpr (Int.cast_ne_zero.mpr k.2)), mul_assoc]
        exact (mul_le_mul_of_nonneg_left hlo (by positivity)).trans_eq (by ring))
      (hsumE.mul_left ((2 : ℝ) ^ 9 * μ ^ (-(1 / 2 : ℝ))))
  have hsum2 : Summable fun k : {k : ℤ // k ≠ 0} ↦
      |(k.1 : ℝ)| ^ (2 * m + 1 / 2) * yNormSq D (fun y : ℝ ↦ (y : ℂ) * xMode (θ 0) k.1 y) :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (by positivity) (yNormSq_nonneg D _))
      (fun k ↦ by
        have hreg := (hsol.isSingleModeEvolution k.2).reg_θ 0 le_rfl
        have hlo := yNormSq_y_le_modeThetaEnergy hμ k.2 hreg.memLp_y_g hreg.memLp_dy
        rw [Real.rpow_add (abs_pos.mpr (Int.cast_ne_zero.mpr k.2)), mul_assoc]
        exact (mul_le_mul_of_nonneg_left hlo (by positivity)).trans_eq (by ring))
      (hsumE.mul_left ((2 : ℝ) ^ 11 * μ ^ (1 / 2 : ℝ)))
  have hP0_le : weightedPlancherelNorm D (fun k ↦ japBracket (k : ℝ) ^ m) (xMode (θ 0)) ≤ N := by
    dsimp [N]; rw [initialThetaNorm_def]
    have ha := yNorm_nonneg D (fun y ↦ y * dyFun (zeroModeReal (θ 0)) y)
    have hb := mul_nonneg (Real.rpow_nonneg hμ.le (1 / 4 : ℝ))
      (weightedPlancherelNorm_nonneg D (fun k ↦ japBracket (k : ℝ) ^ (m - 1 / 4 : ℝ))
        (fun k ↦ dyFun (xMode (θ 0) k)))
    have hc := mul_nonneg (Real.rpow_nonneg hμ.le (-(1 / 4 : ℝ)))
      (nonzeroPlancherelNorm_nonneg D (fun k ↦ |(k : ℝ)| ^ (m + 1 / 4 : ℝ))
        (fun k y ↦ (y : ℂ) * xMode (θ 0) k y))
    linarith
  have hP1_le : μ ^ (1 / 4 : ℝ) * weightedPlancherelNorm D
      (fun k ↦ japBracket (k : ℝ) ^ (m - 1 / 4 : ℝ)) (fun k ↦ dyFun (xMode (θ 0) k)) ≤ N := by
    dsimp [N]; rw [initialThetaNorm_def]
    have ha := yNorm_nonneg D (fun y ↦ y * dyFun (zeroModeReal (θ 0)) y)
    have hb := weightedPlancherelNorm_nonneg D (fun k ↦ japBracket (k : ℝ) ^ m) (xMode (θ 0))
    have hc := mul_nonneg (Real.rpow_nonneg hμ.le (-(1 / 4 : ℝ)))
      (nonzeroPlancherelNorm_nonneg D (fun k ↦ |(k : ℝ)| ^ (m + 1 / 4 : ℝ))
        (fun k y ↦ (y : ℂ) * xMode (θ 0) k y))
    linarith
  have hPy_le : μ ^ (-(1 / 4 : ℝ)) * nonzeroPlancherelNorm D (fun k ↦ |(k : ℝ)| ^ (m + 1 / 4 : ℝ))
      (fun k y ↦ (y : ℂ) * xMode (θ 0) k y) ≤ N := by
    dsimp [N]; rw [initialThetaNorm_def]
    have ha := yNorm_nonneg D (fun y ↦ y * dyFun (zeroModeReal (θ 0)) y)
    have hb := weightedPlancherelNorm_nonneg D (fun k ↦ japBracket (k : ℝ) ^ m) (xMode (θ 0))
    have hc := mul_nonneg (Real.rpow_nonneg hμ.le (1 / 4 : ℝ))
      (weightedPlancherelNorm_nonneg D (fun k ↦ japBracket (k : ℝ) ^ (m - 1 / 4 : ℝ))
        (fun k ↦ dyFun (xMode (θ 0) k)))
    linarith
  have hydy_le : yNormSq D (fun y ↦ y * dyFun (zeroModeReal (θ 0)) y) ≤ N ^ 2 := by
    have h1 : yNorm D (fun y ↦ y * dyFun (zeroModeReal (θ 0)) y) ≤ N := by
      dsimp [N]; rw [initialThetaNorm_def]
      have ha := weightedPlancherelNorm_nonneg D (fun k ↦ japBracket (k : ℝ) ^ m) (xMode (θ 0))
      have hb := mul_nonneg (Real.rpow_nonneg hμ.le (1 / 4 : ℝ))
        (weightedPlancherelNorm_nonneg D (fun k ↦ japBracket (k : ℝ) ^ (m - 1 / 4 : ℝ))
          (fun k ↦ dyFun (xMode (θ 0) k)))
      have hc := mul_nonneg (Real.rpow_nonneg hμ.le (-(1 / 4 : ℝ)))
        (nonzeroPlancherelNorm_nonneg D (fun k ↦ |(k : ℝ)| ^ (m + 1 / 4 : ℝ))
          (fun k y ↦ (y : ℂ) * xMode (θ 0) k y))
      linarith
    rw [← sq_yNorm]
    exact pow_le_pow_left₀ (yNorm_nonneg D _) h1 2
  have hθ0_eq : xMode (θ 0) 0 = fun y ↦ (zeroModeReal (θ 0) y : ℂ) :=
    funext (xMode_zero_eq_zeroModeReal (θ 0))
  have hdy_eq : dyFun (xMode (θ 0) 0) = fun y ↦ ((dyFun (zeroModeReal (θ 0)) y : ℝ) : ℂ) := by
    rw [hθ0_eq]
    exact dyFun_ofReal_zeroMode ((hsol.reg_θ0 hμ.ne' le_rfl).diff_g)
  obtain ⟨h0_z, h0_nz⟩ := weightedPlancherelNorm_sq_components (by linarith) hθ0_eq hsum0
  obtain ⟨h1_z, h1_nz⟩ := weightedPlancherelNorm_sq_components (p := m - 1 / 4) (by linarith)
    (g₀ := dyFun (zeroModeReal (θ 0))) (gk := fun k ↦ dyFun (xMode (θ 0) k)) hdy_eq hsum1
  have h0_z' : yNormSq D (zeroModeReal (θ 0)) ≤ N ^ 2 :=
    h0_z.trans (pow_le_pow_left₀ (weightedPlancherelNorm_nonneg _ _ _) hP0_le 2)
  have h0_nz' : ∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) * yNormSq D (xMode (θ 0) k.1) ≤
      N ^ 2 := h0_nz.trans (pow_le_pow_left₀ (weightedPlancherelNorm_nonneg _ _ _) hP0_le 2)
  have h1_z' : μ ^ (1 / 2 : ℝ) * yNormSq D (dyFun (zeroModeReal (θ 0))) ≤ N ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left h1_z (Real.rpow_nonneg hμ.le (1 / 2 : ℝ))
    refine hmul.trans ?_
    rw [← rpow_quarter_sq_eq_half hμ.le, ← mul_pow]
    exact pow_le_pow_left₀
      (mul_nonneg (Real.rpow_nonneg hμ.le _) (weightedPlancherelNorm_nonneg _ _ _)) hP1_le 2
  have h1_nz' : μ ^ (1 / 2 : ℝ) * ∑' k : {k : ℤ // k ≠ 0},
      |(k.1 : ℝ)| ^ (2 * (m - 1 / 4 : ℝ)) * yNormSq D (dyFun (xMode (θ 0) k.1)) ≤ N ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left h1_nz (Real.rpow_nonneg hμ.le (1 / 2 : ℝ))
    refine hmul.trans ?_
    rw [← rpow_quarter_sq_eq_half hμ.le, ← mul_pow]
    exact pow_le_pow_left₀
      (mul_nonneg (Real.rpow_nonneg hμ.le _) (weightedPlancherelNorm_nonneg _ _ _)) hP1_le 2
  have h2_nz' := nonzeroPlancherel_y_rpow_sq_le hμ hPy_le
  have hZ : zeroThetaEnergy D μ (zeroModeReal (θ 0)) ≤ (5 / 4 : ℝ) * N ^ 2 := by
    rw [zeroThetaEnergy_def]
    exact zeroScalarEnergy_le_of_bounds h0_z' hydy_le h1_z'
  let S0 := ∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) * yNormSq D (xMode (θ 0) k.1)
  let S1 := ∑' k : {k : ℤ // k ≠ 0},
    |(k.1 : ℝ)| ^ (2 * (m - 1 / 4 : ℝ)) * yNormSq D (dyFun (xMode (θ 0) k.1))
  let S2 := ∑' k : {k : ℤ // k ≠ 0},
    |(k.1 : ℝ)| ^ (2 * m + 1 / 2) * yNormSq D (fun y : ℝ ↦ (y : ℂ) * xMode (θ 0) k.1 y)
  have hpt : ∀ k : {k : ℤ // k ≠ 0},
      |(k.1 : ℝ)| ^ (2 * m) * modeThetaEnergy D μ k.1 (xMode (θ 0) k.1) ≤
      (1 / 2 : ℝ) * (|(k.1 : ℝ)| ^ (2 * m) * yNormSq D (xMode (θ 0) k.1)) +
      (2 : ℝ) ^ (-7 : ℤ) * μ ^ (1 / 2 : ℝ) *
        (|(k.1 : ℝ)| ^ (2 * (m - 1 / 4 : ℝ)) * yNormSq D (dyFun (xMode (θ 0) k.1))) +
      (2 : ℝ) ^ (-9 : ℤ) * μ ^ (-(1 / 2 : ℝ)) * (|(k.1 : ℝ)| ^ (2 * m + 1 / 2) *
        yNormSq D (fun y : ℝ ↦ (y : ℂ) * xMode (θ 0) k.1 y)) := fun k ↦ by
    have hk_pos : 0 < |(k.1 : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr k.2)
    have hreg := (hsol.isSingleModeEvolution k.2).reg_θ 0 le_rfl
    have hme := modeThetaEnergy_le hμ k.2 hreg.memLp_y_g hreg.memLp_dy
    have hm1 : |(k.1 : ℝ)| ^ (2 * m) * |(k.1 : ℝ)| ^ (-(1 / 2 : ℝ)) =
        |(k.1 : ℝ)| ^ (2 * (m - 1 / 4 : ℝ)) := by
      rw [← Real.rpow_add hk_pos]; congr 1; ring
    have hm2 : |(k.1 : ℝ)| ^ (2 * m) * |(k.1 : ℝ)| ^ (1 / 2 : ℝ) =
        |(k.1 : ℝ)| ^ (2 * m + 1 / 2) := by
      rw [← Real.rpow_add hk_pos]
    calc |(k.1 : ℝ)| ^ (2 * m) * modeThetaEnergy D μ k.1 (xMode (θ 0) k.1)
        ≤ |(k.1 : ℝ)| ^ (2 * m) * ((1 / 2 : ℝ) * yNormSq D (xMode (θ 0) k.1) +
            (2 : ℝ) ^ (-7 : ℤ) * μ ^ (1 / 2 : ℝ) * |(k.1 : ℝ)| ^ (-(1 / 2 : ℝ)) *
              yNormSq D (dyFun (xMode (θ 0) k.1)) +
            (2 : ℝ) ^ (-9 : ℤ) * μ ^ (-(1 / 2 : ℝ)) * |(k.1 : ℝ)| ^ (1 / 2 : ℝ) *
              yNormSq D (fun y ↦ (y : ℂ) * xMode (θ 0) k.1 y)) :=
          mul_le_mul_of_nonneg_left hme (by positivity)
      _ = (1 / 2 : ℝ) * (|(k.1 : ℝ)| ^ (2 * m) * yNormSq D (xMode (θ 0) k.1)) +
            (2 : ℝ) ^ (-7 : ℤ) * μ ^ (1 / 2 : ℝ) * ((|(k.1 : ℝ)| ^ (2 * m) *
              |(k.1 : ℝ)| ^ (-(1 / 2 : ℝ))) * yNormSq D (dyFun (xMode (θ 0) k.1))) +
            (2 : ℝ) ^ (-9 : ℤ) * μ ^ (-(1 / 2 : ℝ)) * ((|(k.1 : ℝ)| ^ (2 * m) *
              |(k.1 : ℝ)| ^ (1 / 2 : ℝ)) * yNormSq D (fun y ↦ (y : ℂ) * xMode (θ 0) k.1 y)) := by
          ring
      _ = _ := by rw [hm1, hm2]
  have hs0' := hsum0.mul_left (1 / 2 : ℝ)
  have hs1' := hsum1.mul_left ((2 : ℝ) ^ (-7 : ℤ) * μ ^ (1 / 2 : ℝ))
  have hs2' := hsum2.mul_left ((2 : ℝ) ^ (-9 : ℤ) * μ ^ (-(1 / 2 : ℝ)))
  have hNZ : nonzeroThetaEnergy D ν μ m δ₀ 0 (xMode (θ 0)) ≤
      (1 / 2 : ℝ) * S0 + (2 : ℝ) ^ (-7 : ℤ) * (μ ^ (1 / 2 : ℝ) * S1) +
        (2 : ℝ) ^ (-9 : ℤ) * (μ ^ (-(1 / 2 : ℝ)) * S2) := by
    rw [nonzeroThetaEnergy_def, mul_zero, Real.exp_zero, one_mul]
    refine (hsumE.tsum_mono ((hs0'.add hs1').add hs2') hpt).trans_eq ?_
    rw [(hs0'.add hs1').tsum_add hs2', hs0'.tsum_add hs1',
      tsum_mul_left, tsum_mul_left, tsum_mul_left]
    dsimp [S0, S1, S2]
    ring
  have h27 : (2 : ℝ) ^ (-7 : ℤ) ≤ 1 / 128 := by norm_num
  have h29 : (2 : ℝ) ^ (-9 : ℤ) ≤ 1 / 512 := by norm_num
  have hS1_nn : 0 ≤ μ ^ (1 / 2 : ℝ) * S1 := mul_nonneg (by positivity) (tsum_nonneg fun k ↦
    mul_nonneg (by positivity) (yNormSq_nonneg D _))
  have hS2_nn : 0 ≤ μ ^ (-(1 / 2 : ℝ)) * S2 := mul_nonneg (by positivity) (tsum_nonneg fun k ↦
    mul_nonneg (by positivity) (yNormSq_nonneg D _))
  have hNZ' : nonzeroThetaEnergy D ν μ m δ₀ 0 (xMode (θ 0)) ≤
      (1 / 2 + 1 / 128 + 1 / 512 : ℝ) * N ^ 2 := by
    calc nonzeroThetaEnergy D ν μ m δ₀ 0 (xMode (θ 0))
        ≤ (1 / 2 : ℝ) * S0 + (2 : ℝ) ^ (-7 : ℤ) * (μ ^ (1 / 2 : ℝ) * S1) +
            (2 : ℝ) ^ (-9 : ℤ) * (μ ^ (-(1 / 2 : ℝ)) * S2) := hNZ
      _ ≤ (1 / 2 : ℝ) * N ^ 2 + (1 / 128 : ℝ) * N ^ 2 + (1 / 512 : ℝ) * N ^ 2 := by gcongr
      _ = (1 / 2 + 1 / 128 + 1 / 512 : ℝ) * N ^ 2 := by ring
  rw [totalThetaEnergy_def, integral_Icc_zero_self, mul_zero, add_zero]
  have hsq_nn : 0 ≤ N ^ 2 := sq_nonneg N
  dsimp only [N] at hZ hNZ' hsq_nn
  linarith

theorem channelOmegaEnergy_zero_le {ν μ m δ₀ : ℝ} (hν : 0 < ν) (hm : 1 / 2 < m)
    {u : ℝ → Torus2Pi → ℝ → ℝ × ℝ} {ω φ θ : ℝ → Torus2Pi → ℝ → ℝ}
    (hsol : IsPoiseuilleNSBSolution .channel ν μ m u ω φ θ) :
    channelOmegaEnergy ν μ m δ₀ (fun s ↦ zeroModeReal (ω s))
        (fun s ↦ xMode (ω s)) (fun s ↦ xMode (φ s)) 0 ≤
      200 * (initialOmegaNorm .channel ν m (zeroModeReal fun x y ↦ (u 0 x y).1)
        (zeroModeReal (ω 0)) (xMode (ω 0)) (xMode (φ 0))) ^ 2 := by
  rw [channelOmegaEnergy_zero_eq]
  exact totalOmegaEnergy_zero_le hν hm hsol

theorem channelThetaEnergySharp_zero_le {ν μ m δ₀ : ℝ} (hμ : 0 < μ) (hm : 1 / 2 < m)
    {u : ℝ → Torus2Pi → ℝ → ℝ × ℝ} {ω φ θ : ℝ → Torus2Pi → ℝ → ℝ}
    (hsol : IsPoiseuilleNSBSolution .channel ν μ m u ω φ θ) :
    channelThetaEnergySharp ν μ m δ₀ (fun s ↦ zeroModeReal (θ s)) (fun s ↦ xMode (θ s)) 0 ≤
      2 * (initialThetaNorm .channel μ m (zeroModeReal (θ 0)) (xMode (θ 0))) ^ 2 := by
  rw [channelThetaEnergySharp_zero_eq]
  exact totalThetaEnergy_zero_le hμ hm hsol

end Papers.arxiv_2610_07598
