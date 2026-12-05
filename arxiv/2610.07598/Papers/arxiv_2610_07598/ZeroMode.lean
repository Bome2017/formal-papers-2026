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

public import Papers.arxiv_2610_07598.ZeroModeConvective

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Zero-Mode Energy Estimates (Propositions 2.1 and 2.3)

Complete proofs of Proposition 2.1 (`\eqref{2.13a}`–`\eqref{2.15}`) on all three vertical domains
`D ∈ {ℝ, [0, ∞), [-1, 1]}` and Proposition 2.3 (`\eqref{2.23}`–`\eqref{2.25}`) on the finite
channel `[-1, 1]` for Nangao Zhang, *Stability threshold of the Poiseuille flow in 2D Navier-Stokes
Boussinesq equations* (`arXiv:2610.07598`, `arXiv:2610.07598v1`), under standard Lean axioms.

## Main declarations

* `prop2_1_u01`, `prop2_1_omega`, `prop2_1_theta`: Proposition 2.1 (`\eqref{2.13a}`–`\eqref{2.15}`).
* `prop2_3_u01`, `prop2_3_omega`, `prop2_3_omega_literal`, `prop2_3_theta`,
  `prop2_3_theta_literal`: Proposition 2.3 (`\eqref{2.23}`–`\eqref{2.25}`).

## Source correspondence

Corresponds to `arXiv:2610.07598v1`, Section 2 (Propositions 2.1 and 2.3) and Section 3
(`\eqref{zero}`, `\eqref{3.2}`–`\eqref{3.10}`).
-/

public section

namespace Papers.arxiv_2610_07598

open MeasureTheory Set Complex Filter

private theorem tsum_le_exp_mul {ν μ m δ₀ t : ℝ} (hν : 0 ≤ ν) (hμ : 0 ≤ μ) (hδ₀ : 0 ≤ δ₀)
    (ht : 0 ≤ t) {G : ℤ → ℝ} (hG : ∀ k ≠ 0, 0 ≤ G k) :
    ∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) * G k.1 ≤
      Real.exp (2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) *
        ∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) * G k.1 :=
  le_mul_of_one_le_left (tsum_nonneg fun k ↦ mul_nonneg (by positivity) (hG k.1 k.2))
    (exp_weight_ge_one hν hμ hδ₀ ht)

/-- Proposition 2.1 (`\eqref{2.13a}`): zero-mode velocity energy balance on `[0, ∞)` across
all three vertical domains `D`. -/
theorem prop2_1_u01 {D : VerticalDomain} {ν μ m δ₀ : ℝ}
    {u : ℝ → Torus2Pi → ℝ → ℝ × ℝ} {ω φ θ : ℝ → Torus2Pi → ℝ → ℝ}
    (hsol : IsPoiseuilleNSBSolution D ν μ m u ω φ θ)
    (hν : 0 < ν) (hμ : 0 ≤ μ) (hm : 0 ≤ m) (hδ₀ : 0 ≤ δ₀) {t : ℝ} (ht : 0 ≤ t) :
    ∃ S₀ : ℝ,
      HasDerivWithinAt
        (fun s ↦ yNormSq D (zeroModeReal fun x y ↦ (u s x y).1)) S₀ (Set.Ici 0) t ∧
      S₀ + ν * yNormSq D (dyFun (zeroModeReal fun x y ↦ (u t x y).1)) ≤
        4 * Real.sqrt (zeroOmegaEnergy D ν (zeroModeReal (ω t))) *
          nonzeroOmegaDissipation D ν μ m δ₀ t (xMode (ω t)) (xMode (φ t)) := by
  let u₀₁ : ℝ → ℝ → ℝ := fun s ↦ zeroModeReal (fun x y ↦ (u s x y).1)
  let A : ℝ → ℝ := fun y ↦ (modeAdvect (xMode (φ t)) (fun l ↦ dyFun (xMode (φ t) l)) 0 y).re
  let dt_u : ℝ → ℝ := fun y ↦ deriv (fun s ↦ u₀₁ s y) t
  refine ⟨2 * ∫ y, u₀₁ t y * dt_u y ∂D.measure, hsol.time_u01.hasDerivWithinAt_yNormSq ht, ?_⟩
  have hu_mem : MemLp (u₀₁ t) 2 D.measure := hsol.memLp_u01 t ht
  have hu_diff : Differentiable ℝ (u₀₁ t) := hsol.diff_u01 ht
  have hω0_reg := hsol.reg_ω0 hν.ne' ht
  have hdy_eq : ∀ y ∈ D.domainSet, dyFun (u₀₁ t) y = -zeroModeReal (ω t) y :=
    fun _ hy ↦ hsol.dy_u01_eq_neg_ω0 ht hy
  have hdy_mem : MemLp (dyFun (u₀₁ t)) 2 D.measure := hω0_reg.memLp_g.neg.ae_eq
    (VerticalDomain.measure_def D ▸
      (ae_restrict_mem D.measurableSet_domainSet).mono fun y hy ↦ (hdy_eq y hy).symm)
  have hdy_diff : Differentiable ℝ (dyFun (u₀₁ t)) :=
    hsol.smooth_u1.differentiable_dyFun_zeroModeReal ht
  have hdyy_eq : ∀ y ∈ D.domainSet, dyyFun (u₀₁ t) y = -dyFun (zeroModeReal (ω t)) y :=
    fun y hy ↦ by
      have h1 := deriv_eq_of_eqOn_domainSet_real D hdy_diff hω0_reg.diff_g.neg hdy_eq hy
      rw [← dyFun_dyFun, dyFun_apply, h1, dyFun_apply]
      exact (hω0_reg.diff_g y).hasDerivAt.neg.deriv
  have hdyy_mem : MemLp (dyyFun (u₀₁ t)) 2 D.measure := hω0_reg.memLp_dy.neg.ae_eq
    (VerticalDomain.measure_def D ▸
      (ae_restrict_mem D.measurableSet_domainSet).mono fun y hy ↦ (hdyy_eq y hy).symm)
  have hflux := hsol.flux_u t ht
  have hdt_eq : ∀ y ∈ D.domainSet, dt_u y = ν * dyyFun (u₀₁ t) y + A y := fun y hy ↦ by
    have h := hsol.u01_eq ht hy; dsimp only [dt_u, u₀₁, A] at h ⊢; linarith
  have hc : ∫ y, u₀₁ t y * dt_u y ∂D.measure =
      -ν * yNormSq D (dyFun (u₀₁ t)) + ∫ y, u₀₁ t y * A y ∂D.measure := by
    have hcon : ∫ y, u₀₁ t y * dt_u y ∂D.measure =
        ∫ y, (ν * (u₀₁ t y * dyyFun (u₀₁ t) y) + u₀₁ t y * A y) ∂D.measure := by
      rw [VerticalDomain.measure_def]
      exact setIntegral_congr_fun D.measurableSet_domainSet fun y hy ↦ by rw [hdt_eq y hy]; ring
    have hibp := integral_dyFun_mul_eq_neg hu_diff hdy_diff hu_mem hdy_mem hdy_mem
      (dyFun_dyFun (u₀₁ t) ▸ hdyy_mem) fun y hy ↦ Or.inr (hsol.bdry_dy_u01 ht hy)
    have hsq : ∫ y, dyFun (u₀₁ t) y * dyFun (u₀₁ t) y ∂D.measure = yNormSq D (dyFun (u₀₁ t)) := by
      rw [yNormSq_def]; congr 1; ext y; rw [Real.norm_eq_abs, sq_abs, sq]
    rw [dyFun_dyFun] at hibp
    rw [hcon, integral_add ((integrable_mul_of_memLp_real hu_mem hdyy_mem).const_mul ν)
      (integrable_mul_of_memLp_real hu_mem hflux.memLp_advect), integral_const_mul,
      (by linarith [hibp, hsq] : ∫ y, u₀₁ t y * dyyFun (u₀₁ t) y ∂D.measure =
        -yNormSq D (dyFun (u₀₁ t)))]; dsimp only [A]; ring
  have hibp_A := yInner_modeAdvect_zero hflux hu_diff hu_mem hdy_mem
    fun l _ y hy ↦ xMode_eq_zero_of_forall_zero (fun x ↦ hsol.bdry_φ t x y hy) l
  have hreg_φ : ∀ k : ℤ, k ≠ 0 → ModeProfileRegular D (xMode (φ t) k) := fun k hk ↦
    (hsol.isSingleModeEvolution hk).reg_φ t ht
  let G : {l : ℤ // l ≠ 0} → ℝ := fun l ↦
    Real.sqrt (|(l.1 : ℝ)| ^ (2 * m + 1) * modeGradSq D l.1 (xMode (φ t) l.1))
  have hpt : ∀ l : {l : ℤ // l ≠ 0}, G l ^ 2 ≤
      |(l.1 : ℝ)| ^ (2 * m) * modeOmegaDissipation D ν l.1 (xMode (ω t) l.1) (xMode (φ t) l.1) :=
    fun l ↦ by
      have hk_pos : 0 < |(l.1 : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr l.2)
      dsimp only [G]
      rw [Real.sq_sqrt (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (modeGradSq_nonneg D _ _)),
        Real.rpow_add hk_pos, Real.rpow_one, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (modeOmegaDissipation_lower_phi hν.le (xMode (ω t) l.1) (xMode (φ t) l.1))
        (Real.rpow_nonneg (abs_nonneg _) _)
  have hG_sum : Summable fun l ↦ G l ^ 2 := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hpt
    (hsol.summable_modeOmegaDissipation t ht)
  have hG_tsum : ∑' l : {l : ℤ // l ≠ 0}, G l ^ 2 ≤
      nonzeroOmegaDissipation D ν μ m δ₀ t (xMode (ω t)) (xMode (φ t)) := by
    rw [nonzeroOmegaDissipation_def]
    exact (Summable.tsum_mono hG_sum (hsol.summable_modeOmegaDissipation t ht) hpt).trans
      (tsum_le_exp_mul hν.le hμ hδ₀ ht
        (G := fun k ↦ modeOmegaDissipation D ν k (xMode (ω t) k) (xMode (φ t) k))
        fun k _ ↦ modeOmegaDissipation_nonneg hν.le k (xMode (ω t) k) (xMode (φ t) k))
  have hcs := tsum_flux_single_bound hdy_mem
    (fun l ↦ memLp_top_of_memLp_dy (hreg_φ l.1 l.2).diff_g (hreg_φ l.1 l.2).memLp_g
      (hreg_φ l.1 l.2).memLp_dy)
    (fun l ↦ (hreg_φ (-l.1) (neg_ne_zero.mpr l.2)).memLp_dy)
    (summable_zeroFluxTerm hflux) (A := G) (B := G)
    (fun l ↦ by
      have hbd := abs_mul_ySupNorm_mul_yNorm_dyFun_le l.2 (hreg_φ l.1 l.2)
      rw [← yNorm_dyFun_xMode_neg D (φ t) l.1] at hbd
      have hk_pos : 0 < |(l.1 : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr l.2)
      have hnn : 0 ≤ |(l.1 : ℝ)| ^ (2 * m + 1) * modeGradSq D l.1 (xMode (φ t) l.1) :=
        mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (modeGradSq_nonneg D _ _)
      refine hbd.trans ?_
      dsimp only [G]; rw [Real.mul_self_sqrt hnn]
      calc |(l.1 : ℝ)| * modeGradSq D l.1 (xMode (φ t) l.1)
          ≤ |(l.1 : ℝ)| ^ (2 * m) * (|(l.1 : ℝ)| * modeGradSq D l.1 (xMode (φ t) l.1)) :=
            le_mul_of_one_le_left (mul_nonneg (abs_nonneg _) (modeGradSq_nonneg D _ _))
              (Real.one_le_rpow (by exact_mod_cast Int.one_le_abs l.2) (by linarith))
        _ = _ := by rw [Real.rpow_add hk_pos, Real.rpow_one]; ring)
    (fun _ ↦ Real.sqrt_nonneg _) (fun _ ↦ Real.sqrt_nonneg _) hG_sum hG_sum
  have hflux_le : |∫ y, u₀₁ t y * A y ∂D.measure| ≤ yNorm D (dyFun (u₀₁ t)) *
      nonzeroOmegaDissipation D ν μ m δ₀ t (xMode (ω t)) (xMode (φ t)) := by
    rw [hibp_A, abs_neg]; simp only [zeroFluxPrim_def]
    refine hcs.trans (mul_le_mul_of_nonneg_left ?_ (yNorm_nonneg D _))
    rw [Real.mul_self_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _)]; exact hG_tsum
  have hdy_u_le : yNorm D (dyFun (u₀₁ t)) ≤
      Real.sqrt 2 * Real.sqrt (zeroOmegaEnergy D ν (zeroModeReal (ω t))) := by
    have hnorm : yNorm D (dyFun (u₀₁ t)) = yNorm D (zeroModeReal (ω t)) := by
      rw [yNorm_def, yNorm_def, yNormSq_def, yNormSq_def, VerticalDomain.measure_def]
      exact congrArg Real.sqrt (setIntegral_congr_fun D.measurableSet_domainSet fun y hy ↦ by
        rw [hdy_eq y hy, norm_neg])
    rw [hnorm, ← Real.sqrt_mul zero_le_two, yNorm_def]; refine Real.sqrt_le_sqrt ?_
    rw [zeroOmegaEnergy_def]
    have h1 : yNormSq D (zeroModeReal (ω t)) ≤
        2 * ((1 / 4 : ℝ) * (2 * yNormSq D (zeroModeReal (ω t)))) := by
      linarith [yNormSq_nonneg D (zeroModeReal (ω t))]
    have h2 : (1 / 4 : ℝ) * (2 * yNormSq D (zeroModeReal (ω t))) ≤
        (1 / 4 : ℝ) * (2 * yNormSq D (zeroModeReal (ω t)) +
          yNormSq D (fun y ↦ y * dyFun (zeroModeReal (ω t)) y) +
          2 * ν ^ (1 / 2 : ℝ) * yNormSq D (dyFun (zeroModeReal (ω t)))) :=
      mul_le_mul_of_nonneg_left
        (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg le_rfl (yNormSq_nonneg D _))
          (mul_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg hν.le _)) (yNormSq_nonneg D _)))
        (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 zero_le_two)
  have h2rt2 : 2 * Real.sqrt 2 ≤ 4 := by nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2]
  have hD_nn : 0 ≤ nonzeroOmegaDissipation D ν μ m δ₀ t (xMode (ω t)) (xMode (φ t)) :=
    nonzeroOmegaDissipation_nonneg hν.le (xMode (ω t)) (xMode (φ t))
  calc 2 * ∫ y, u₀₁ t y * dt_u y ∂D.measure + ν * yNormSq D (dyFun (u₀₁ t))
      = -ν * yNormSq D (dyFun (u₀₁ t)) + 2 * ∫ y, u₀₁ t y * A y ∂D.measure := by rw [hc]; ring
    _ ≤ 2 * |∫ y, u₀₁ t y * A y ∂D.measure| := by
        linarith [le_abs_self (∫ y, u₀₁ t y * A y ∂D.measure),
          mul_nonneg hν.le (yNormSq_nonneg D (dyFun (u₀₁ t)))]
    _ ≤ 2 * (yNorm D (dyFun (u₀₁ t)) *
          nonzeroOmegaDissipation D ν μ m δ₀ t (xMode (ω t)) (xMode (φ t))) :=
        mul_le_mul_of_nonneg_left hflux_le zero_le_two
    _ ≤ (2 * Real.sqrt 2) * Real.sqrt (zeroOmegaEnergy D ν (zeroModeReal (ω t))) *
          nonzeroOmegaDissipation D ν μ m δ₀ t (xMode (ω t)) (xMode (φ t)) := by
        calc 2 * (yNorm D (dyFun (u₀₁ t)) * _)
            ≤ 2 * (Real.sqrt 2 * Real.sqrt (zeroOmegaEnergy D ν (zeroModeReal (ω t))) * _) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdy_u_le hD_nn) zero_le_two
          _ = _ := by ring
    _ ≤ 4 * Real.sqrt (zeroOmegaEnergy D ν (zeroModeReal (ω t))) *
          nonzeroOmegaDissipation D ν μ m δ₀ t (xMode (ω t)) (xMode (φ t)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2rt2 (Real.sqrt_nonneg _)) hD_nn

private theorem omega0_unweighted_balance {D : VerticalDomain} {ν μ m : ℝ}
    {u : ℝ → Torus2Pi → ℝ → ℝ × ℝ} {ω φ θ : ℝ → Torus2Pi → ℝ → ℝ}
    (hsol : IsPoiseuilleNSBSolution D ν μ m u ω φ θ)
    (hν : 0 < ν) (hm : 1 / 2 < m) {t : ℝ} (ht : 0 ≤ t) :
    ∃ S₀ : ℝ,
      HasDerivWithinAt (fun s ↦ zeroOmegaEnergy D ν (zeroModeReal (ω s))) S₀ (Set.Ici 0) t ∧
      S₀ + (1 / 2 : ℝ) * zeroOmegaDissipation D ν (zeroModeReal (ω t)) ≤
        128 * ν ^ (-(1 / 2 : ℝ)) *
          Real.sqrt (∑' k : {k : ℤ // k ≠ 0},
            |(k.1 : ℝ)| ^ (2 * m) * modeOmegaEnergy D ν k.1 (xMode (ω t) k.1) (xMode (φ t) k.1)) *
          Real.sqrt (zeroOmegaDissipation D ν (zeroModeReal (ω t))) *
          Real.sqrt (∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) *
            modeOmegaDissipation D ν k.1 (xMode (ω t) k.1) (xMode (φ t) k.1)) := by
  have hEω_nn : ∀ k : ℤ, k ≠ 0 →
      0 ≤ modeOmegaEnergy D ν k (xMode (ω t) k) (xMode (φ t) k) := fun k hk ↦
    modeOmegaEnergy_nonneg hν hk (hsol.decay_ω t ht k hk).memLp_y_g
      (hsol.decay_ω t ht k hk).memLp_dy
  obtain ⟨S₀, hderiv, hbound⟩ := zeroMode_scalar_balance hν hν hm hsol.time_ω0 hsol.time_dy_ω0
    hsol.time_y_dy_ω0 ht (hsol.reg_ω0 hν.ne' ht) (hsol.diff_dt_ω0 ht) (hsol.dt_dy_ω0 ht)
    (fun y hy ↦ hsol.ω0_eq ht hy) (hsol.flux_ω t ht)
    (fun k hk ↦ (hsol.isSingleModeEvolution hk).reg_ω t ht)
    (fun k hk ↦ (hsol.isSingleModeEvolution hk).reg_φ t ht)
    (fun k hk ↦ (hsol.isSingleModeEvolution hk).reg_ω t ht)
    (fun k hk y hy ↦ (hsol.isSingleModeEvolution hk).poisson_eq t ht y hy)
    (fun l _ y hy ↦ xMode_eq_zero_of_forall_zero (fun x ↦ hsol.bdry_φ t x y hy) l)
    (fun l _ y hy ↦ xMode_eq_zero_of_forall_zero (fun x ↦ hsol.bdry_ω t x y hy) l)
    hEω_nn (fun k _ ↦ modeOmegaDissipation_nonneg hν.le k (xMode (ω t) k) (xMode (φ t) k))
    (summable_modeOmegaEnergy_of_dissipation hsol hν ht) (hsol.summable_modeOmegaDissipation t ht)
    (summable_modeOmegaEnergy_of_dissipation hsol hν ht) (hsol.summable_modeOmegaDissipation t ht)
    (fun k hk ↦ yNormSq_le_two_mul_modeOmegaEnergy_of_memLp hν hk (hsol.decay_ω t ht k hk).memLp_y_g
      (hsol.decay_ω t ht k hk).memLp_dy)
    (fun k hk ↦ by
      have hdy := mul_le_mul_of_nonneg_left (yNormSq_dyFun_le_modeOmegaEnergy hν hk
        (hsol.decay_ω t ht k hk).memLp_y_g (hsol.decay_ω t ht k hk).memLp_dy
        (φ := xMode (φ t) k)) (Real.rpow_nonneg hν.le (1 / 2 : ℝ))
      have hcancel : ν ^ (1 / 2 : ℝ) * ν ^ (-(1 / 2 : ℝ)) = 1 := by
        rw [← Real.rpow_add hν, add_neg_cancel, Real.rpow_zero]
      have hdy' : ν ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) *
          yNormSq D (dyFun (xMode (ω t) k)) ≤
          4 * modeOmegaEnergy D ν k (xMode (ω t) k) (xMode (φ t) k) := by
        calc ν ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) * yNormSq D (dyFun (xMode (ω t) k))
            = ν ^ (1 / 2 : ℝ) * (|(k : ℝ)| ^ (-(1 / 2 : ℝ)) *
                yNormSq D (dyFun (xMode (ω t) k))) := by ring
          _ ≤ ν ^ (1 / 2 : ℝ) * (4 * ν ^ (-(1 / 2 : ℝ)) *
                modeOmegaEnergy D ν k (xMode (ω t) k) (xMode (φ t) k)) := hdy
          _ = 4 * (ν ^ (1 / 2 : ℝ) * ν ^ (-(1 / 2 : ℝ))) *
                modeOmegaEnergy D ν k (xMode (ω t) k) (xMode (φ t) k) := by ring
          _ = 4 * modeOmegaEnergy D ν k (xMode (ω t) k) (xMode (φ t) k) := by
              rw [hcancel, mul_one]
      exact hdy'.trans (mul_le_mul_of_nonneg_right (by norm_num) (hEω_nn k hk)))
    (fun k hk ↦ by
      have hy := mul_le_mul_of_nonneg_left (yNormSq_y_le_modeOmegaEnergy hν hk
        (hsol.decay_ω t ht k hk).memLp_y_g (hsol.decay_ω t ht k hk).memLp_dy
        (φ := xMode (φ t) k)) (Real.rpow_nonneg hν.le (-(1 / 2 : ℝ)))
      have hcancel : ν ^ (-(1 / 2 : ℝ)) * ν ^ (1 / 2 : ℝ) = 1 := by
        rw [← Real.rpow_add hν, neg_add_cancel, Real.rpow_zero]
      have hy' : ν ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) *
          yNormSq D (fun y ↦ (y : ℂ) * xMode (ω t) k y) ≤
          1 * modeOmegaEnergy D ν k (xMode (ω t) k) (xMode (φ t) k) := by
        calc ν ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) *
              yNormSq D (fun y ↦ (y : ℂ) * xMode (ω t) k y)
            = ν ^ (-(1 / 2 : ℝ)) * (|(k : ℝ)| ^ (1 / 2 : ℝ) *
                yNormSq D (fun y ↦ (y : ℂ) * xMode (ω t) k y)) := by ring
          _ ≤ ν ^ (-(1 / 2 : ℝ)) * (ν ^ (1 / 2 : ℝ) *
                modeOmegaEnergy D ν k (xMode (ω t) k) (xMode (φ t) k)) := hy
          _ = (ν ^ (-(1 / 2 : ℝ)) * ν ^ (1 / 2 : ℝ)) *
                modeOmegaEnergy D ν k (xMode (ω t) k) (xMode (φ t) k) := by ring
          _ = 1 * modeOmegaEnergy D ν k (xMode (ω t) k) (xMode (φ t) k) := by
              rw [hcancel]
      exact hy'.trans (mul_le_mul_of_nonneg_right (by norm_num) (hEω_nn k hk)))
    (fun k _ ↦ modeOmegaDissipation_lower_weighted hν.le (xMode (ω t) k) (xMode (φ t) k))
    (hsol.integrable_y2_dyω0_dyAdvect_ω t ht)
  refine ⟨S₀, hderiv, hbound.trans ?_⟩
  have h1 : ν ^ (-(1 / 4 : ℝ)) * ν ^ (-(1 / 4 : ℝ)) = ν ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add hν]; norm_num
  have h2 : ν ^ (1 / 4 : ℝ) * ν ^ (-(3 / 4 : ℝ)) = ν ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add hν]; norm_num
  rw [mul_assoc 98, h1, h2]
  have hnn : 0 ≤ ν ^ (-(1 / 2 : ℝ)) * Real.sqrt (∑' k : {k : ℤ // k ≠ 0},
      |(k.1 : ℝ)| ^ (2 * m) * modeOmegaEnergy D ν k.1 (xMode (ω t) k.1) (xMode (φ t) k.1)) *
      Real.sqrt (zeroOmegaDissipation D ν (zeroModeReal (ω t))) * Real.sqrt
        (∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) *
          modeOmegaDissipation D ν k.1 (xMode (ω t) k.1) (xMode (φ t) k.1)) := by positivity
  calc (25 * ν ^ (-(1 / 2 : ℝ)) + 98 * ν ^ (-(1 / 2 : ℝ))) *
          Real.sqrt (∑' k : {k : ℤ // k ≠ 0},
            |(k.1 : ℝ)| ^ (2 * m) * modeOmegaEnergy D ν k.1 (xMode (ω t) k.1) (xMode (φ t) k.1)) *
          Real.sqrt (zeroOmegaDissipation D ν (zeroModeReal (ω t))) *
          Real.sqrt (∑' k : {k : ℤ // k ≠ 0},
            |(k.1 : ℝ)| ^ (2 * m) *
              modeOmegaDissipation D ν k.1 (xMode (ω t) k.1) (xMode (φ t) k.1)) +
        ν ^ (-(1 / 2 : ℝ)) *
          Real.sqrt (∑' k : {k : ℤ // k ≠ 0},
            |(k.1 : ℝ)| ^ (2 * m) * modeOmegaEnergy D ν k.1 (xMode (ω t) k.1) (xMode (φ t) k.1)) *
          Real.sqrt (zeroOmegaDissipation D ν (zeroModeReal (ω t))) *
          Real.sqrt (∑' k : {k : ℤ // k ≠ 0},
            |(k.1 : ℝ)| ^ (2 * m) *
              modeOmegaDissipation D ν k.1 (xMode (ω t) k.1) (xMode (φ t) k.1))
      = 124 * (ν ^ (-(1 / 2 : ℝ)) * Real.sqrt (∑' k : {k : ℤ // k ≠ 0},
          |(k.1 : ℝ)| ^ (2 * m) * modeOmegaEnergy D ν k.1 (xMode (ω t) k.1) (xMode (φ t) k.1)) *
          Real.sqrt (zeroOmegaDissipation D ν (zeroModeReal (ω t))) *
          Real.sqrt (∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) *
            modeOmegaDissipation D ν k.1 (xMode (ω t) k.1) (xMode (φ t) k.1))) := by ring
    _ ≤ 128 * (ν ^ (-(1 / 2 : ℝ)) * Real.sqrt (∑' k : {k : ℤ // k ≠ 0},
          |(k.1 : ℝ)| ^ (2 * m) * modeOmegaEnergy D ν k.1 (xMode (ω t) k.1) (xMode (φ t) k.1)) *
          Real.sqrt (zeroOmegaDissipation D ν (zeroModeReal (ω t))) *
          Real.sqrt (∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) *
            modeOmegaDissipation D ν k.1 (xMode (ω t) k.1) (xMode (φ t) k.1))) :=
        mul_le_mul_of_nonneg_right (by norm_num) hnn
    _ = _ := by ring

/-- Proposition 2.1 (`\eqref{2.14}`): zero-mode vorticity energy balance on `[0, ∞)` across
all three vertical domains `D`. -/
theorem prop2_1_omega {D : VerticalDomain} {ν μ m δ₀ : ℝ}
    {u : ℝ → Torus2Pi → ℝ → ℝ × ℝ} {ω φ θ : ℝ → Torus2Pi → ℝ → ℝ}
    (hsol : IsPoiseuilleNSBSolution D ν μ m u ω φ θ)
    (hν : 0 < ν) (hμ : 0 ≤ μ) (hm : 1 / 2 < m) (hδ₀ : 0 ≤ δ₀) {t : ℝ} (ht : 0 ≤ t) :
    ∃ S₀ : ℝ,
      HasDerivWithinAt (fun s ↦ zeroOmegaEnergy D ν (zeroModeReal (ω s))) S₀ (Set.Ici 0) t ∧
      S₀ + (1 / 2 : ℝ) * zeroOmegaDissipation D ν (zeroModeReal (ω t)) ≤
        128 * ν ^ (-(1 / 2 : ℝ)) *
          Real.sqrt (nonzeroOmegaEnergy D ν μ m δ₀ t (xMode (ω t)) (xMode (φ t))) *
          Real.sqrt (zeroOmegaDissipation D ν (zeroModeReal (ω t))) *
          Real.sqrt (nonzeroOmegaDissipation D ν μ m δ₀ t (xMode (ω t)) (xMode (φ t))) := by
  obtain ⟨S₀, hderiv, hbound⟩ := omega0_unweighted_balance hsol hν hm ht
  have hEw : (∑' k : {k : ℤ // k ≠ 0},
      |(k.1 : ℝ)| ^ (2 * m) * modeOmegaEnergy D ν k.1 (xMode (ω t) k.1) (xMode (φ t) k.1)) ≤
      nonzeroOmegaEnergy D ν μ m δ₀ t (xMode (ω t)) (xMode (φ t)) := by
    rw [nonzeroOmegaEnergy_def]
    exact tsum_le_exp_mul hν.le hμ hδ₀ ht
      (G := fun k ↦ modeOmegaEnergy D ν k (xMode (ω t) k) (xMode (φ t) k))
      fun k hk ↦ modeOmegaEnergy_nonneg hν hk (hsol.decay_ω t ht k hk).memLp_y_g
        (hsol.decay_ω t ht k hk).memLp_dy
  have hDw : (∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) *
      modeOmegaDissipation D ν k.1 (xMode (ω t) k.1) (xMode (φ t) k.1)) ≤
      nonzeroOmegaDissipation D ν μ m δ₀ t (xMode (ω t)) (xMode (φ t)) := by
    rw [nonzeroOmegaDissipation_def]
    exact tsum_le_exp_mul hν.le hμ hδ₀ ht
      (G := fun k ↦ modeOmegaDissipation D ν k (xMode (ω t) k) (xMode (φ t) k))
      fun k _ ↦ modeOmegaDissipation_nonneg hν.le k (xMode (ω t) k) (xMode (φ t) k)
  exact ⟨S₀, hderiv, hbound.trans (by gcongr)⟩

private theorem theta0_unweighted_balance {D : VerticalDomain} {ν μ m : ℝ}
    {u : ℝ → Torus2Pi → ℝ → ℝ × ℝ} {ω φ θ : ℝ → Torus2Pi → ℝ → ℝ}
    (hsol : IsPoiseuilleNSBSolution D ν μ m u ω φ θ)
    (hν : 0 < ν) (hμ : 0 < μ) (hm : 1 / 2 < m) {t : ℝ} (ht : 0 ≤ t) :
    ∃ S₀ : ℝ,
      HasDerivWithinAt (fun s ↦ zeroThetaEnergy D μ (zeroModeReal (θ s))) S₀ (Set.Ici 0) t ∧
      S₀ + (1 / 2 : ℝ) * zeroThetaDissipation D μ (zeroModeReal (θ t)) ≤
        128 *
          ((μ ^ (-(1 / 2 : ℝ)) + ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 4 : ℝ))) *
              Real.sqrt (∑' k : {k : ℤ // k ≠ 0},
                |(k.1 : ℝ)| ^ (2 * m) * modeThetaEnergy D μ k.1 (xMode (θ t) k.1)) *
              Real.sqrt (zeroThetaDissipation D μ (zeroModeReal (θ t))) *
              Real.sqrt (∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) *
                modeOmegaDissipation D ν k.1 (xMode (ω t) k.1) (xMode (φ t) k.1)) +
            ν ^ (1 / 4 : ℝ) * μ ^ (-(3 / 4 : ℝ)) *
              Real.sqrt (∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) *
                modeOmegaEnergy D ν k.1 (xMode (ω t) k.1) (xMode (φ t) k.1)) *
              Real.sqrt (zeroThetaDissipation D μ (zeroModeReal (θ t))) *
              Real.sqrt (∑' k : {k : ℤ // k ≠ 0},
                |(k.1 : ℝ)| ^ (2 * m) * modeThetaDissipation D μ k.1 (xMode (θ t) k.1))) := by
  obtain ⟨S₀, hderiv, hbound⟩ := zeroMode_scalar_balance hν hμ hm hsol.time_θ0 hsol.time_dy_θ0
    hsol.time_y_dy_θ0 ht (hsol.reg_θ0 hμ.ne' ht) (hsol.diff_dt_θ0 ht) (hsol.dt_dy_θ0 ht)
    (fun y hy ↦ hsol.θ0_eq ht hy) (hsol.flux_θ t ht)
    (fun k hk ↦ (hsol.isSingleModeEvolution hk).reg_ω t ht)
    (fun k hk ↦ (hsol.isSingleModeEvolution hk).reg_φ t ht)
    (fun k hk ↦ (hsol.isSingleModeEvolution hk).reg_θ t ht)
    (fun k hk y hy ↦ (hsol.isSingleModeEvolution hk).poisson_eq t ht y hy)
    (fun l _ y hy ↦ xMode_eq_zero_of_forall_zero (fun x ↦ hsol.bdry_φ t x y hy) l)
    (fun l _ y hy ↦ xMode_eq_zero_of_forall_zero (fun x ↦ hsol.bdry_θ t x y hy) l)
    (fun k hk ↦ modeThetaEnergy_nonneg hμ hk (hsol.decay_θ t ht k hk).memLp_y_g
      (hsol.decay_θ t ht k hk).memLp_dy)
    (fun k _ ↦ modeThetaDissipation_nonneg hμ.le k (xMode (θ t) k))
    (summable_modeThetaEnergy_of_dissipation hsol hμ ht) (hsol.summable_modeThetaDissipation t ht)
    (summable_modeOmegaEnergy_of_dissipation hsol hν ht) (hsol.summable_modeOmegaDissipation t ht)
    (fun k hk ↦ yNormSq_le_two_mul_modeThetaEnergy_of_memLp hμ hk (hsol.decay_θ t ht k hk).memLp_y_g
      (hsol.decay_θ t ht k hk).memLp_dy)
    (fun k hk ↦ by
      have h512 := mul_le_mul_of_nonneg_left (yNormSq_dyFun_le_modeThetaEnergy hμ hk
        (hsol.decay_θ t ht k hk).memLp_y_g (hsol.decay_θ t ht k hk).memLp_dy)
        (Real.rpow_nonneg hμ.le (1 / 2 : ℝ))
      have hcancel : μ ^ (1 / 2 : ℝ) * μ ^ (-(1 / 2 : ℝ)) = 1 := by
        rw [← Real.rpow_add hμ, add_neg_cancel, Real.rpow_zero]
      have hpow : (2 : ℝ) ^ 9 = 512 := by norm_num
      calc μ ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) *
            yNormSq D (dyFun (xMode (θ t) k))
          = μ ^ (1 / 2 : ℝ) * (|(k : ℝ)| ^ (-(1 / 2 : ℝ)) *
              yNormSq D (dyFun (xMode (θ t) k))) := by ring
        _ ≤ μ ^ (1 / 2 : ℝ) * ((2 : ℝ) ^ 9 * μ ^ (-(1 / 2 : ℝ)) *
              modeThetaEnergy D μ k (xMode (θ t) k)) := h512
        _ = (2 : ℝ) ^ 9 * (μ ^ (1 / 2 : ℝ) * μ ^ (-(1 / 2 : ℝ))) *
              modeThetaEnergy D μ k (xMode (θ t) k) := by ring
        _ = 512 * modeThetaEnergy D μ k (xMode (θ t) k) := by rw [hcancel, hpow, mul_one])
    (fun k hk ↦ by
      have h2048 := mul_le_mul_of_nonneg_left (yNormSq_y_le_modeThetaEnergy hμ hk
        (hsol.decay_θ t ht k hk).memLp_y_g (hsol.decay_θ t ht k hk).memLp_dy)
        (Real.rpow_nonneg hμ.le (-(1 / 2 : ℝ)))
      have hcancel : μ ^ (-(1 / 2 : ℝ)) * μ ^ (1 / 2 : ℝ) = 1 := by
        rw [← Real.rpow_add hμ, neg_add_cancel, Real.rpow_zero]
      have hpow : (2 : ℝ) ^ 11 = 2048 := by norm_num
      calc μ ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) *
            yNormSq D (fun y ↦ (y : ℂ) * xMode (θ t) k y)
          = μ ^ (-(1 / 2 : ℝ)) * (|(k : ℝ)| ^ (1 / 2 : ℝ) *
              yNormSq D (fun y ↦ (y : ℂ) * xMode (θ t) k y)) := by ring
        _ ≤ μ ^ (-(1 / 2 : ℝ)) * ((2 : ℝ) ^ 11 * μ ^ (1 / 2 : ℝ) *
              modeThetaEnergy D μ k (xMode (θ t) k)) := h2048
        _ = (2 : ℝ) ^ 11 * (μ ^ (-(1 / 2 : ℝ)) * μ ^ (1 / 2 : ℝ)) *
              modeThetaEnergy D μ k (xMode (θ t) k) := by ring
        _ = 2048 * modeThetaEnergy D μ k (xMode (θ t) k) := by rw [hcancel, hpow, mul_one])
    (fun k _ ↦ modeThetaDissipation_lower_weighted hμ.le (xMode (θ t) k))
    (hsol.integrable_y2_dyθ0_dyAdvect_θ t ht)
  have h_fn : (fun s ↦ zeroOmegaEnergy D μ (zeroModeReal (θ s))) =
      fun s ↦ zeroThetaEnergy D μ (zeroModeReal (θ s)) := funext fun s ↦ by
    rw [zeroOmegaEnergy_def, zeroThetaEnergy_def]
  have hD_eq : zeroOmegaDissipation D μ (zeroModeReal (θ t)) =
      zeroThetaDissipation D μ (zeroModeReal (θ t)) := by
    rw [zeroOmegaDissipation_def, zeroThetaDissipation_def]
  rw [h_fn] at hderiv; rw [hD_eq] at hbound
  refine ⟨S₀, hderiv, hbound.trans ?_⟩
  have hnn1 : 0 ≤ Real.sqrt (∑' k : {k : ℤ // k ≠ 0},
        |(k.1 : ℝ)| ^ (2 * m) * modeThetaEnergy D μ k.1 (xMode (θ t) k.1)) *
      Real.sqrt (zeroThetaDissipation D μ (zeroModeReal (θ t))) * Real.sqrt
        (∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) *
          modeOmegaDissipation D ν k.1 (xMode (ω t) k.1) (xMode (φ t) k.1)) := by positivity
  have hnn2 : 0 ≤ ν ^ (1 / 4 : ℝ) * μ ^ (-(3 / 4 : ℝ)) * Real.sqrt (∑' k : {k : ℤ // k ≠ 0},
        |(k.1 : ℝ)| ^ (2 * m) * modeOmegaEnergy D ν k.1 (xMode (ω t) k.1) (xMode (φ t) k.1)) *
      Real.sqrt (zeroThetaDissipation D μ (zeroModeReal (θ t))) * Real.sqrt
        (∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) *
          modeThetaDissipation D μ k.1 (xMode (θ t) k.1)) := by positivity
  have hc1 : 25 * μ ^ (-(1 / 2 : ℝ)) + 98 * ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 4 : ℝ)) ≤
      128 * (μ ^ (-(1 / 2 : ℝ)) + ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 4 : ℝ))) := by
    have h25 : 25 * μ ^ (-(1 / 2 : ℝ)) ≤ 128 * μ ^ (-(1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg hμ.le _)
    have h98 : 98 * (ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 4 : ℝ))) ≤
        128 * (ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 4 : ℝ))) :=
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    exact (add_le_add h25 (h98.trans_eq' (by ring))).trans_eq (by ring)
  have hterm1 : (25 * μ ^ (-(1 / 2 : ℝ)) + 98 * ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 4 : ℝ))) *
      (Real.sqrt (∑' k : {k : ℤ // k ≠ 0},
          |(k.1 : ℝ)| ^ (2 * m) * modeThetaEnergy D μ k.1 (xMode (θ t) k.1)) *
        Real.sqrt (zeroThetaDissipation D μ (zeroModeReal (θ t))) *
        Real.sqrt (∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) *
          modeOmegaDissipation D ν k.1 (xMode (ω t) k.1) (xMode (φ t) k.1))) ≤
      128 * ((μ ^ (-(1 / 2 : ℝ)) + ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 4 : ℝ))) *
        (Real.sqrt (∑' k : {k : ℤ // k ≠ 0},
            |(k.1 : ℝ)| ^ (2 * m) * modeThetaEnergy D μ k.1 (xMode (θ t) k.1)) *
          Real.sqrt (zeroThetaDissipation D μ (zeroModeReal (θ t))) *
          Real.sqrt (∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) *
            modeOmegaDissipation D ν k.1 (xMode (ω t) k.1) (xMode (φ t) k.1)))) :=
    (mul_le_mul_of_nonneg_right hc1 hnn1).trans_eq (by ring)
  have hterm2 : 1 * (ν ^ (1 / 4 : ℝ) * μ ^ (-(3 / 4 : ℝ)) *
      Real.sqrt (∑' k : {k : ℤ // k ≠ 0},
        |(k.1 : ℝ)| ^ (2 * m) * modeOmegaEnergy D ν k.1 (xMode (ω t) k.1) (xMode (φ t) k.1)) *
      Real.sqrt (zeroThetaDissipation D μ (zeroModeReal (θ t))) *
      Real.sqrt (∑' k : {k : ℤ // k ≠ 0},
        |(k.1 : ℝ)| ^ (2 * m) * modeThetaDissipation D μ k.1 (xMode (θ t) k.1))) ≤
      128 * (ν ^ (1 / 4 : ℝ) * μ ^ (-(3 / 4 : ℝ)) *
      Real.sqrt (∑' k : {k : ℤ // k ≠ 0},
        |(k.1 : ℝ)| ^ (2 * m) * modeOmegaEnergy D ν k.1 (xMode (ω t) k.1) (xMode (φ t) k.1)) *
      Real.sqrt (zeroThetaDissipation D μ (zeroModeReal (θ t))) *
      Real.sqrt (∑' k : {k : ℤ // k ≠ 0},
        |(k.1 : ℝ)| ^ (2 * m) * modeThetaDissipation D μ k.1 (xMode (θ t) k.1))) :=
    mul_le_mul_of_nonneg_right (by norm_num) hnn2
  rw [one_mul] at hterm2
  have htot :
      (25 * μ ^ (-(1 / 2 : ℝ)) + 98 * ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 4 : ℝ))) *
          Real.sqrt (∑' k : {k : ℤ // k ≠ 0},
            |(k.1 : ℝ)| ^ (2 * m) * modeThetaEnergy D μ k.1 (xMode (θ t) k.1)) *
          Real.sqrt (zeroThetaDissipation D μ (zeroModeReal (θ t))) *
          Real.sqrt (∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) *
            modeOmegaDissipation D ν k.1 (xMode (ω t) k.1) (xMode (φ t) k.1)) +
        ν ^ (1 / 4 : ℝ) * μ ^ (-(3 / 4 : ℝ)) *
          Real.sqrt (∑' k : {k : ℤ // k ≠ 0},
            |(k.1 : ℝ)| ^ (2 * m) * modeOmegaEnergy D ν k.1 (xMode (ω t) k.1) (xMode (φ t) k.1)) *
          Real.sqrt (zeroThetaDissipation D μ (zeroModeReal (θ t))) *
          Real.sqrt (∑' k : {k : ℤ // k ≠ 0},
            |(k.1 : ℝ)| ^ (2 * m) * modeThetaDissipation D μ k.1 (xMode (θ t) k.1)) ≤
      128 *
        ((μ ^ (-(1 / 2 : ℝ)) + ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 4 : ℝ))) *
            Real.sqrt (∑' k : {k : ℤ // k ≠ 0},
              |(k.1 : ℝ)| ^ (2 * m) * modeThetaEnergy D μ k.1 (xMode (θ t) k.1)) *
            Real.sqrt (zeroThetaDissipation D μ (zeroModeReal (θ t))) *
            Real.sqrt (∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) *
              modeOmegaDissipation D ν k.1 (xMode (ω t) k.1) (xMode (φ t) k.1)) +
          ν ^ (1 / 4 : ℝ) * μ ^ (-(3 / 4 : ℝ)) *
            Real.sqrt (∑' k : {k : ℤ // k ≠ 0},
              |(k.1 : ℝ)| ^ (2 * m) * modeOmegaEnergy D ν k.1 (xMode (ω t) k.1) (xMode (φ t) k.1)) *
            Real.sqrt (zeroThetaDissipation D μ (zeroModeReal (θ t))) *
            Real.sqrt (∑' k : {k : ℤ // k ≠ 0},
              |(k.1 : ℝ)| ^ (2 * m) * modeThetaDissipation D μ k.1 (xMode (θ t) k.1))) := by
    have ha := add_le_add hterm1 hterm2
    ring_nf at ha ⊢
    exact ha
  exact htot

/-- Proposition 2.1 (`\eqref{2.15}`): zero-mode temperature energy balance on `[0, ∞)` across
all three vertical domains `D`. -/
theorem prop2_1_theta {D : VerticalDomain} {ν μ m δ₀ : ℝ}
    {u : ℝ → Torus2Pi → ℝ → ℝ × ℝ} {ω φ θ : ℝ → Torus2Pi → ℝ → ℝ}
    (hsol : IsPoiseuilleNSBSolution D ν μ m u ω φ θ)
    (hν : 0 < ν) (hμ : 0 < μ) (hm : 1 / 2 < m) (hδ₀ : 0 ≤ δ₀) {t : ℝ} (ht : 0 ≤ t) :
    ∃ S₀ : ℝ,
      HasDerivWithinAt (fun s ↦ zeroThetaEnergy D μ (zeroModeReal (θ s))) S₀ (Set.Ici 0) t ∧
      S₀ + (1 / 2 : ℝ) * zeroThetaDissipation D μ (zeroModeReal (θ t)) ≤
        128 *
          ((μ ^ (-(1 / 2 : ℝ)) + ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 4 : ℝ))) *
              Real.sqrt (nonzeroThetaEnergy D ν μ m δ₀ t (xMode (θ t))) *
              Real.sqrt (zeroThetaDissipation D μ (zeroModeReal (θ t))) *
              Real.sqrt (nonzeroOmegaDissipation D ν μ m δ₀ t (xMode (ω t)) (xMode (φ t))) +
            ν ^ (1 / 4 : ℝ) * μ ^ (-(3 / 4 : ℝ)) *
              Real.sqrt (nonzeroOmegaEnergy D ν μ m δ₀ t (xMode (ω t)) (xMode (φ t))) *
              Real.sqrt (zeroThetaDissipation D μ (zeroModeReal (θ t))) *
              Real.sqrt (nonzeroThetaDissipation D ν μ m δ₀ t (xMode (θ t)))) := by
  obtain ⟨S₀, hderiv, hbound⟩ := theta0_unweighted_balance hsol hν hμ hm ht
  have hEt : (∑' k : {k : ℤ // k ≠ 0},
      |(k.1 : ℝ)| ^ (2 * m) * modeThetaEnergy D μ k.1 (xMode (θ t) k.1)) ≤
      nonzeroThetaEnergy D ν μ m δ₀ t (xMode (θ t)) := by
    rw [nonzeroThetaEnergy_def]
    exact tsum_le_exp_mul hν.le hμ.le hδ₀ ht
      (G := fun k ↦ modeThetaEnergy D μ k (xMode (θ t) k))
      fun k hk ↦ modeThetaEnergy_nonneg hμ hk (hsol.decay_θ t ht k hk).memLp_y_g
        (hsol.decay_θ t ht k hk).memLp_dy
  have hDw : (∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) *
      modeOmegaDissipation D ν k.1 (xMode (ω t) k.1) (xMode (φ t) k.1)) ≤
      nonzeroOmegaDissipation D ν μ m δ₀ t (xMode (ω t)) (xMode (φ t)) := by
    rw [nonzeroOmegaDissipation_def]
    exact tsum_le_exp_mul hν.le hμ.le hδ₀ ht
      (G := fun k ↦ modeOmegaDissipation D ν k (xMode (ω t) k) (xMode (φ t) k))
      fun k _ ↦ modeOmegaDissipation_nonneg hν.le k (xMode (ω t) k) (xMode (φ t) k)
  have hEw : (∑' k : {k : ℤ // k ≠ 0},
      |(k.1 : ℝ)| ^ (2 * m) * modeOmegaEnergy D ν k.1 (xMode (ω t) k.1) (xMode (φ t) k.1)) ≤
      nonzeroOmegaEnergy D ν μ m δ₀ t (xMode (ω t)) (xMode (φ t)) := by
    rw [nonzeroOmegaEnergy_def]
    exact tsum_le_exp_mul hν.le hμ.le hδ₀ ht
      (G := fun k ↦ modeOmegaEnergy D ν k (xMode (ω t) k) (xMode (φ t) k))
      fun k hk ↦ modeOmegaEnergy_nonneg hν hk (hsol.decay_ω t ht k hk).memLp_y_g
        (hsol.decay_ω t ht k hk).memLp_dy
  have hDt : (∑' k : {k : ℤ // k ≠ 0},
      |(k.1 : ℝ)| ^ (2 * m) * modeThetaDissipation D μ k.1 (xMode (θ t) k.1)) ≤
      nonzeroThetaDissipation D ν μ m δ₀ t (xMode (θ t)) := by
    rw [nonzeroThetaDissipation_def]
    exact tsum_le_exp_mul hν.le hμ.le hδ₀ ht
      (G := fun k ↦ modeThetaDissipation D μ k (xMode (θ t) k))
      fun k _ ↦ modeThetaDissipation_nonneg hμ.le k (xMode (θ t) k)
  exact ⟨S₀, hderiv, hbound.trans (by gcongr)⟩

/-! ### Channel Weighted Zero-Mode Proposition 2.3 (`\eqref{2.23}`–`\eqref{2.25}`) -/

private theorem channel_exp_energy_balance {E₀ : ℝ → ℝ} {D₀ κ δ₀ t S₀ : ℝ}
    (hderiv : HasDerivWithinAt E₀ S₀ (Set.Ici 0) t)
    (hpoinc : 2 * δ₀ * κ * E₀ t ≤ (1 / 6 : ℝ) * D₀) :
    HasDerivWithinAt (fun s ↦ Real.exp (2 * δ₀ * κ * s) * E₀ s)
        (Real.exp (2 * δ₀ * κ * t) * (2 * δ₀ * κ * E₀ t + S₀)) (Set.Ici 0) t ∧
      Real.exp (2 * δ₀ * κ * t) * (2 * δ₀ * κ * E₀ t + S₀) +
        (1 / 3 : ℝ) * (Real.exp (2 * δ₀ * κ * t) * D₀) ≤
      Real.exp (2 * δ₀ * κ * t) * (S₀ + (1 / 2 : ℝ) * D₀) := by
  have hexp : HasDerivWithinAt (fun s ↦ Real.exp (2 * δ₀ * κ * s))
      (Real.exp (2 * δ₀ * κ * t) * (2 * δ₀ * κ)) (Set.Ici 0) t :=
    ((hasDerivAt_id t).const_mul (2 * δ₀ * κ)).congr_deriv (mul_one _) |>.exp.hasDerivWithinAt
  refine ⟨(hexp.mul hderiv).congr_deriv (by ring), ?_⟩
  have hexp_nn : 0 ≤ Real.exp (2 * δ₀ * κ * t) := (Real.exp_pos _).le
  calc Real.exp (2 * δ₀ * κ * t) * (2 * δ₀ * κ * E₀ t + S₀) +
        (1 / 3 : ℝ) * (Real.exp (2 * δ₀ * κ * t) * D₀)
      = Real.exp (2 * δ₀ * κ * t) * (S₀ + 2 * δ₀ * κ * E₀ t + (1 / 3 : ℝ) * D₀) := by ring
    _ ≤ Real.exp (2 * δ₀ * κ * t) * (S₀ + (1 / 6 : ℝ) * D₀ + (1 / 3 : ℝ) * D₀) :=
        mul_le_mul_of_nonneg_left (by linarith) hexp_nn
    _ = Real.exp (2 * δ₀ * κ * t) * (S₀ + (1 / 2 : ℝ) * D₀) := by ring

private theorem exp_sqrt_mul_eq {a X : ℝ} :
    Real.exp a * Real.sqrt X = Real.sqrt (Real.exp (2 * a) * X) := by
  rw [← Real.sqrt_sq (Real.exp_pos a).le, ← Real.sqrt_mul (sq_nonneg _), sq, ← Real.exp_add,
    ← two_mul]

private theorem exp_channel_pair_le {ν μ δ₀ t : ℝ} (hν : 0 ≤ ν) (hμ : 0 ≤ μ) (hδ₀ : 0 ≤ δ₀)
    (hκ_le : kappaMin ν μ ≤ 4) (ht : 0 ≤ t) (D₀ E_u D_u : ℝ) :
    Real.exp (2 * δ₀ * kappaMin ν μ * t) * (Real.sqrt E_u * Real.sqrt D₀ * Real.sqrt D_u) ≤
      Real.sqrt (Real.exp (2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) * E_u) *
        Real.sqrt (Real.exp (2 * δ₀ * kappaMin ν μ * t) * D₀) *
        Real.sqrt (Real.exp (2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) * D_u) := by
  have hκ0 : 0 ≤ kappaMin ν μ := by rw [kappaMin_apply]; exact le_min hν hμ
  have hrt : Real.sqrt (kappaMin ν μ) ≤ 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (hκ_le.trans (by norm_num))
  have hsq : kappaMin ν μ ≤ 2 * (kappaMin ν μ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    nlinarith [Real.mul_self_sqrt hκ0, Real.sqrt_nonneg (kappaMin ν μ)]
  have hexp_le : Real.exp (δ₀ * kappaMin ν μ * t) ≤
      Real.exp (2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) :=
    Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsq hδ₀) ht).trans_eq (by ring))
  have hsplit : Real.exp (2 * δ₀ * kappaMin ν μ * t) =
      Real.exp (δ₀ * kappaMin ν μ * t) * Real.exp (δ₀ * kappaMin ν μ * t) := by
    rw [← Real.exp_add]; congr 1; ring
  have h1 : Real.exp (2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) * (Real.sqrt E_u * Real.sqrt D_u) =
      Real.sqrt (Real.exp (2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) * E_u) *
        Real.sqrt (Real.exp (2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) * D_u) := by
    have hr : Real.exp (δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) *
        Real.exp (δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) =
        Real.exp (2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) * (Real.sqrt E_u * Real.sqrt D_u)
        = (Real.exp (δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) * Real.sqrt E_u) *
            (Real.exp (δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) * Real.sqrt D_u) := by
          rw [← hr]; ring
      _ = _ := by
          rw [exp_sqrt_mul_eq (a := δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t),
            exp_sqrt_mul_eq (a := δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t),
            show 2 * (δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) =
              2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t by ring]
  calc Real.exp (2 * δ₀ * kappaMin ν μ * t) * (Real.sqrt E_u * Real.sqrt D₀ * Real.sqrt D_u)
      = (Real.exp (δ₀ * kappaMin ν μ * t) * (Real.sqrt E_u * Real.sqrt D_u)) *
          (Real.exp (δ₀ * kappaMin ν μ * t) * Real.sqrt D₀) := by rw [hsplit]; ring
    _ ≤ (Real.exp (2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) * (Real.sqrt E_u * Real.sqrt D_u)) *
          (Real.exp (δ₀ * kappaMin ν μ * t) * Real.sqrt D₀) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hexp_le (by positivity))
          (by positivity)
    _ = _ := by
        rw [h1, exp_sqrt_mul_eq (a := δ₀ * kappaMin ν μ * t),
          show 2 * (δ₀ * kappaMin ν μ * t) = 2 * δ₀ * kappaMin ν μ * t by ring]; ring

/-- Proposition 2.3 (`\eqref{2.23}`): channel zero-mode velocity energy balance on `[0, ∞)`. -/
theorem prop2_3_u01 {ν μ m δ₀ : ℝ}
    {u : ℝ → Torus2Pi → ℝ → ℝ × ℝ} {ω φ θ : ℝ → Torus2Pi → ℝ → ℝ}
    (hsol : IsPoiseuilleNSBSolution .channel ν μ m u ω φ θ)
    (hν : 0 < ν) (hμ : 0 ≤ μ) (hm : 0 ≤ m) (hδ₀ : 0 ≤ δ₀) {t : ℝ} (ht : 0 ≤ t) :
    ∃ S₀ : ℝ,
      HasDerivWithinAt
        (fun s ↦ yNormSq .channel (zeroModeReal fun x y ↦ (u s x y).1)) S₀ (Set.Ici 0) t ∧
      S₀ + ν * yNormSq .channel (dyFun (zeroModeReal fun x y ↦ (u t x y).1)) ≤
        4 * Real.sqrt (zeroOmegaEnergy .channel ν (zeroModeReal (ω t))) *
          nonzeroOmegaDissipation .channel ν μ m δ₀ t (xMode (ω t)) (xMode (φ t)) :=
  prop2_1_u01 hsol hν hμ hm hδ₀ ht

/-- Proposition 2.3 (`\eqref{2.24}`): weighted channel zero-mode vorticity energy balance on
`[0, ∞)` with unweighted `E_{ω,≠}` and `D_{ω,≠}` on the right-hand side. -/
theorem prop2_3_omega {ν μ m δ₀ : ℝ}
    {u : ℝ → Torus2Pi → ℝ → ℝ × ℝ} {ω φ θ : ℝ → Torus2Pi → ℝ → ℝ}
    (hsol : IsPoiseuilleNSBSolution .channel ν μ m u ω φ θ)
    (hν : 0 < ν) (hμ : 0 ≤ μ) (hm : 1 / 2 < m)
    (hδ₀ : 0 ≤ δ₀) (hδ_le : δ₀ ≤ 1 / 6) (hκ_le : kappaMin ν μ ≤ 4) {t : ℝ} (ht : 0 ≤ t) :
    ∃ S₀ : ℝ,
      HasDerivWithinAt
        (fun s ↦ Real.exp (2 * δ₀ * kappaMin ν μ * s) *
          zeroOmegaEnergy .channel ν (zeroModeReal (ω s))) S₀ (Set.Ici 0) t ∧
      S₀ + (1 / 3 : ℝ) * (Real.exp (2 * δ₀ * kappaMin ν μ * t) *
          zeroOmegaDissipation .channel ν (zeroModeReal (ω t))) ≤
        128 * ν ^ (-(1 / 2 : ℝ)) *
          Real.sqrt (nonzeroOmegaEnergy .channel ν μ m δ₀ t (xMode (ω t)) (xMode (φ t))) *
          Real.sqrt (Real.exp (2 * δ₀ * kappaMin ν μ * t) *
            zeroOmegaDissipation .channel ν (zeroModeReal (ω t))) *
          Real.sqrt (nonzeroOmegaDissipation .channel ν μ m δ₀ t (xMode (ω t)) (xMode (φ t))) := by
  obtain ⟨S, hderiv, hbound⟩ := omega0_unweighted_balance hsol hν hm ht
  obtain ⟨hderiv', hle'⟩ := channel_exp_energy_balance hderiv
    (two_mul_delta_kappa_zeroOmegaEnergy_le hν hμ hδ₀ hδ_le (hsol.reg_ω0 hν.ne' ht))
  refine ⟨_, hderiv', hle'.trans ?_⟩
  have hexp := mul_le_mul_of_nonneg_left hbound (Real.exp_pos (2 * δ₀ * kappaMin ν μ * t)).le
  have hpair := exp_channel_pair_le hν.le hμ hδ₀ hκ_le ht
    (zeroOmegaDissipation .channel ν (zeroModeReal (ω t)))
    (∑' k : {k : ℤ // k ≠ 0},
      |(k.1 : ℝ)| ^ (2 * m) * modeOmegaEnergy .channel ν k.1 (xMode (ω t) k.1) (xMode (φ t) k.1))
    (∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) *
      modeOmegaDissipation .channel ν k.1 (xMode (ω t) k.1) (xMode (φ t) k.1))
  rw [← nonzeroOmegaEnergy_def, ← nonzeroOmegaDissipation_def] at hpair
  calc Real.exp (2 * δ₀ * kappaMin ν μ * t) *
        (S + (1 / 2 : ℝ) * zeroOmegaDissipation .channel ν (zeroModeReal (ω t)))
      ≤ Real.exp (2 * δ₀ * kappaMin ν μ * t) *
          (128 * ν ^ (-(1 / 2 : ℝ)) *
            Real.sqrt (∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) *
              modeOmegaEnergy .channel ν k.1 (xMode (ω t) k.1) (xMode (φ t) k.1)) *
            Real.sqrt (zeroOmegaDissipation .channel ν (zeroModeReal (ω t))) *
            Real.sqrt (∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) *
              modeOmegaDissipation .channel ν k.1 (xMode (ω t) k.1) (xMode (φ t) k.1))) := hexp
    _ = 128 * ν ^ (-(1 / 2 : ℝ)) *
          (Real.exp (2 * δ₀ * kappaMin ν μ * t) *
            (Real.sqrt (∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) *
                modeOmegaEnergy .channel ν k.1 (xMode (ω t) k.1) (xMode (φ t) k.1)) *
              Real.sqrt (zeroOmegaDissipation .channel ν (zeroModeReal (ω t))) *
              Real.sqrt (∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) *
                modeOmegaDissipation .channel ν k.1 (xMode (ω t) k.1) (xMode (φ t) k.1)))) := by
        ring
    _ ≤ 128 * ν ^ (-(1 / 2 : ℝ)) *
          (Real.sqrt (nonzeroOmegaEnergy .channel ν μ m δ₀ t (xMode (ω t)) (xMode (φ t))) *
            Real.sqrt (Real.exp (2 * δ₀ * kappaMin ν μ * t) *
              zeroOmegaDissipation .channel ν (zeroModeReal (ω t))) *
            Real.sqrt
              (nonzeroOmegaDissipation .channel ν μ m δ₀ t (xMode (ω t)) (xMode (φ t)))) :=
        mul_le_mul_of_nonneg_left hpair (by positivity)
    _ = 128 * ν ^ (-(1 / 2 : ℝ)) *
          Real.sqrt (nonzeroOmegaEnergy .channel ν μ m δ₀ t (xMode (ω t)) (xMode (φ t))) *
          Real.sqrt (Real.exp (2 * δ₀ * kappaMin ν μ * t) *
            zeroOmegaDissipation .channel ν (zeroModeReal (ω t))) *
          Real.sqrt (nonzeroOmegaDissipation .channel ν μ m δ₀ t (xMode (ω t)) (xMode (φ t))) := by
        ring

/-- Literal `\eqref{2.24}` with `exp (2 δ₀ κ t) * nonzeroOmegaEnergy` on the right-hand side. -/
theorem prop2_3_omega_literal {ν μ m δ₀ : ℝ}
    {u : ℝ → Torus2Pi → ℝ → ℝ × ℝ} {ω φ θ : ℝ → Torus2Pi → ℝ → ℝ}
    (hsol : IsPoiseuilleNSBSolution .channel ν μ m u ω φ θ)
    (hν : 0 < ν) (hμ : 0 ≤ μ) (hm : 1 / 2 < m)
    (hδ₀ : 0 ≤ δ₀) (hδ_le : δ₀ ≤ 1 / 6) {t : ℝ} (ht : 0 ≤ t) :
    ∃ S₀ : ℝ,
      HasDerivWithinAt
        (fun s ↦ Real.exp (2 * δ₀ * kappaMin ν μ * s) *
          zeroOmegaEnergy .channel ν (zeroModeReal (ω s))) S₀ (Set.Ici 0) t ∧
      S₀ + (1 / 3 : ℝ) * (Real.exp (2 * δ₀ * kappaMin ν μ * t) *
          zeroOmegaDissipation .channel ν (zeroModeReal (ω t))) ≤
        128 * ν ^ (-(1 / 2 : ℝ)) *
          Real.sqrt (Real.exp (2 * δ₀ * kappaMin ν μ * t) *
            nonzeroOmegaEnergy .channel ν μ m δ₀ t (xMode (ω t)) (xMode (φ t))) *
          Real.sqrt (Real.exp (2 * δ₀ * kappaMin ν μ * t) *
            zeroOmegaDissipation .channel ν (zeroModeReal (ω t))) *
          Real.sqrt (nonzeroOmegaDissipation .channel ν μ m δ₀ t (xMode (ω t)) (xMode (φ t))) := by
  obtain ⟨S, hderiv, hbound⟩ := prop2_1_omega hsol hν hμ hm hδ₀ ht
  obtain ⟨hderiv', hle'⟩ := channel_exp_energy_balance hderiv
    (two_mul_delta_kappa_zeroOmegaEnergy_le hν hμ hδ₀ hδ_le (hsol.reg_ω0 hν.ne' ht))
  refine ⟨_, hderiv', hle'.trans ?_⟩
  let κ := kappaMin ν μ
  let E_u := nonzeroOmegaEnergy .channel ν μ m δ₀ t (xMode (ω t)) (xMode (φ t))
  let D₀ := zeroOmegaDissipation .channel ν (zeroModeReal (ω t))
  let D_u := nonzeroOmegaDissipation .channel ν μ m δ₀ t (xMode (ω t)) (xMode (φ t))
  have hsplit : Real.exp (2 * δ₀ * κ * t) = Real.exp (δ₀ * κ * t) * Real.exp (δ₀ * κ * t) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Real.exp (2 * δ₀ * κ * t) * (S + (1 / 2 : ℝ) * D₀)
      ≤ Real.exp (2 * δ₀ * κ * t) * (128 * ν ^ (-(1 / 2 : ℝ)) *
          Real.sqrt E_u * Real.sqrt D₀ * Real.sqrt D_u) :=
        mul_le_mul_of_nonneg_left hbound (Real.exp_pos _).le
    _ = 128 * ν ^ (-(1 / 2 : ℝ)) * (Real.exp (δ₀ * κ * t) * Real.sqrt E_u) *
          (Real.exp (δ₀ * κ * t) * Real.sqrt D₀) * Real.sqrt D_u := by rw [hsplit]; ring
    _ = 128 * ν ^ (-(1 / 2 : ℝ)) * Real.sqrt (Real.exp (2 * δ₀ * κ * t) * E_u) *
          Real.sqrt (Real.exp (2 * δ₀ * κ * t) * D₀) * Real.sqrt D_u := by
        rw [exp_sqrt_mul_eq (a := δ₀ * κ * t), exp_sqrt_mul_eq (a := δ₀ * κ * t),
          show 2 * (δ₀ * κ * t) = 2 * δ₀ * κ * t by ring]

/-- Proposition 2.3 (`\eqref{2.25}`): weighted channel zero-mode temperature energy balance on
`[0, ∞)` with unweighted `E_{θ,≠}` and `E_{ω,≠}` on the right-hand side. -/
theorem prop2_3_theta {ν μ m δ₀ : ℝ}
    {u : ℝ → Torus2Pi → ℝ → ℝ × ℝ} {ω φ θ : ℝ → Torus2Pi → ℝ → ℝ}
    (hsol : IsPoiseuilleNSBSolution .channel ν μ m u ω φ θ)
    (hν : 0 < ν) (hμ : 0 < μ) (hm : 1 / 2 < m)
    (hδ₀ : 0 ≤ δ₀) (hδ_le : δ₀ ≤ 1 / 6) (hκ_le : kappaMin ν μ ≤ 4) {t : ℝ} (ht : 0 ≤ t) :
    ∃ S₀ : ℝ,
      HasDerivWithinAt
        (fun s ↦ Real.exp (2 * δ₀ * kappaMin ν μ * s) *
          zeroThetaEnergy .channel μ (zeroModeReal (θ s))) S₀ (Set.Ici 0) t ∧
      S₀ + (1 / 3 : ℝ) * (Real.exp (2 * δ₀ * kappaMin ν μ * t) *
          zeroThetaDissipation .channel μ (zeroModeReal (θ t))) ≤
        128 *
          ((μ ^ (-(1 / 2 : ℝ)) + ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 4 : ℝ))) *
              Real.sqrt (nonzeroThetaEnergy .channel ν μ m δ₀ t (xMode (θ t))) *
              Real.sqrt (Real.exp (2 * δ₀ * kappaMin ν μ * t) *
                zeroThetaDissipation .channel μ (zeroModeReal (θ t))) *
              Real.sqrt
                (nonzeroOmegaDissipation .channel ν μ m δ₀ t (xMode (ω t)) (xMode (φ t))) +
            ν ^ (1 / 4 : ℝ) * μ ^ (-(3 / 4 : ℝ)) *
              Real.sqrt
                (nonzeroOmegaEnergy .channel ν μ m δ₀ t (xMode (ω t)) (xMode (φ t))) *
              Real.sqrt (Real.exp (2 * δ₀ * kappaMin ν μ * t) *
                zeroThetaDissipation .channel μ (zeroModeReal (θ t))) *
              Real.sqrt (nonzeroThetaDissipation .channel ν μ m δ₀ t (xMode (θ t)))) := by
  obtain ⟨S, hderiv, hbound⟩ := theta0_unweighted_balance hsol hν hμ hm ht
  obtain ⟨hderiv', hle'⟩ := channel_exp_energy_balance hderiv
    (two_mul_delta_kappa_zeroThetaEnergy_le hν.le hμ hδ₀ hδ_le (hsol.reg_θ0 hμ.ne' ht))
  refine ⟨_, hderiv', hle'.trans ?_⟩
  let D₀ := zeroThetaDissipation .channel μ (zeroModeReal (θ t))
  let Eθ := ∑' k : {k : ℤ // k ≠ 0},
    |(k.1 : ℝ)| ^ (2 * m) * modeThetaEnergy .channel μ k.1 (xMode (θ t) k.1)
  let Dω := ∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) *
    modeOmegaDissipation .channel ν k.1 (xMode (ω t) k.1) (xMode (φ t) k.1)
  let Eω := ∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) *
    modeOmegaEnergy .channel ν k.1 (xMode (ω t) k.1) (xMode (φ t) k.1)
  let Dθ := ∑' k : {k : ℤ // k ≠ 0},
    |(k.1 : ℝ)| ^ (2 * m) * modeThetaDissipation .channel μ k.1 (xMode (θ t) k.1)
  have hp1 := exp_channel_pair_le hν.le hμ.le hδ₀ hκ_le ht D₀ Eθ Dω
  have hp2 := exp_channel_pair_le hν.le hμ.le hδ₀ hκ_le ht D₀ Eω Dθ
  rw [← nonzeroThetaEnergy_def, ← nonzeroOmegaDissipation_def] at hp1
  rw [← nonzeroOmegaEnergy_def, ← nonzeroThetaDissipation_def] at hp2
  have hexp := mul_le_mul_of_nonneg_left hbound (Real.exp_pos (2 * δ₀ * kappaMin ν μ * t)).le
  let c₁ := μ ^ (-(1 / 2 : ℝ)) + ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 4 : ℝ))
  let c₂ := ν ^ (1 / 4 : ℝ) * μ ^ (-(3 / 4 : ℝ))
  have h1 : Real.exp (2 * δ₀ * kappaMin ν μ * t) *
      (c₁ * Real.sqrt Eθ * Real.sqrt D₀ * Real.sqrt Dω) ≤
      c₁ * Real.sqrt (nonzeroThetaEnergy .channel ν μ m δ₀ t (xMode (θ t))) *
        Real.sqrt (Real.exp (2 * δ₀ * kappaMin ν μ * t) * D₀) *
        Real.sqrt (nonzeroOmegaDissipation .channel ν μ m δ₀ t (xMode (ω t)) (xMode (φ t))) := by
    calc Real.exp (2 * δ₀ * kappaMin ν μ * t) * (c₁ * Real.sqrt Eθ * Real.sqrt D₀ * Real.sqrt Dω)
        = c₁ * (Real.exp (2 * δ₀ * kappaMin ν μ * t) * (Real.sqrt Eθ * Real.sqrt D₀ *
            Real.sqrt Dω)) := by ring
      _ ≤ c₁ * (Real.sqrt (nonzeroThetaEnergy .channel ν μ m δ₀ t (xMode (θ t))) *
            Real.sqrt (Real.exp (2 * δ₀ * kappaMin ν μ * t) * D₀) *
            Real.sqrt (nonzeroOmegaDissipation .channel ν μ m δ₀ t (xMode (ω t)) (xMode (φ t)))) :=
          mul_le_mul_of_nonneg_left hp1 (by dsimp only [c₁]; positivity)
      _ = _ := by ring
  have h2 : Real.exp (2 * δ₀ * kappaMin ν μ * t) *
      (c₂ * Real.sqrt Eω * Real.sqrt D₀ * Real.sqrt Dθ) ≤
      c₂ * Real.sqrt (nonzeroOmegaEnergy .channel ν μ m δ₀ t (xMode (ω t)) (xMode (φ t))) *
        Real.sqrt (Real.exp (2 * δ₀ * kappaMin ν μ * t) * D₀) *
        Real.sqrt (nonzeroThetaDissipation .channel ν μ m δ₀ t (xMode (θ t))) := by
    calc Real.exp (2 * δ₀ * kappaMin ν μ * t) * (c₂ * Real.sqrt Eω * Real.sqrt D₀ * Real.sqrt Dθ)
        = c₂ * (Real.exp (2 * δ₀ * kappaMin ν μ * t) * (Real.sqrt Eω * Real.sqrt D₀ *
            Real.sqrt Dθ)) := by ring
      _ ≤ c₂ * (Real.sqrt (nonzeroOmegaEnergy .channel ν μ m δ₀ t (xMode (ω t)) (xMode (φ t))) *
            Real.sqrt (Real.exp (2 * δ₀ * kappaMin ν μ * t) * D₀) *
            Real.sqrt (nonzeroThetaDissipation .channel ν μ m δ₀ t (xMode (θ t)))) :=
          mul_le_mul_of_nonneg_left hp2 (by dsimp only [c₂]; positivity)
      _ = _ := by ring
  calc Real.exp (2 * δ₀ * kappaMin ν μ * t) * (S + (1 / 2 : ℝ) * D₀)
      ≤ 128 * (Real.exp (2 * δ₀ * kappaMin ν μ * t) *
            (c₁ * Real.sqrt Eθ * Real.sqrt D₀ * Real.sqrt Dω) +
          Real.exp (2 * δ₀ * kappaMin ν μ * t) *
            (c₂ * Real.sqrt Eω * Real.sqrt D₀ * Real.sqrt Dθ)) := by
        convert hexp using 1; ring
    _ ≤ 128 * _ := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by norm_num)

/-- Literal `\eqref{2.25}` with `exp (2 δ₀ κ t) * nonzeroThetaEnergy` on the right-hand side. -/
theorem prop2_3_theta_literal {ν μ m δ₀ : ℝ}
    {u : ℝ → Torus2Pi → ℝ → ℝ × ℝ} {ω φ θ : ℝ → Torus2Pi → ℝ → ℝ}
    (hsol : IsPoiseuilleNSBSolution .channel ν μ m u ω φ θ)
    (hν : 0 < ν) (hμ : 0 < μ) (hm : 1 / 2 < m)
    (hδ₀ : 0 ≤ δ₀) (hδ_le : δ₀ ≤ 1 / 6) (hκ_le : kappaMin ν μ ≤ 4) {t : ℝ} (ht : 0 ≤ t) :
    ∃ S₀ : ℝ,
      HasDerivWithinAt
        (fun s ↦ Real.exp (2 * δ₀ * kappaMin ν μ * s) *
          zeroThetaEnergy .channel μ (zeroModeReal (θ s))) S₀ (Set.Ici 0) t ∧
      S₀ + (1 / 3 : ℝ) * (Real.exp (2 * δ₀ * kappaMin ν μ * t) *
          zeroThetaDissipation .channel μ (zeroModeReal (θ t))) ≤
        128 *
          ((μ ^ (-(1 / 2 : ℝ)) + ν ^ (-(1 / 4 : ℝ)) * μ ^ (-(1 / 4 : ℝ))) *
              Real.sqrt (Real.exp (2 * δ₀ * kappaMin ν μ * t) *
                nonzeroThetaEnergy .channel ν μ m δ₀ t (xMode (θ t))) *
              Real.sqrt (Real.exp (2 * δ₀ * kappaMin ν μ * t) *
                zeroThetaDissipation .channel μ (zeroModeReal (θ t))) *
              Real.sqrt
                (nonzeroOmegaDissipation .channel ν μ m δ₀ t (xMode (ω t)) (xMode (φ t))) +
            ν ^ (1 / 4 : ℝ) * μ ^ (-(3 / 4 : ℝ)) *
              Real.sqrt
                (nonzeroOmegaEnergy .channel ν μ m δ₀ t (xMode (ω t)) (xMode (φ t))) *
              Real.sqrt (Real.exp (2 * δ₀ * kappaMin ν μ * t) *
                zeroThetaDissipation .channel μ (zeroModeReal (θ t))) *
              Real.sqrt (nonzeroThetaDissipation .channel ν μ m δ₀ t (xMode (θ t)))) := by
  obtain ⟨S₀, hderiv, hbound⟩ := prop2_3_theta hsol hν hμ hm hδ₀ hδ_le hκ_le ht
  have hκ0 : 0 ≤ kappaMin ν μ := by rw [kappaMin_apply]; exact le_min hν.le hμ.le
  have hexp1 : 1 ≤ Real.exp (2 * δ₀ * kappaMin ν μ * t) :=
    Real.one_le_exp (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hδ₀) hκ0) ht)
  have hEθ_nn : 0 ≤ nonzeroThetaEnergy .channel ν μ m δ₀ t (xMode (θ t)) :=
    nonzeroThetaEnergy_nonneg hμ fun k hk ↦ (hsol.isSingleModeEvolution hk).reg_θ t ht
  have hE_le := le_mul_of_one_le_left hEθ_nn hexp1
  exact ⟨S₀, hderiv, hbound.trans (by gcongr)⟩

end Papers.arxiv_2610_07598
