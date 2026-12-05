module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Fang, Jihun Kim, Sen Na, James
   Demmel, Javad Lavaei, "A Trust-Region Interior-Point Stochastic Sequential Quadratic
   Programming Method", arXiv:2603.10230, https://arxiv.org/abs/2603.10230v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_10230.Regularity

/-!
# Merit Parameter Stabilization Under Bounded Gradient Error

Pathwise termination of the merit-parameter `while` loop and stabilization of the merit parameter
sequence `{μ̄_k}` under standing barrier regularity and uniformly bounded stochastic gradient error
for the TR-IP-SSQP method of Fang, Kim, Na, Demmel, and Lavaei (`arXiv:2603.10230v1`,
Section 4.3):

1. **Deterministic threshold constants**: `upsilon3` (`Υ_3`) and `barMuThreshold` (`μ̄`), with
   definitional equations and nonnegativity / positivity lemmas.
2. **Model-decrease perturbation bound**: `predAt_le_cauchy_add_upsilon3`, lower-bounding the
   projected tangential Cauchy decrease under the normal-step shift and bounding the normal-step
   linear and quadratic error terms by `Υ_3 γ̄_k ‖ϑ_k‖`.
3. **Threshold sufficiency and stabilization**: `predAt_le_predThreshAt_of_ge`, proving that
   `μ ≥ barMuThreshold reg M` guarantees the merit-parameter decrease condition, together with
   `whileLoopTerminates_of_hasBoundedGradError`, `exists_meritStabilizes_of_hasBoundedGradError`,
   and `exists_meritStabilizes_rho_barMuThreshold`.

## Main declarations

- `Papers.arxiv_2603_10230.upsilon3`, `upsilon3_def`, `upsilon3_nonneg`
- `Papers.arxiv_2603_10230.barMuThreshold`, `barMuThreshold_def`, `barMuThreshold_pos`
- `Papers.arxiv_2603_10230.predAt_le_cauchy_add_upsilon3`
- `Papers.arxiv_2603_10230.predAt_le_predThreshAt_of_ge`
- `Papers.arxiv_2603_10230.whileLoopTerminates_of_hasBoundedGradError`,
  `exists_meritStabilizes_of_hasBoundedGradError`,
  `exists_meritStabilizes_rho_barMuThreshold`

## Source correspondence

Anchored to `arXiv:2603.10230v1` (`sec4_merit_parameter.tex`):

- `sec4_merit_parameter.tex:19-46`: `upsilon3`,
  `predAt_le_cauchy_add_upsilon3`.
- `sec4_merit_parameter.tex:48-83`: `barMuThreshold`, `predAt_le_predThreshAt_of_ge`.
- `sec4_merit_parameter.tex:13-15, 83`:
  `whileLoopTerminates_of_hasBoundedGradError`,
  `exists_meritStabilizes_of_hasBoundedGradError`,
  `exists_meritStabilizes_rho_barMuThreshold`.

## Formalization notes

In `sec4_merit_parameter.tex:83`, setting `μ̂ = ρ μ̄` assumes `μ̄_0 ≤ ρ μ̄`; the lemma statement
holds unconditionally with `μ̂ = max μ̄_0 (ρ μ̄)` as proved in
`exists_meritStabilizes_of_hasBoundedGradError`.
-/

public section

namespace Papers.arxiv_2603_10230

open Filter Matrix MeasureTheory Optimization Set
open scoped InnerProductSpace Matrix.Norms.L2Operator Topology

/-! ### 1. Deterministic Merit-Threshold Constants `Υ_3` and `μ̄` -/

/-- Deterministic constant `Υ_3` bounding normal-step perturbation terms in the predicted
reduction under uniformly bounded gradient error `M`. -/
noncomputable def upsilon3 {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {run : TRIPSQPRun d m n Ω} (reg : BarrierRegularity run) (M : ℝ) : ℝ :=
  (run.inp.deltaMax / (2 * Real.sqrt reg.kappa1A) +
      (reg.kappaC + reg.kappaH + reg.upsilonS) / (2 * reg.kappa1A)) *
    (reg.kappaB + run.inp.theta 0) +
    (5 / 2 : ℝ) * (M + reg.kappaGradF + run.inp.theta 0 * Real.sqrt n) / Real.sqrt reg.kappa1A

theorem upsilon3_def {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {run : TRIPSQPRun d m n Ω} (reg : BarrierRegularity run) (M : ℝ) :
    upsilon3 reg M =
      (run.inp.deltaMax / (2 * Real.sqrt reg.kappa1A) +
          (reg.kappaC + reg.kappaH + reg.upsilonS) / (2 * reg.kappa1A)) *
        (reg.kappaB + run.inp.theta 0) +
        (5 / 2 : ℝ) * (M + reg.kappaGradF + run.inp.theta 0 * Real.sqrt n) /
          Real.sqrt reg.kappa1A := by rfl

/-- Nonnegativity `0 ≤ upsilon3 reg M` when `0 ≤ M`. -/
theorem upsilon3_nonneg {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {run : TRIPSQPRun d m n Ω} (reg : BarrierRegularity run) {M : ℝ} (hM : 0 ≤ M) :
    0 ≤ upsilon3 reg M := by
  rw [upsilon3_def]
  have hδ : 0 < run.inp.deltaMax := run.inp.hdeltaMax
  have hκ1 : 0 < reg.kappa1A := reg.hkappa1A_pos
  have hκC : 0 ≤ reg.kappaC := reg.hkappaC_nonneg
  have hκH : 0 ≤ reg.kappaH := reg.hkappaH_nonneg
  have hups : 0 ≤ reg.upsilonS := reg.upsilonS_nonneg
  have hκB : 0 ≤ reg.kappaB := zero_le_one.trans reg.hkappaB_ge_one
  have hθ0 : 0 < run.inp.theta 0 := run.inp.htheta_pos 0
  have hκg : 0 ≤ reg.kappaGradF := reg.hkappaGradF_nonneg
  positivity

/-- Deterministic threshold `μ̄` above which any candidate merit parameter satisfies the
predicted-reduction threshold condition. -/
noncomputable def barMuThreshold {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {run : TRIPSQPRun d m n Ω} (reg : BarrierRegularity run) (M : ℝ) : ℝ :=
  min run.inp.deltaMax run.inp.epsS +
    (reg.kappaC + reg.kappaH + reg.upsilonS) / (run.inp.zeta * Real.sqrt reg.kappa1A) +
    upsilon3 reg M

theorem barMuThreshold_def {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {run : TRIPSQPRun d m n Ω} (reg : BarrierRegularity run) (M : ℝ) :
    barMuThreshold reg M =
      min run.inp.deltaMax run.inp.epsS +
        (reg.kappaC + reg.kappaH + reg.upsilonS) / (run.inp.zeta * Real.sqrt reg.kappa1A) +
        upsilon3 reg M := by rfl

/-- Strict positivity `0 < barMuThreshold reg M` when `0 ≤ M`. -/
theorem barMuThreshold_pos {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {run : TRIPSQPRun d m n Ω} (reg : BarrierRegularity run) {M : ℝ} (hM : 0 ≤ M) :
    0 < barMuThreshold reg M := by
  rw [barMuThreshold_def]
  have hmin : 0 < min run.inp.deltaMax run.inp.epsS :=
    lt_min run.inp.hdeltaMax run.inp.hepsS.1
  have hmid :
      0 ≤ (reg.kappaC + reg.kappaH + reg.upsilonS) / (run.inp.zeta * Real.sqrt reg.kappa1A) := by
    have hnum : 0 ≤ reg.kappaC + reg.kappaH + reg.upsilonS :=
      add_nonneg (add_nonneg reg.hkappaC_nonneg reg.hkappaH_nonneg) reg.upsilonS_nonneg
    have hden : 0 < run.inp.zeta * Real.sqrt reg.kappa1A :=
      mul_pos run.inp.hzeta.1 (Real.sqrt_pos.mpr reg.hkappa1A_pos)
    exact div_nonneg hnum hden.le
  have hups : 0 ≤ upsilon3 reg M := upsilon3_nonneg reg hM
  linarith

/-! ### 2. Intermediate Predicted-Reduction Bound -/

private lemma vsnd_smul {ι₁ ι₂ : Type*} (c : ℝ) (v : EuclideanSpace ℝ (ι₁ ⊕ ι₂)) :
    vsnd (c • v) = c • vsnd v := by
  ext j
  simp

private lemma inner_toEuclideanLin_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℝ} (hW : W.IsSymm) (x y : EuclideanSpace ℝ ι) :
    ⟪x, W.toEuclideanLin y⟫_ℝ = ⟪W.toEuclideanLin x, y⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, star_trivial]
  change (W *ᵥ y.ofLp) ⬝ᵥ x.ofLp = y.ofLp ⬝ᵥ (W *ᵥ x.ofLp)
  rw [dotProduct_comm, Matrix.dotProduct_mulVec]
  conv_lhs => rw [← hW.eq]
  rw [Matrix.vecMul_transpose, dotProduct_comm]

private lemma opNorm_conj_le_of_opNorm_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : ‖P‖ ≤ 1) (W : Matrix ι ι ℝ) :
    ‖P * W * P‖ ≤ ‖W‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg W) fun u ↦ ?_
  change ‖(P * W * P).toEuclideanLin u‖ ≤ ‖W‖ * ‖u‖
  have hmul : (P * W * P).toEuclideanLin u =
      P.toEuclideanLin (W.toEuclideanLin (P.toEuclideanLin u)) := by
    apply WithLp.ofLp_injective 2
    change (P * W * P) *ᵥ u.ofLp = P *ᵥ (W *ᵥ (P *ᵥ u.ofLp))
    simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hmul]
  calc ‖P.toEuclideanLin (W.toEuclideanLin (P.toEuclideanLin u))‖
      ≤ ‖P‖ * ‖W.toEuclideanLin (P.toEuclideanLin u)‖ := norm_toEuclideanLin_le P _
    _ ≤ 1 * ‖W.toEuclideanLin (P.toEuclideanLin u)‖ :=
        mul_le_mul_of_nonneg_right hP (norm_nonneg _)
    _ = ‖W.toEuclideanLin (P.toEuclideanLin u)‖ := one_mul _
    _ ≤ ‖W‖ * ‖P.toEuclideanLin u‖ := norm_toEuclideanLin_le W _
    _ ≤ ‖W‖ * (‖P‖ * ‖u‖) :=
        mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le P u) (norm_nonneg W)
    _ ≤ ‖W‖ * (1 * ‖u‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hP (norm_nonneg u)) (norm_nonneg W)
    _ = ‖W‖ * ‖u‖ := by rw [one_mul]

private lemma sub_le_sqrt_sq_sub_sq {Δ u : ℝ} (hu0 : 0 ≤ u) (huΔ : u ≤ Δ) :
    Δ - u ≤ Real.sqrt (Δ ^ 2 - u ^ 2) := by
  have hsub0 : 0 ≤ Δ - u := sub_nonneg.mpr huΔ
  have hsq_nonneg : 0 ≤ Δ ^ 2 - u ^ 2 := by nlinarith
  have hsq : (Δ - u) ^ 2 ≤ (Real.sqrt (Δ ^ 2 - u ^ 2)) ^ 2 := by
    rw [Real.sq_sqrt hsq_nonneg]
    nlinarith
  exact (sq_le_sq₀ hsub0 (Real.sqrt_nonneg _)).mp hsq

private lemma cauchy_prod_lower_bound {g' g w a r r₀ ΔHat : ℝ}
    (hg' : 0 ≤ g') (hg : 0 ≤ g) (hw : 0 ≤ w) (ha : 0 ≤ a)
    (hr : 0 ≤ r) (hr_le : r ≤ ΔHat) (hr₀ : r₀ - a ≤ r) (hgg' : g - w * a ≤ g') :
    g * cauchyRadius r₀ g w - 3 * g * a - (w * a) * ΔHat ≤ g' * cauchyRadius r g' w := by
  have hΔHat : 0 ≤ ΔHat := hr.trans hr_le
  by_cases hw0 : w = 0
  · subst hw0
    rw [zero_mul, sub_zero] at hgg'
    rw [cauchyRadius_zero, cauchyRadius_zero, zero_mul, zero_mul, sub_zero]
    calc g * r₀ - 3 * g * a
        ≤ g * (r₀ - a) := by nlinarith
      _ ≤ g * r := mul_le_mul_of_nonneg_left hr₀ hg
      _ ≤ g' * r := mul_le_mul_of_nonneg_right hgg' hr
  · have hw_pos : 0 < w := lt_of_le_of_ne hw (Ne.symm hw0)
    rw [cauchyRadius_of_ne_zero _ _ hw0, cauchyRadius_of_ne_zero _ _ hw0]
    by_cases hga : g < w * a
    · have hdiv_le : g / w ≤ a := (div_le_iff₀ hw_pos).mpr (by linarith)
      have hmin_le : min r₀ (g / w) ≤ a := (min_le_right _ _).trans hdiv_le
      have hlhs : g * min r₀ (g / w) - 3 * g * a - (w * a) * ΔHat ≤ 0 := by
        have hgm : g * min r₀ (g / w) ≤ g * a := mul_le_mul_of_nonneg_left hmin_le hg
        have hwΔ : 0 ≤ (w * a) * ΔHat := by positivity
        nlinarith
      have hrhs : 0 ≤ g' * min r (g' / w) :=
        mul_nonneg hg' (le_min hr (div_nonneg hg' hw))
      exact hlhs.trans hrhs
    · push Not at hga
      let δ := w * a
      have hδ_nonneg : 0 ≤ δ := mul_nonneg hw ha
      have hgd_nonneg : 0 ≤ g - δ := sub_nonneg.mpr hga
      have hmin_shift : min r₀ (g / w) - a ≤ min r ((g - δ) / w) := by
        refine le_min ?_ ?_
        · linarith [min_le_left r₀ (g / w)]
        · have hrew : (g - δ) / w = g / w - a := by
            dsimp [δ]
            rw [sub_div, mul_div_cancel_left₀ a hw0]
          rw [hrew]
          linarith [min_le_right r₀ (g / w)]
      have hmin_nonneg : 0 ≤ min r ((g - δ) / w) :=
        le_min hr (div_nonneg hgd_nonneg hw)
      have hmin_le_hat : min r ((g - δ) / w) ≤ ΔHat :=
        (min_le_left _ _).trans hr_le
      have hmin_mono : min r ((g - δ) / w) ≤ min r (g' / w) :=
        min_le_min_left r (div_le_div_of_nonneg_right hgg' hw)
      calc g * min r₀ (g / w) - 3 * g * a - δ * ΔHat
          ≤ g * (min r₀ (g / w) - a) - δ * ΔHat := by nlinarith
        _ ≤ g * min r ((g - δ) / w) - δ * min r ((g - δ) / w) :=
            sub_le_sub (mul_le_mul_of_nonneg_left hmin_shift hg)
              (mul_le_mul_of_nonneg_left hmin_le_hat hδ_nonneg)
        _ = (g - δ) * min r ((g - δ) / w) := by ring
        _ ≤ g' * min r (g' / w) :=
            mul_le_mul hgg' hmin_mono hmin_nonneg hg'

private lemma norm_estPsi_le {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {run : TRIPSQPRun d m n Ω} (reg : BarrierRegularity run) {M : ℝ}
    (hGrad : HasBoundedGradError run M) (k : ℕ) (ω : Ω) :
    ‖estPsi (n := n) (run.barG k ω) (run.inp.theta k)‖ ≤
      M + reg.kappaGradF + run.inp.theta 0 * Real.sqrt n := by
  rw [estPsi_def]
  have hbarG : ‖run.barG k ω‖ ≤ M + reg.kappaGradF := by
    have heq : run.barG k ω =
        gradient run.f (run.x k ω) - (gradient run.f (run.x k ω) - run.barG k ω) := by abel
    calc ‖run.barG k ω‖
        = ‖gradient run.f (run.x k ω) - (gradient run.f (run.x k ω) - run.barG k ω)‖ := by
            conv_lhs => rw [heq]
      _ ≤ ‖gradient run.f (run.x k ω)‖ + ‖gradient run.f (run.x k ω) - run.barG k ω‖ :=
          norm_sub_le _ _
      _ ≤ reg.kappaGradF + M :=
          add_le_add (reg.hgradF_bdd k ω) ((hasBoundedGradError_def run M ▸ hGrad).2 k ω)
      _ = M + reg.kappaGradF := add_comm _ _
  have htheta : ‖-(run.inp.theta k • onesVec n)‖ ≤ run.inp.theta 0 * Real.sqrt n := by
    rw [norm_neg, norm_smul, Real.norm_of_nonneg (run.inp.htheta_pos k).le, norm_onesVec]
    exact mul_le_mul_of_nonneg_right (run.inp.theta_le_theta_zero k) (Real.sqrt_nonneg n)
  exact (norm_vcat_le_add _ _).trans (add_le_add hbarG htheta)

private lemma predAt_quad_decomp {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {run : TRIPSQPRun d m n Ω} (reg : BarrierRegularity run) {k : ℕ} {ω : Ω}
    (hacc : run.acc1At k ω) (μ : ℝ) :
    run.predAt k ω μ =
      tangentialQuadObj (estPsi (run.barG k ω) (run.inp.theta k)) (run.barW k ω)
          (run.wStep k ω) (run.tangentialStep k ω) +
        run.barGamma k ω * ⟪estPsi (run.barG k ω) (run.inp.theta k), run.vDir k ω⟫_ℝ +
        (1 / 2 : ℝ) * (run.barGamma k ω) ^ 2 *
          ⟪run.vDir k ω, (run.barW k ω).toEuclideanLin (run.vDir k ω)⟫_ℝ -
        μ * run.barGamma k ω * ‖run.vartheta k ω‖ := by
  let barPsi := estPsi (n := n) (run.barG k ω) (run.inp.theta k)
  let W := run.barW k ω
  let wStep := run.wStep k ω
  let tStep := run.tangentialStep k ω
  let v := run.vDir k ω
  let gam := run.barGamma k ω
  have hW_symm : W.IsSymm := by
    dsimp [W]
    rw [run.barW_def]
    exact isSymm_augmentedHessian (run.hbarH_symm k ω) (run.inp.theta k)
  have hw_eq : wStep = gam • v := by
    dsimp [wStep, gam, v]
    rw [run.wStep_def, rescaledNormalStep_def, ← run.vDir_def, ← run.barGamma_def]
  rw [run.predAt_def, predReduction_def, ← run.barW_def, ← run.vartheta_def, ← run.A_def]
  rw [(reg.vartheta_add_mul_dTilde hacc).2, run.dTilde_def]
  change ⟪barPsi, wStep + tStep⟫_ℝ + (1 / 2 : ℝ) * ⟪wStep + tStep, W.toEuclideanLin
        (wStep + tStep)⟫_ℝ + μ * (-gam * ‖run.vartheta k ω‖) =
    tangentialQuadObj barPsi W wStep tStep + gam * ⟪barPsi, v⟫_ℝ +
      (1 / 2 : ℝ) * gam ^ 2 * ⟪v, W.toEuclideanLin v⟫_ℝ - μ * gam * ‖run.vartheta k ω‖
  rw [tangentialQuadObj_def, map_add, inner_add_right, inner_add_left, inner_add_left,
    inner_add_right, inner_add_right, inner_toEuclideanLin_symm hW_symm wStep tStep,
    real_inner_comm tStep (W.toEuclideanLin wStep), hw_eq, map_smul, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right]
  ring

private lemma tangentialQuadObj_le_perturbed_cauchy {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (run : TRIPSQPRun d m n Ω) {k : ℕ} {ω : Ω} (hacc : run.acc1At k ω) :
    let barPsi := estPsi (n := n) (run.barG k ω) (run.inp.theta k)
    let P := nullProjector run.c run.h (run.x k ω) (run.s k ω)
    let g := ‖P.toEuclideanLin barPsi‖
    let r₀ := min (run.delta k ω) run.inp.epsS
    let ΔHat := tangentialRadius (run.delta k ω) (run.wStep k ω)
    tangentialQuadObj barPsi (run.barW k ω) (run.wStep k ω) (run.tangentialStep k ω) ≤
      -(run.inp.kappaFcd / 2) * g * cauchyRadius r₀ g ‖run.barW k ω‖ +
        (3 * run.inp.kappaFcd / 2) * g * (run.barGamma k ω * ‖run.vDir k ω‖) +
        (run.inp.kappaFcd / 2) * ΔHat * ‖run.barW k ω‖ *
          (run.barGamma k ω * ‖run.vDir k ω‖) := by
  intro barPsi P g r₀ ΔHat
  let W := run.barW k ω
  let wStep := run.wStep k ω
  let tStep := run.tangentialStep k ω
  let v := run.vDir k ω
  let gam := run.barGamma k ω
  let g' := ‖P.toEuclideanLin (barPsi + W.toEuclideanLin wStep)‖
  let r := min ΔHat (run.inp.epsS - ‖vsnd wStep‖)
  have hP_eq : P = Optimization.kerProjector (run.A k ω) := by
    dsimp [P]; rw [nullProjector_def, ← run.A_def]
  have hP_norm : ‖P‖ ≤ 1 := by
    rw [hP_eq]; exact Optimization.l2_opNorm_kerProjector_le_one (run.A k ω)
  have hw_eq : wStep = gam • v := by
    dsimp [wStep, gam, v]
    rw [run.wStep_def, rescaledNormalStep_def, ← run.vDir_def, ← run.barGamma_def]
  have hgam_pos : 0 < gam := by
    dsimp [gam, v]; rw [run.barGamma_def]
    exact (normalStepScale_pos_and_le_one run.inp.hzeta.1 run.inp.hepsS.1
      (run.delta_bounds k ω).1 (run.vDir k ω)).1
  have hgam_norm : gam * ‖v‖ ≤ run.inp.zeta * run.delta k ω ∧
      gam * ‖vsnd v‖ ≤ run.inp.zeta * run.inp.epsS := by
    dsimp [gam, v]; rw [run.barGamma_def]
    exact normalStepScale_mul_norm_le run.inp.hzeta.1.le run.inp.hepsS.1.le
      (run.delta_bounds k ω).1.le (run.vDir k ω)
  have htan_step :
      tangentialQuadObj barPsi W wStep tStep ≤
        -(run.inp.kappaFcd / 2) * g' * cauchyRadius r g' ‖W‖ := by
    have hv := run.tangentialStep_valid hacc
    rw [isTangentialStep_def] at hv
    have hstep4 :
        tangentialQuadObj barPsi W wStep tStep ≤
          -(run.inp.kappaFcd / 2) * g' * cauchyRadius r g' ‖P * W * P‖ := by
      dsimp only [g', r, ΔHat, W, wStep, tStep, barPsi]
      rw [hP_eq]
      exact hv.2.2.2
    have hPWP : ‖P * W * P‖ ≤ ‖W‖ := opNorm_conj_le_of_opNorm_le_one hP_norm W
    have hcauchy : cauchyRadius r g' ‖W‖ ≤ cauchyRadius r g' ‖P * W * P‖ :=
      cauchyRadius_anti_denom (norm_nonneg _) (norm_nonneg _) hPWP
    have hcoeff : -(run.inp.kappaFcd / 2) * g' ≤ 0 := by
      have hκ0 := run.inp.hkappaFcd.1.le
      have hg'0 : 0 ≤ g' := norm_nonneg _
      nlinarith
    exact hstep4.trans (by simpa only [mul_assoc] using
      mul_le_mul_of_nonpos_left hcauchy hcoeff)
  have hw_norm : ‖wStep‖ = gam * ‖v‖ := by
    rw [hw_eq, norm_smul, Real.norm_of_nonneg hgam_pos.le]
  have hvsnd_le_eps : ‖vsnd wStep‖ ≤ run.inp.epsS := by
    rw [hw_eq, vsnd_smul, norm_smul, Real.norm_of_nonneg hgam_pos.le]
    exact hgam_norm.2.trans (mul_le_of_le_one_left run.inp.hepsS.1.le run.inp.hzeta.2.le)
  have hr_nonneg : 0 ≤ r :=
    le_min (by dsimp [ΔHat]; rw [tangentialRadius_def]; exact Real.sqrt_nonneg _)
      (sub_nonneg.mpr hvsnd_le_eps)
  have ha_le_Δ : gam * ‖v‖ ≤ run.delta k ω :=
    hgam_norm.1.trans (mul_le_of_le_one_left (run.delta_bounds k ω).1.le run.inp.hzeta.2.le)
  have hΔ_sub_le_hat : run.delta k ω - gam * ‖v‖ ≤ ΔHat := by
    dsimp [ΔHat]; rw [tangentialRadius_def, hw_norm]
    exact sub_le_sqrt_sq_sub_sq (mul_nonneg hgam_pos.le (norm_nonneg v)) ha_le_Δ
  have hr₀_sub_le_r : r₀ - gam * ‖v‖ ≤ r := by
    refine le_min ?_ ?_
    · linarith [min_le_left (run.delta k ω) run.inp.epsS]
    · have hvsnd_le_a : ‖vsnd wStep‖ ≤ gam * ‖v‖ := hw_norm ▸ norm_vsnd_le wStep
      linarith [min_le_right (run.delta k ω) run.inp.epsS]
  have hgg' : g - ‖W‖ * (gam * ‖v‖) ≤ g' := by
    have htri : g ≤ g' + ‖P.toEuclideanLin (W.toEuclideanLin wStep)‖ := by
      dsimp [g, g']
      have heq : P.toEuclideanLin barPsi =
          P.toEuclideanLin (barPsi + W.toEuclideanLin wStep) -
            P.toEuclideanLin (W.toEuclideanLin wStep) := by
        rw [map_add, add_sub_cancel_right]
      conv_lhs => rw [heq]
      exact norm_sub_le _ _
    have hpW : ‖P.toEuclideanLin (W.toEuclideanLin wStep)‖ ≤ ‖W‖ * (gam * ‖v‖) := by
      calc ‖P.toEuclideanLin (W.toEuclideanLin wStep)‖
          ≤ ‖P‖ * ‖W.toEuclideanLin wStep‖ := norm_toEuclideanLin_le P _
        _ ≤ 1 * ‖W.toEuclideanLin wStep‖ := mul_le_mul_of_nonneg_right hP_norm (norm_nonneg _)
        _ = ‖W.toEuclideanLin wStep‖ := one_mul _
        _ ≤ ‖W‖ * ‖wStep‖ := norm_toEuclideanLin_le W wStep
        _ = ‖W‖ * (gam * ‖v‖) := by rw [hw_norm]
    linarith
  have hcauchy_lb :
      g * cauchyRadius r₀ g ‖W‖ - 3 * g * (gam * ‖v‖) - (‖W‖ * (gam * ‖v‖)) * ΔHat ≤
        g' * cauchyRadius r g' ‖W‖ :=
    cauchy_prod_lower_bound (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      (mul_nonneg hgam_pos.le (norm_nonneg v)) hr_nonneg (min_le_left _ _) hr₀_sub_le_r hgg'
  have hm := mul_le_mul_of_nonpos_left hcauchy_lb
    (show -(run.inp.kappaFcd / 2) ≤ 0 by linarith [run.inp.hkappaFcd.1])
  linarith [htan_step, hm]

/-- Upper bound on the candidate predicted reduction `run.predAt k ω μ` whenever the stationarity
accuracy gate holds, combining subspace Cauchy decrease on the tangential model with normal-step
perturbation bounds under `BarrierRegularity` and `HasBoundedGradError`. -/
theorem predAt_le_cauchy_add_upsilon3 {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {run : TRIPSQPRun d m n Ω} (reg : BarrierRegularity run) {M : ℝ}
    (hGrad : HasBoundedGradError run M) {k : ℕ} {ω : Ω} (hacc : run.acc1At k ω) (μ : ℝ) :
    run.predAt k ω μ ≤
      -(run.inp.kappaFcd / 2) *
          ‖(nullProjector run.c run.h (run.x k ω) (run.s k ω)).toEuclideanLin
              (estPsi (run.barG k ω) (run.inp.theta k))‖ *
          cauchyRadius (min (run.delta k ω) run.inp.epsS)
            ‖(nullProjector run.c run.h (run.x k ω) (run.s k ω)).toEuclideanLin
                (estPsi (run.barG k ω) (run.inp.theta k))‖
            ‖run.barW k ω‖ +
        upsilon3 reg M * run.barGamma k ω * ‖run.vartheta k ω‖ -
        μ * run.barGamma k ω * ‖run.vartheta k ω‖ := by
  let barPsi := estPsi (n := n) (run.barG k ω) (run.inp.theta k)
  let W := run.barW k ω
  let v := run.vDir k ω
  let gam := run.barGamma k ω
  let P := nullProjector run.c run.h (run.x k ω) (run.s k ω)
  let g := ‖P.toEuclideanLin barPsi‖
  let r₀ := min (run.delta k ω) run.inp.epsS
  let ΔHat := tangentialRadius (run.delta k ω) (run.wStep k ω)
  have hgam_bounds : 0 < gam ∧ gam ≤ 1 := by
    dsimp [gam]; rw [run.barGamma_def]
    exact normalStepScale_pos_and_le_one run.inp.hzeta.1 run.inp.hepsS.1
      (run.delta_bounds k ω).1 (run.vDir k ω)
  have hP_norm : ‖P‖ ≤ 1 := by
    dsimp [P]; rw [nullProjector_def]
    exact Optimization.l2_opNorm_kerProjector_le_one _
  have hg_le_psi : g ≤ ‖barPsi‖ := by
    calc g ≤ ‖P‖ * ‖barPsi‖ := norm_toEuclideanLin_le P barPsi
      _ ≤ 1 * ‖barPsi‖ := mul_le_mul_of_nonneg_right hP_norm (norm_nonneg barPsi)
      _ = ‖barPsi‖ := one_mul _
  have hlin_v : gam * ⟪barPsi, v⟫_ℝ ≤ gam * ‖barPsi‖ * ‖v‖ := by
    have hi : ⟪barPsi, v⟫_ℝ ≤ ‖barPsi‖ * ‖v‖ := real_inner_le_norm barPsi v
    calc gam * ⟪barPsi, v⟫_ℝ ≤ gam * (‖barPsi‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left hi hgam_bounds.1.le
      _ = gam * ‖barPsi‖ * ‖v‖ := by ring
  have hquad_v : (1 / 2 : ℝ) * gam ^ 2 * ⟪v, W.toEuclideanLin v⟫_ℝ ≤
      (1 / 2 : ℝ) * gam * ‖W‖ * ‖v‖ ^ 2 := by
    have hi : ⟪v, W.toEuclideanLin v⟫_ℝ ≤ ‖W‖ * ‖v‖ ^ 2 := by
      calc ⟪v, W.toEuclideanLin v⟫_ℝ ≤ ‖v‖ * ‖W.toEuclideanLin v‖ := real_inner_le_norm _ _
        _ ≤ ‖v‖ * (‖W‖ * ‖v‖) := mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le W v)
            (norm_nonneg v)
        _ = ‖W‖ * ‖v‖ ^ 2 := by ring
    have hgam2 : gam ^ 2 ≤ gam := by nlinarith [hgam_bounds.1, hgam_bounds.2]
    calc (1 / 2 : ℝ) * gam ^ 2 * ⟪v, W.toEuclideanLin v⟫_ℝ
        ≤ (1 / 2 : ℝ) * gam ^ 2 * (‖W‖ * ‖v‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hi (by positivity)
      _ ≤ (1 / 2 : ℝ) * gam * (‖W‖ * ‖v‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (1 / 2 : ℝ) * gam * ‖W‖ * ‖v‖ ^ 2 := by ring
  have hΔHat_nonneg : 0 ≤ ΔHat := by
    dsimp [ΔHat]; rw [tangentialRadius_def]; exact Real.sqrt_nonneg _
  have hΔHat_le_max : ΔHat ≤ run.inp.deltaMax := by
    dsimp [ΔHat]; rw [tangentialRadius_def]
    calc Real.sqrt ((run.delta k ω) ^ 2 - ‖run.wStep k ω‖ ^ 2)
        ≤ Real.sqrt ((run.delta k ω) ^ 2) := Real.sqrt_le_sqrt (sub_le_self _ (sq_nonneg _))
      _ = run.delta k ω := Real.sqrt_sq (run.delta_bounds k ω).1.le
      _ ≤ run.inp.deltaMax := (run.delta_bounds k ω).2
  have hv_le_theta : ‖v‖ ≤ ‖run.vartheta k ω‖ / Real.sqrt reg.kappa1A := by
    simpa only [inv_mul_eq_div] using reg.norm_vDir_le k ω
  have hv_le_const : ‖v‖ ≤ (reg.kappaC + reg.kappaH + reg.upsilonS) / Real.sqrt reg.kappa1A :=
    hv_le_theta.trans (div_le_div_of_nonneg_right (reg.norm_vartheta_le k ω)
      (Real.sqrt_nonneg _))
  have htan := tangentialQuadObj_le_perturbed_cauchy run hacc
  have hκ1 : run.inp.kappaFcd ≤ 1 := run.inp.hkappaFcd.2
  have h3g : (3 * run.inp.kappaFcd / 2) * g * (gam * ‖v‖) ≤
      (3 / 2 : ℝ) * ‖barPsi‖ * (gam * ‖v‖) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul (by linarith) hg_le_psi (norm_nonneg _) (by positivity))
      (mul_nonneg hgam_bounds.1.le (norm_nonneg v))
  have hΔW : (run.inp.kappaFcd / 2) * ΔHat * ‖W‖ * (gam * ‖v‖) ≤
      (1 / 2 : ℝ) * ΔHat * ‖W‖ * (gam * ‖v‖) := by
    have hnonneg : 0 ≤ ΔHat * ‖W‖ * (gam * ‖v‖) :=
      mul_nonneg (mul_nonneg hΔHat_nonneg (norm_nonneg W))
        (mul_nonneg hgam_bounds.1.le (norm_nonneg v))
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (by linarith) hnonneg
  have hpsi_term :
      (5 / 2 : ℝ) * ‖barPsi‖ * (gam * ‖v‖) ≤
        ((5 / 2 : ℝ) * (M + reg.kappaGradF + run.inp.theta 0 * Real.sqrt n) /
            Real.sqrt reg.kappa1A) * gam * ‖run.vartheta k ω‖ := by
    have hM_pos : 0 < M := (hasBoundedGradError_def run M ▸ hGrad).1
    have hκg := reg.hkappaGradF_nonneg
    have hθ0 := (run.inp.htheta_pos 0).le
    calc (5 / 2 : ℝ) * ‖barPsi‖ * (gam * ‖v‖)
        ≤ (5 / 2 : ℝ) * (M + reg.kappaGradF + run.inp.theta 0 * Real.sqrt n) *
            (gam * (‖run.vartheta k ω‖ / Real.sqrt reg.kappa1A)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (norm_estPsi_le reg hGrad k ω) (by norm_num))
            (mul_le_mul_of_nonneg_left hv_le_theta hgam_bounds.1.le)
            (mul_nonneg hgam_bounds.1.le (norm_nonneg v)) (by positivity)
      _ = ((5 / 2 : ℝ) * (M + reg.kappaGradF + run.inp.theta 0 * Real.sqrt n) /
            Real.sqrt reg.kappa1A) * gam * ‖run.vartheta k ω‖ := by ring
  have hW_term :
      ((1 / 2 : ℝ) * ΔHat + (1 / 2 : ℝ) * ‖v‖) * ‖W‖ * (gam * ‖v‖) ≤
        (run.inp.deltaMax / (2 * Real.sqrt reg.kappa1A) +
            (reg.kappaC + reg.kappaH + reg.upsilonS) / (2 * reg.kappa1A)) *
          (reg.kappaB + run.inp.theta 0) * gam * ‖run.vartheta k ω‖ := by
    have hsum_le : (1 / 2 : ℝ) * ΔHat + (1 / 2 : ℝ) * ‖v‖ ≤
        (1 / 2 : ℝ) * run.inp.deltaMax +
          (1 / 2 : ℝ) * ((reg.kappaC + reg.kappaH + reg.upsilonS) / Real.sqrt reg.kappa1A) := by
      linarith
    have hnum0 : 0 ≤ (reg.kappaC + reg.kappaH + reg.upsilonS) / Real.sqrt reg.kappa1A :=
      div_nonneg (add_nonneg (add_nonneg reg.hkappaC_nonneg reg.hkappaH_nonneg)
        reg.upsilonS_nonneg) (Real.sqrt_nonneg _)
    have hδm := run.inp.hdeltaMax.le
    have hWB_pos : 0 ≤ reg.kappaB + run.inp.theta 0 :=
      add_nonneg (zero_le_one.trans reg.hkappaB_ge_one) (run.inp.htheta_pos 0).le
    have hprod_le :
        ((1 / 2 : ℝ) * ΔHat + (1 / 2 : ℝ) * ‖v‖) * ‖W‖ * (gam * ‖v‖) ≤
          ((1 / 2 : ℝ) * run.inp.deltaMax +
              (1 / 2 : ℝ) *
                ((reg.kappaC + reg.kappaH + reg.upsilonS) / Real.sqrt reg.kappa1A)) *
            (reg.kappaB + run.inp.theta 0) *
            (gam * (‖run.vartheta k ω‖ / Real.sqrt reg.kappa1A)) :=
      mul_le_mul
        (mul_le_mul hsum_le (reg.opNorm_barW_le k ω).1 (norm_nonneg W) (by positivity))
        (mul_le_mul_of_nonneg_left hv_le_theta hgam_bounds.1.le)
        (mul_nonneg hgam_bounds.1.le (norm_nonneg v)) (by positivity)
    have hsqrt_ne : Real.sqrt reg.kappa1A ≠ 0 := (Real.sqrt_pos.mpr reg.hkappa1A_pos).ne'
    have hsq_k1 : Real.sqrt reg.kappa1A * Real.sqrt reg.kappa1A = reg.kappa1A :=
      Real.mul_self_sqrt reg.hkappa1A_pos.le
    refine hprod_le.trans_eq ?_
    calc ((1 / 2 : ℝ) * run.inp.deltaMax +
            (1 / 2 : ℝ) *
              ((reg.kappaC + reg.kappaH + reg.upsilonS) / Real.sqrt reg.kappa1A)) *
          (reg.kappaB + run.inp.theta 0) *
          (gam * (‖run.vartheta k ω‖ / Real.sqrt reg.kappa1A))
        = (run.inp.deltaMax / (2 * Real.sqrt reg.kappa1A) +
            (reg.kappaC + reg.kappaH + reg.upsilonS) /
              (2 * (Real.sqrt reg.kappa1A * Real.sqrt reg.kappa1A))) *
          (reg.kappaB + run.inp.theta 0) * gam * ‖run.vartheta k ω‖ := by field_simp [hsqrt_ne]
      _ = (run.inp.deltaMax / (2 * Real.sqrt reg.kappa1A) +
            (reg.kappaC + reg.kappaH + reg.upsilonS) / (2 * reg.kappa1A)) *
          (reg.kappaB + run.inp.theta 0) * gam * ‖run.vartheta k ω‖ := by rw [hsq_k1]
  rw [predAt_quad_decomp reg hacc μ, upsilon3_def]
  change tangentialQuadObj barPsi W (run.wStep k ω) (run.tangentialStep k ω) +
      gam * ⟪barPsi, v⟫_ℝ + (1 / 2 : ℝ) * gam ^ 2 * ⟪v, W.toEuclideanLin v⟫_ℝ -
      μ * gam * ‖run.vartheta k ω‖ ≤
    -(run.inp.kappaFcd / 2) * g * cauchyRadius r₀ g ‖W‖ +
      ((run.inp.deltaMax / (2 * Real.sqrt reg.kappa1A) +
          (reg.kappaC + reg.kappaH + reg.upsilonS) / (2 * reg.kappa1A)) *
        (reg.kappaB + run.inp.theta 0) +
        (5 / 2 : ℝ) * (M + reg.kappaGradF + run.inp.theta 0 * Real.sqrt n) /
          Real.sqrt reg.kappa1A) * gam * ‖run.vartheta k ω‖ - μ * gam * ‖run.vartheta k ω‖
  linarith [htan, h3g, hΔW, hlin_v, hquad_v, hpsi_term, hW_term]

/-! ### 3. Merit-Threshold Sufficiency -/

private lemma cauchy_stationarity_split {κfcd r₀ g θv q w : ℝ}
    (hκ0 : 0 ≤ κfcd) (hκ1 : κfcd ≤ 1) (hr₀ : 0 ≤ r₀)
    (hg : 0 ≤ g) (hθv : 0 ≤ θv) (hq : 0 ≤ q) (hq_le : q ≤ g + θv) (hw : 0 ≤ w) :
    (κfcd / 2) * q * cauchyRadius r₀ q w ≤
      (κfcd / 2) * g * cauchyRadius r₀ g w + r₀ * θv := by
  by_cases hcase1 : w = 0 ∨ r₀ ≤ g / w
  · have hcg_eq : cauchyRadius r₀ g w = r₀ := by
      rcases hcase1 with rfl | hle
      · exact cauchyRadius_zero r₀ g
      · by_cases hw0 : w = 0
        · subst hw0; exact cauchyRadius_zero r₀ g
        · rw [cauchyRadius_of_ne_zero _ _ hw0, min_eq_left hle]
    have hcq_le : cauchyRadius r₀ q w ≤ r₀ := by
      by_cases hw0 : w = 0
      · subst hw0; rw [cauchyRadius_zero]
      · rw [cauchyRadius_of_ne_zero _ _ hw0]; exact min_le_left _ _
    rw [hcg_eq]
    calc (κfcd / 2) * q * cauchyRadius r₀ q w
        ≤ (κfcd / 2) * q * r₀ :=
          mul_le_mul_of_nonneg_left hcq_le (mul_nonneg (by positivity) hq)
      _ ≤ (κfcd / 2) * (g + θv) * r₀ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hq_le (by positivity)) hr₀
      _ = (κfcd / 2) * g * r₀ + (κfcd / 2) * (r₀ * θv) := by ring
      _ ≤ (κfcd / 2) * g * r₀ + 1 * (r₀ * θv) :=
          add_le_add_right (mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hr₀ hθv)) _
      _ = (κfcd / 2) * g * r₀ + r₀ * θv := by ring
  · push Not at hcase1
    obtain ⟨hw0, hlt⟩ := hcase1
    rw [cauchyRadius_of_ne_zero _ _ hw0, cauchyRadius_of_ne_zero _ _ hw0, min_eq_right hlt.le]
    have hcq_nonneg : 0 ≤ min r₀ (q / w) := le_min hr₀ (div_nonneg hq hw)
    have hq_div : min r₀ (q / w) ≤ (g + θv) / w :=
      (min_le_right _ _).trans (div_le_div_of_nonneg_right hq_le hw)
    calc (κfcd / 2) * q * min r₀ (q / w)
        ≤ (κfcd / 2) * (g + θv) * min r₀ (q / w) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hq_le (by positivity)) hcq_nonneg
      _ = (κfcd / 2) * g * min r₀ (q / w) + (κfcd / 2) * θv * min r₀ (q / w) := by ring
      _ ≤ (κfcd / 2) * g * ((g + θv) / w) + (κfcd / 2) * θv * r₀ :=
          add_le_add
            (mul_le_mul_of_nonneg_left hq_div (by positivity))
            (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))
      _ = (κfcd / 2) * g * (g / w) + (κfcd / 2) * ((g / w) * θv) + (κfcd / 2) * (r₀ * θv) := by
          rw [add_div]; ring
      _ ≤ (κfcd / 2) * g * (g / w) + (1 / 2 : ℝ) * (r₀ * θv) + (1 / 2 : ℝ) * (r₀ * θv) := by
          have h1 : (κfcd / 2) * ((g / w) * θv) ≤ (1 / 2 : ℝ) * (r₀ * θv) :=
            mul_le_mul (by linarith)
              (mul_le_mul_of_nonneg_right hlt.le hθv)
              (mul_nonneg (div_nonneg hg hw) hθv) (by norm_num)
          have h2 : (κfcd / 2) * (r₀ * θv) ≤ (1 / 2 : ℝ) * (r₀ * θv) :=
            mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hr₀ hθv)
          linarith
      _ = (κfcd / 2) * g * (g / w) + r₀ * θv := by ring

private lemma min_delta_epsS_le_mul_barGamma {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {run : TRIPSQPRun d m n Ω} (reg : BarrierRegularity run) (k : ℕ) (ω : Ω) :
    min (run.delta k ω) run.inp.epsS ≤
      (min run.inp.deltaMax run.inp.epsS +
          (reg.kappaC + reg.kappaH + reg.upsilonS) / (run.inp.zeta * Real.sqrt reg.kappa1A)) *
        run.barGamma k ω := by
  have hmid_nonneg :
      0 ≤ (reg.kappaC + reg.kappaH + reg.upsilonS) / (run.inp.zeta * Real.sqrt reg.kappa1A) := by
    have hnum : 0 ≤ reg.kappaC + reg.kappaH + reg.upsilonS :=
      add_nonneg (add_nonneg reg.hkappaC_nonneg reg.hkappaH_nonneg) reg.upsilonS_nonneg
    have hden : 0 < run.inp.zeta * Real.sqrt reg.kappa1A :=
      mul_pos run.inp.hzeta.1 (Real.sqrt_pos.mpr reg.hkappa1A_pos)
    exact div_nonneg hnum hden.le
  have hgam_pos : 0 < run.barGamma k ω := by
    rw [run.barGamma_def]
    exact (normalStepScale_pos_and_le_one run.inp.hzeta.1 run.inp.hepsS.1
      (run.delta_bounds k ω).1 (run.vDir k ω)).1
  have hor := normalStepScale_eq_one_or_ge (Δ := run.delta k ω) run.inp.hzeta.1.le
    run.inp.hepsS.1.le (run.vDir k ω)
  rw [← run.barGamma_def] at hor
  rcases hor with hgam1 | ⟨hv_pos, hgam_ge⟩
  · rw [hgam1, mul_one]
    have hmin_le : min (run.delta k ω) run.inp.epsS ≤ min run.inp.deltaMax run.inp.epsS :=
      min_le_min_right run.inp.epsS (run.delta_bounds k ω).2
    linarith
  · rw [min_comm] at hgam_ge
    have hmul : run.inp.zeta * min (run.delta k ω) run.inp.epsS ≤
        run.barGamma k ω * ‖run.vDir k ω‖ := (div_le_iff₀ hv_pos).mp hgam_ge
    have hr₀_le : min (run.delta k ω) run.inp.epsS ≤
        (‖run.vDir k ω‖ / run.inp.zeta) * run.barGamma k ω := by
      rw [div_mul_eq_mul_div, le_div_iff₀ run.inp.hzeta.1]
      linarith
    have hv_le :
        ‖run.vDir k ω‖ / run.inp.zeta ≤
          (reg.kappaC + reg.kappaH + reg.upsilonS) / (run.inp.zeta * Real.sqrt reg.kappa1A) := by
      have hv_bound : ‖run.vDir k ω‖ ≤
          (reg.kappaC + reg.kappaH + reg.upsilonS) / Real.sqrt reg.kappa1A := by
        have hv1 : ‖run.vDir k ω‖ ≤ ‖run.vartheta k ω‖ / Real.sqrt reg.kappa1A := by
          simpa only [inv_mul_eq_div] using reg.norm_vDir_le k ω
        exact hv1.trans
          (div_le_div_of_nonneg_right (reg.norm_vartheta_le k ω) (Real.sqrt_nonneg _))
      calc ‖run.vDir k ω‖ / run.inp.zeta
          ≤ ((reg.kappaC + reg.kappaH + reg.upsilonS) / Real.sqrt reg.kappa1A) / run.inp.zeta :=
            div_le_div_of_nonneg_right hv_bound run.inp.hzeta.1.le
        _ = (reg.kappaC + reg.kappaH + reg.upsilonS) /
              (run.inp.zeta * Real.sqrt reg.kappa1A) := by
            rw [div_div, mul_comm]
    have hmin_pos : 0 ≤ min run.inp.deltaMax run.inp.epsS :=
      le_min run.inp.hdeltaMax.le run.inp.hepsS.1.le
    calc min (run.delta k ω) run.inp.epsS
        ≤ (‖run.vDir k ω‖ / run.inp.zeta) * run.barGamma k ω := hr₀_le
      _ ≤ ((reg.kappaC + reg.kappaH + reg.upsilonS) /
            (run.inp.zeta * Real.sqrt reg.kappa1A)) * run.barGamma k ω :=
          mul_le_mul_of_nonneg_right hv_le hgam_pos.le
      _ ≤ (min run.inp.deltaMax run.inp.epsS +
            (reg.kappaC + reg.kappaH + reg.upsilonS) /
              (run.inp.zeta * Real.sqrt reg.kappa1A)) * run.barGamma k ω :=
          mul_le_mul_of_nonneg_right (by linarith) hgam_pos.le

/-- Whenever the stationarity accuracy gate holds and `μ ≥ barMuThreshold reg M`, the predicted
reduction `run.predAt k ω μ` satisfies the merit-parameter decrease threshold
`run.predThreshAt k ω`. -/
theorem predAt_le_predThreshAt_of_ge {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {run : TRIPSQPRun d m n Ω} (reg : BarrierRegularity run) {M : ℝ}
    (hGrad : HasBoundedGradError run M) {k : ℕ} {ω : Ω} (hacc : run.acc1At k ω)
    {μ : ℝ} (hμ : barMuThreshold reg M ≤ μ) :
    run.predAt k ω μ ≤ run.predThreshAt k ω := by
  have happ1 := predAt_le_cauchy_add_upsilon3 reg hGrad hacc μ
  let g := ‖(nullProjector run.c run.h (run.x k ω) (run.s k ω)).toEuclideanLin
      (estPsi (run.barG k ω) (run.inp.theta k))‖
  let θv := ‖run.vartheta k ω‖
  let q := ‖run.barQ k ω‖
  let w := ‖run.barW k ω‖
  let r₀ := min (run.delta k ω) run.inp.epsS
  have hq_le : q ≤ g + θv := by
    dsimp [q, g, θv]
    rw [run.barQ_def, estStationarity_def, ← run.vartheta_def]
    exact norm_vcat_le_add _ _
  have hr₀_nonneg : 0 ≤ r₀ :=
    le_min (run.delta_bounds k ω).1.le run.inp.hepsS.1.le
  have hsplit :
      (run.inp.kappaFcd / 2) * q * cauchyRadius r₀ q w ≤
        (run.inp.kappaFcd / 2) * g * cauchyRadius r₀ g w + r₀ * θv :=
    cauchy_stationarity_split run.inp.hkappaFcd.1.le run.inp.hkappaFcd.2 hr₀_nonneg
      (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hq_le (norm_nonneg _)
  have hgam_pos : 0 < run.barGamma k ω := by
    rw [run.barGamma_def]
    exact (normalStepScale_pos_and_le_one run.inp.hzeta.1 run.inp.hepsS.1
      (run.delta_bounds k ω).1 (run.vDir k ω)).1
  have hr₀_gamma :
      r₀ + upsilon3 reg M * run.barGamma k ω ≤ μ * run.barGamma k ω := by
    have h1 := min_delta_epsS_le_mul_barGamma reg k ω
    have h2 : barMuThreshold reg M * run.barGamma k ω ≤ μ * run.barGamma k ω :=
      mul_le_mul_of_nonneg_right hμ hgam_pos.le
    rw [barMuThreshold_def] at h2
    linarith
  have htail :
      r₀ * θv + upsilon3 reg M * run.barGamma k ω * θv ≤ μ * run.barGamma k ω * θv := by
    have hm := mul_le_mul_of_nonneg_right hr₀_gamma (norm_nonneg (run.vartheta k ω))
    linarith
  rw [run.predThreshAt_def, predThreshold_def]
  change run.predAt k ω μ ≤ -(run.inp.kappaFcd / 2) * q * cauchyRadius r₀ q w
  change run.predAt k ω μ ≤
      -(run.inp.kappaFcd / 2) * g * cauchyRadius r₀ g w +
        upsilon3 reg M * run.barGamma k ω * θv -
        μ * run.barGamma k ω * θv at happ1
  linarith

/-! ### 4. Merit-Parameter Loop Termination and Pathwise Stabilization -/

private lemma prevMu_pos {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (run : TRIPSQPRun d m n Ω) (k : ℕ) (ω : Ω) : 0 < run.prevMu k ω := by
  cases k with
  | zero => rw [run.prevMu_zero]; exact run.inp.hmu0
  | succ k => rw [run.prevMu_succ]; exact run.barMu_pos k ω

/-- Under `BarrierRegularity` and `HasBoundedGradError`, the merit-parameter `while` loop
terminates in finitely many geometric updates at every iteration where the stationarity accuracy
gate holds. -/
theorem whileLoopTerminates_of_hasBoundedGradError {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {run : TRIPSQPRun d m n Ω} (reg : BarrierRegularity run) {M : ℝ}
    (hGrad : HasBoundedGradError run M) :
    WhileLoopTerminates run := by
  rw [whileLoopTerminates_def]
  intro k ω hacc
  exact (whileUpdateMu_le_of_threshold_bound run.inp.hrho (prevMu_pos run k ω)
    (fun μ hμ ↦ predAt_le_predThreshAt_of_ge reg hGrad hacc hμ)).1

private lemma barMu_le_max_rho_threshold {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {run : TRIPSQPRun d m n Ω} (reg : BarrierRegularity run) {M : ℝ}
    (hGrad : HasBoundedGradError run M) (k : ℕ) (ω : Ω) :
    run.barMu k ω ≤ max run.inp.mu0 (run.inp.rho * barMuThreshold reg M) := by
  induction k with
  | zero =>
      rw [run.barMu_eq 0 ω, run.prevMu_zero]
      classical
      split_ifs with hacc
      · exact (whileUpdateMu_le_of_threshold_bound run.inp.hrho run.inp.hmu0
          (fun μ hμ ↦ predAt_le_predThreshAt_of_ge reg hGrad hacc hμ)).2
      · exact le_max_left _ _
  | succ k ih =>
      rw [run.barMu_eq (k + 1) ω, run.prevMu_succ]
      classical
      split_ifs with hacc
      · have hle := (whileUpdateMu_le_of_threshold_bound run.inp.hrho (run.barMu_pos k ω)
          (fun μ hμ ↦ predAt_le_predThreshAt_of_ge reg hGrad hacc hμ)).2
        exact hle.trans (max_le ih (le_max_right _ _))
      · exact ih

private lemma barMu_jump_ge_rho_mul {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (run : TRIPSQPRun d m n Ω) {k : ℕ} {ω : Ω}
    (hlt : run.barMu k ω < run.barMu (k + 1) ω) :
    run.inp.rho * run.barMu k ω ≤ run.barMu (k + 1) ω := by
  have heq := run.barMu_eq (k + 1) ω
  rw [run.prevMu_succ] at heq
  classical
  by_cases hacc : run.acc1At (k + 1) ω
  · simp only [hacc, ↓reduceIte] at heq
    rw [whileUpdateMu_def] at heq
    by_cases hex :
        ∃ l : ℕ, run.predAt (k + 1) ω (run.inp.rho ^ l * run.barMu k ω) ≤
          run.predThreshAt (k + 1) ω
    · simp only [hex, ↓reduceDIte] at heq
      cases hfind : Nat.find hex with
      | zero =>
          rw [hfind, pow_zero, one_mul] at heq
          exact absurd heq hlt.ne'
      | succ l =>
          rw [heq]
          have h1 : 1 ≤ Nat.find hex := by omega
          calc run.inp.rho * run.barMu k ω
              = run.inp.rho ^ 1 * run.barMu k ω := by rw [pow_one]
            _ ≤ run.inp.rho ^ (Nat.find hex) * run.barMu k ω :=
                mul_le_mul_of_nonneg_right
                  (pow_le_pow_right₀ run.inp.hrho.le h1) (run.barMu_pos k ω).le
    · simp only [hex, ↓reduceDIte] at heq
      exact absurd heq hlt.ne'
  · simp only [hacc, ↓reduceIte] at heq
    exact absurd heq hlt.ne'

private lemma exists_stabilize_of_jump_bdd {ρ : ℝ} (hρ : 1 < ρ) {f : ℕ → ℝ}
    (hf_mono : Monotone f) (hf_jump : ∀ k : ℕ, f k < f (k + 1) → ρ * f k ≤ f (k + 1)) :
    ∀ (n k₀ : ℕ), (∀ k : ℕ, f k < ρ ^ n * f k₀) → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → f k = f K
  | 0, k₀, h => by
      have hk₀ := h k₀
      rw [pow_zero, one_mul] at hk₀
      exact absurd hk₀ (lt_irrefl _)
  | n + 1, k₀, h => by
      by_cases hconst : ∀ m : ℕ, k₀ ≤ m → f (m + 1) ≤ f m
      · refine ⟨k₀, fun k hk ↦ ?_⟩
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
        clear hk
        induction j with
        | zero => simp
        | succ j ihj =>
            have h1 : f (k₀ + j + 1) ≤ f (k₀ + j) := hconst (k₀ + j) (Nat.le_add_right k₀ j)
            have h2 : f (k₀ + j) ≤ f (k₀ + j + 1) := hf_mono (Nat.le_succ (k₀ + j))
            rw [← add_assoc]
            exact (le_antisymm h1 h2).trans ihj
      · push Not at hconst
        obtain ⟨m, hm, hlt⟩ := hconst
        have hstep : ρ * f k₀ ≤ f (m + 1) :=
          (mul_le_mul_of_nonneg_left (hf_mono hm) (zero_lt_one.trans hρ).le).trans
            (hf_jump m hlt)
        refine exists_stabilize_of_jump_bdd hρ hf_mono hf_jump n (m + 1) (fun k ↦ ?_)
        calc f k < ρ ^ (n + 1) * f k₀ := h k
          _ = ρ ^ n * (ρ * f k₀) := by rw [pow_succ]; ring
          _ ≤ ρ ^ n * f (m + 1) :=
              mul_le_mul_of_nonneg_left hstep (pow_nonneg (zero_lt_one.trans hρ).le n)

/-- Under `BarrierRegularity` and `HasBoundedGradError`, there exists a pathwise finite index
`KBar : Ω → ℕ` after which the merit parameter `μ̄_k` stabilizes at a value bounded by the
deterministic constant `max run.inp.mu0 (run.inp.rho * barMuThreshold reg M)`. -/
theorem exists_meritStabilizes_of_hasBoundedGradError {d m n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {run : TRIPSQPRun d m n Ω} (reg : BarrierRegularity run) {M : ℝ}
    (hGrad : HasBoundedGradError run M) :
    ∃ KBar : Ω → ℕ,
      MeritStabilizes run KBar (max run.inp.mu0 (run.inp.rho * barMuThreshold reg M)) := by
  classical
  let muHat := max run.inp.mu0 (run.inp.rho * barMuThreshold reg M)
  have hmuHat_pos : 0 < muHat := run.inp.hmu0.trans_le (le_max_left _ _)
  have hTerm := whileLoopTerminates_of_hasBoundedGradError reg hGrad
  have hstab : ∀ ω : Ω, ∃ K : ℕ, ∀ k : ℕ, K ≤ k → run.barMu k ω = run.barMu K ω := by
    intro ω
    have hf0 : 0 < run.barMu 0 ω := run.barMu_pos 0 ω
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (muHat / run.barMu 0 ω) run.inp.hrho
    have hlt_pow : muHat < run.inp.rho ^ N * run.barMu 0 ω :=
      (div_lt_iff₀ hf0).mp hN
    exact exists_stabilize_of_jump_bdd run.inp.hrho (run.barMu_mono ω)
      (fun k hk ↦ barMu_jump_ge_rho_mul run hk) N 0
      (fun k ↦ (barMu_le_max_rho_threshold reg hGrad k ω).trans_lt hlt_pow)
  refine ⟨fun ω ↦ Nat.find (hstab ω), ?_⟩
  rw [meritStabilizes_def]
  refine ⟨hmuHat_pos, fun ω k hk ↦ ?_⟩
  exact ⟨Nat.find_spec (hstab ω) k hk,
    barMu_le_max_rho_threshold reg hGrad (Nat.find (hstab ω)) ω,
    fun hacc ↦ hTerm.predVal_le_predThreshAt hacc⟩

/-- When the initial merit parameter satisfies `μ̄_0 ≤ ρ * barMuThreshold reg M`, the merit
parameter sequence `{μ̄_k}` stabilizes below the deterministic upper bound
`ρ * barMuThreshold reg M`. -/
theorem exists_meritStabilizes_rho_barMuThreshold {d m n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {run : TRIPSQPRun d m n Ω} (reg : BarrierRegularity run) {M : ℝ}
    (hGrad : HasBoundedGradError run M)
    (hmu0 : run.inp.mu0 ≤ run.inp.rho * barMuThreshold reg M) :
    ∃ KBar : Ω → ℕ, MeritStabilizes run KBar (run.inp.rho * barMuThreshold reg M) := by
  obtain ⟨KBar, hStab⟩ := exists_meritStabilizes_of_hasBoundedGradError reg hGrad
  rw [max_eq_right hmu0] at hStab
  exact ⟨KBar, hStab⟩

end Papers.arxiv_2603_10230
