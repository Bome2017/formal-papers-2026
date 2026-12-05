module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Runkai Feng, Jie Shen, Haijun Yu, "Fast
   Jacobi Spectral Methods and Closure Approximations for the Homogeneous FENE Model of Complex
   Fluids", arXiv:2602.07752, https://arxiv.org/abs/2602.07752. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Papers.arxiv_2602_07752.Defs
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram

import PaperLib.NumericalAnalysis.TimeIntegration.DiscreteGronwall
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2602_07752.ShenIdentity

/-!
# Semi-Implicit BDF2 Well-Posedness, Stability, and Analytical Checks

Establishes the complete Section 3 analysis of the semi-implicit BDF2 variational scheme for the
homogeneous 3D FENE Fokker–Planck equation from Feng, Shen, and Yu (`arXiv:2602.07752`), together
with analytical derivations from Sections 2, 5.2, and 6.1 under standard Lean axioms:

- Continuous bilinear form `bdf2BilinCLM`, convection functional `convectionCLM`, right-hand side
  functional `bdf2RhsCLM`, coercivity `isCoercive_bdf2BilinCLM`, existence and uniqueness
  (`bdf2_existsUnique_solution`, Theorem 3.1), and non-vacuity (`exists_valid_bdf2_params`).
- Discrete BDF2 energy `bdf2Energy`, Hilbert-space algebraic identity `bdf2_inner_identity`,
  convection Young estimate `convectionForm_young_le`, trajectory predicate `IsBDF2Trajectory`,
  unconditional Case I stability (`bdf2_stability_caseI`), uniform-in-`dt` Case II stability
  (`bdf2_stability_caseII_uniform`), literal Case II stability (`bdf2_stability_caseII`,
  Theorem 3.2), and the Case II proof-step arithmetic note (`paper_proof_gamma_counterexample`).
- Low-Deborah-number time-step scaling (`dtBound_tendsto_zero_of_fixed_s` and
  `dtBound_of_proportional_scaling`, Remark 3.1).
- Pointwise weighted weak-form transformation (`weighted_weak_form_transform`), irrotational
  steady-state Fokker–Planck flux identity (`fEqD_steady_state_flux_zero`), method of manufactured
  solutions verification (`mms_time_deriv`, `mms_spatial_flux_zero`), and the FENE-P equilibrium
  factor-of-2 check (`feneP_equilibrium_factor_check`).
-/

public section

noncomputable section

namespace Papers.arxiv_2602_07752

open Filter MeasureTheory Set WeightedSobolev
open scoped InnerProductSpace Matrix Real Topology

/-! ### Section 1: Continuous Forms, Coercivity, and Theorem 3.1 (Existence & Uniqueness) -/

private def valueInnerCLM (s : ℝ) : FeneH1 s →L[ℝ] FeneH1 s →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦ ⟪WeightedH1.value u, WeightedH1.value v⟫_ℝ
          map_add' := fun v₁ v₂ ↦ by rw [WeightedH1.value_add, inner_add_right]
          map_smul' := fun c v ↦ by
            simp only [WeightedH1.value_smul, real_inner_smul_right,
              RingHom.id_apply, smul_eq_mul] }
      map_add' := fun u₁ u₂ ↦ by
        ext v; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
          WeightedH1.value_add, inner_add_left]
      map_smul' := fun c u ↦ by
        ext v; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
          WeightedH1.value_smul, real_inner_smul_left, RingHom.id_apply, smul_eq_mul] }
    1 (fun u v ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, one_mul]
      calc |⟪WeightedH1.value u, WeightedH1.value v⟫_ℝ|
          ≤ ‖WeightedH1.value u‖ * ‖WeightedH1.value v‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖u‖ * ‖v‖ :=
            mul_le_mul (WeightedH1.norm_value_le u) (WeightedH1.norm_value_le v)
              (norm_nonneg _) (norm_nonneg _))

private def gradInnerCLM (s : ℝ) : FeneH1 s →L[ℝ] FeneH1 s →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦ ⟪WeightedH1.gradient u, WeightedH1.gradient v⟫_ℝ
          map_add' := fun v₁ v₂ ↦ by rw [WeightedH1.gradient_add, inner_add_right]
          map_smul' := fun c v ↦ by
            simp only [WeightedH1.gradient_smul, real_inner_smul_right, RingHom.id_apply,
              smul_eq_mul] }
      map_add' := fun u₁ u₂ ↦ by
        ext v; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
          WeightedH1.gradient_add, inner_add_left]
      map_smul' := fun c u ↦ by
        ext v; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
          WeightedH1.gradient_smul, real_inner_smul_left, RingHom.id_apply, smul_eq_mul] }
    1 (fun u v ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, one_mul]
      calc |⟪WeightedH1.gradient u, WeightedH1.gradient v⟫_ℝ|
          ≤ ‖WeightedH1.gradient u‖ * ‖WeightedH1.gradient v‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖u‖ * ‖v‖ :=
            mul_le_mul (WeightedH1.norm_gradient_le u) (WeightedH1.norm_gradient_le v)
              (norm_nonneg _) (norm_nonneg _))

/-- The elliptic BDF2 bilinear form as a continuous bilinear map
`FeneH1 s →L[ℝ] FeneH1 s →L[ℝ] ℝ` for $s > 1$. -/
def bdf2BilinCLM {b s De dt : ℝ} (hs : 1 < s) : FeneH1 s →L[ℝ] FeneH1 s →L[ℝ] ℝ :=
  (3 / (2 * dt)) • valueInnerCLM s + (1 / De) • gradInnerCLM s +
    ((b - 2 * s) / De) • fenePotentialCLM hs

/-- Evaluation formula for `bdf2BilinCLM`. -/
@[simp] theorem bdf2BilinCLM_apply {b s De dt : ℝ} (hs : 1 < s) (u v : FeneH1 s) :
    bdf2BilinCLM (b := b) (De := De) (dt := dt) hs u v = bdf2Bilin b s De dt u v := by
  simp only [bdf2BilinCLM, add_apply, smul_apply, fenePotentialCLM_apply, smul_eq_mul,
    bdf2Bilin_def]
  rfl

private theorem memLp_convectionVec (s : ℝ) (K : Matrix (Fin 3) (Fin 3) ℝ) (f : FeneL2 s) :
    MemLp (fun q ↦ f q • matMulConfig K q) 2 (feneMeasure s) := by
  have hK_eq : matMulConfig K = fun q ↦ matMulConfigCLM K q := funext (matMulConfig_apply K)
  have hK_meas : AEStronglyMeasurable (matMulConfig K) (feneMeasure s) := by
    rw [hK_eq]
    exact (matMulConfigCLM K).continuous.aestronglyMeasurable
  refine ((Lp.memLp f).norm.const_mul ‖matMulConfigCLM K‖).mono'
    ((Lp.aestronglyMeasurable f).smul hK_meas) ?_
  filter_upwards [ae_restrict_mem unitBall.isOpen.measurableSet] with q hq
  rw [norm_smul, mul_comm (‖f q‖)]
  exact mul_le_mul_of_nonneg_right (norm_matMulConfig_le_opNorm K hq) (norm_nonneg _)

private def convectionVecLp (s : ℝ) (K : Matrix (Fin 3) (Fin 3) ℝ) (f : FeneL2 s) :
    Lp ConfigSpace 2 (feneMeasure s) :=
  (memLp_convectionVec s K f).toLp (fun q ↦ f q • matMulConfig K q)

private theorem norm_convectionVecLp_le (s : ℝ) (K : Matrix (Fin 3) (Fin 3) ℝ) (f : FeneL2 s) :
    ‖convectionVecLp s K f‖ ≤ ‖matMulConfigCLM K‖ * ‖f‖ := by
  let g : FeneL2 s := ‖matMulConfigCLM K‖ • f
  have hle : eLpNorm (⇑(convectionVecLp s K f) : ConfigSpace → ConfigSpace) 2 (feneMeasure s) ≤
      eLpNorm (⇑g : ConfigSpace → ℝ) 2 (feneMeasure s) := by
    refine eLpNorm_mono_ae (Lp.aestronglyMeasurable (convectionVecLp s K f)) ?_
    filter_upwards [(memLp_convectionVec s K f).coeFn_toLp,
      Lp.coeFn_smul ‖matMulConfigCLM K‖ f,
      ae_restrict_mem unitBall.isOpen.measurableSet] with q hq hg hqu
    dsimp only [convectionVecLp, g]
    rw [hq, hg, Pi.smul_apply, norm_smul, norm_smul, norm_norm, mul_comm (‖f q‖)]
    exact mul_le_mul_of_nonneg_right (norm_matMulConfig_le_opNorm K hqu) (norm_nonneg _)
  have h1 : ‖convectionVecLp s K f‖ ≤ ‖g‖ := by
    rw [Lp.norm_def (convectionVecLp s K f), Lp.norm_def g]
    exact ENNReal.toReal_mono ((Lp.memLp g).eLpNorm_lt_top.ne) hle
  simpa [g, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using h1

private theorem convectionForm_eq_inner (s : ℝ) (K : Matrix (Fin 3) (Fin 3) ℝ)
    (f : FeneL2 s) (v : FeneH1 s) :
    convectionForm s K f v = ⟪convectionVecLp s K f, WeightedH1.gradient v⟫_ℝ := by
  rw [inner_feneVecL2_eq_weightedVecInner, weightedVecInner_def, convectionForm_def]
  refine integral_congr_ae ?_
  have hae := (ae_restrict_weightedLebesgue_iff (aemeasurable_feneWeight s)
    (ae_pos_feneWeight s)).mp (memLp_convectionVec s K f).coeFn_toLp
  filter_upwards [hae] with q hq
  dsimp only [convectionVecLp]
  rw [hq, real_inner_smul_left]

/-- The convection functional $v \mapsto (f, (\bm{K}\cdot\bm{q})\cdot\nabla v)_s$ as a continuous
linear functional in `StrongDual ℝ (FeneH1 s)`. -/
def convectionCLM (s : ℝ) (K : Matrix (Fin 3) (Fin 3) ℝ) (f : FeneL2 s) :
    StrongDual ℝ (FeneH1 s) :=
  (innerSL ℝ (convectionVecLp s K f)).comp WeightedH1.gradientL

/-- Evaluation formula for `convectionCLM`. -/
@[simp] theorem convectionCLM_apply (s : ℝ) (K : Matrix (Fin 3) (Fin 3) ℝ)
    (f : FeneL2 s) (v : FeneH1 s) :
    convectionCLM s K f v = convectionForm s K f v := by
  rw [convectionForm_eq_inner]
  simp [convectionCLM, WeightedH1.gradientL_apply]

/-- Cauchy–Schwarz bound for the convection pairing:
$|(f, (\bm{K}\cdot\bm{q})\cdot\nabla v)_s| \le \|\bm{K}\|_{\mathrm{op}} \|f\|_s \|\nabla v\|_s$. -/
theorem abs_convectionForm_le (s : ℝ) (K : Matrix (Fin 3) (Fin 3) ℝ)
    (f : FeneL2 s) (v : FeneH1 s) :
    |convectionForm s K f v| ≤ ‖matMulConfigCLM K‖ * ‖f‖ * ‖WeightedH1.gradient v‖ := by
  rw [convectionForm_eq_inner]
  calc |⟪convectionVecLp s K f, WeightedH1.gradient v⟫_ℝ|
      ≤ ‖convectionVecLp s K f‖ * ‖WeightedH1.gradient v‖ := abs_real_inner_le_norm _ _
    _ ≤ (‖matMulConfigCLM K‖ * ‖f‖) * ‖WeightedH1.gradient v‖ :=
        mul_le_mul_of_nonneg_right (norm_convectionVecLp_le s K f) (norm_nonneg _)

/-- The BDF2 right-hand side functional $L(v)$ as an element of `StrongDual ℝ (FeneH1 s)`. -/
def bdf2RhsCLM (s dt : ℝ) (K : Matrix (Fin 3) (Fin 3) ℝ) (hCurr hPrev : FeneL2 s) :
    StrongDual ℝ (FeneH1 s) :=
  (1 / (2 * dt)) • ((innerSL ℝ ((4 : ℝ) • hCurr - hPrev)).comp WeightedH1.valueL) +
    convectionCLM s K ((2 : ℝ) • hCurr - hPrev)

/-- Evaluation formula for `bdf2RhsCLM`. -/
@[simp] theorem bdf2RhsCLM_apply (s dt : ℝ) (K : Matrix (Fin 3) (Fin 3) ℝ)
    (hCurr hPrev : FeneL2 s) (v : FeneH1 s) :
    bdf2RhsCLM s dt K hCurr hPrev v = bdf2Rhs s dt K hCurr hPrev v := by
  simp only [bdf2RhsCLM, bdf2Rhs_def, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    WeightedH1.valueL_apply, innerSL_apply_apply, convectionCLM_apply, smul_eq_mul]

/-- Coercivity of the elliptic BDF2 bilinear form `bdf2BilinCLM` on $H^1_s(\Omega)$. -/
theorem isCoercive_bdf2BilinCLM {b s De dt : ℝ} (hs : 1 < s) (hsb : s ≤ b / 2)
    (hDe : 0 < De) (hdt : 0 < dt)
    (hcond : s < b / 2 → ((b - 2 * s) / De) * gammaThreshold s < 3 / (2 * dt)) :
    IsCoercive (bdf2BilinCLM (b := b) (De := De) (dt := dt) hs) := by
  rcases eq_or_lt_of_le hsb with rfl | hlt
  · refine ⟨min (3 / (2 * dt)) (1 / De), lt_min (by positivity) (by positivity), fun u ↦ ?_⟩
    rw [bdf2BilinCLM_apply, bdf2Bilin_def]
    have hzero : b - 2 * (b / 2) = 0 := by ring
    rw [hzero, zero_div, zero_mul, add_zero, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, mul_assoc, ← sq,
      WeightedH1.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
    have h1 := min_le_left (3 / (2 * dt)) (1 / De)
    have h2 := min_le_right (3 / (2 * dt)) (1 / De)
    nlinarith [sq_nonneg ‖WeightedH1.value u‖, sq_nonneg ‖WeightedH1.gradient u‖]
  · have hb2s : b - 2 * s ≠ 0 := by linarith
    have hα : 0 < (b - 2 * s) / De := div_pos (by linarith) hDe
    have hstrict := hcond hlt
    let γ : ℝ := (gammaThreshold s + (3 / (2 * dt)) / ((b - 2 * s) / De)) / 2
    have hγ_gt : gammaThreshold s < γ := by
      dsimp [γ]
      have hdiv : gammaThreshold s < (3 / (2 * dt)) / ((b - 2 * s) / De) :=
        (lt_div_iff₀' hα).mpr hstrict
      linarith
    have hαγ_lt : ((b - 2 * s) / De) * γ < 3 / (2 * dt) := by
      dsimp [γ]
      have hrew : ((b - 2 * s) / De) *
            ((gammaThreshold s + (3 / (2 * dt)) / ((b - 2 * s) / De)) / 2) =
          (((b - 2 * s) / De) * gammaThreshold s + 3 / (2 * dt)) / 2 := by
        field_simp [hb2s, hDe.ne', hdt.ne']
      rw [hrew]
      linarith
    let lam : ℝ := 3 / (2 * dt) - ((b - 2 * s) / De) * γ
    have hlam : 0 < lam := sub_pos.mpr hαγ_lt
    refine ⟨min lam (1 / De), lt_min hlam (by positivity), fun u ↦ ?_⟩
    rw [bdf2BilinCLM_apply, bdf2Bilin_def, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, mul_assoc, ← sq,
      WeightedH1.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
    have hshen : 0 ≤ γ * ‖WeightedH1.value u‖ ^ 2 + fenePotentialForm s u u := by
      have hpos := shen_positivity hs hγ_gt u
      have hβ0 : 0 ≤ betaDissipation s γ * weightedNormSq (s - 2) (WeightedH1.value u) :=
        mul_nonneg (betaDissipation_pos hs hγ_gt).le (weightedNormSq_nonneg _ _)
      linarith
    have hsplit : (3 / (2 * dt)) * ‖WeightedH1.value u‖ ^ 2 +
          (1 / De) * ‖WeightedH1.gradient u‖ ^ 2 +
          ((b - 2 * s) / De) * fenePotentialForm s u u =
        lam * ‖WeightedH1.value u‖ ^ 2 + (1 / De) * ‖WeightedH1.gradient u‖ ^ 2 +
          ((b - 2 * s) / De) * (γ * ‖WeightedH1.value u‖ ^ 2 + fenePotentialForm s u u) := by
      dsimp [lam]; ring
    rw [hsplit]
    have h1 := min_le_left lam (1 / De)
    have h2 := min_le_right lam (1 / De)
    have hterm : 0 ≤ ((b - 2 * s) / De) *
        (γ * ‖WeightedH1.value u‖ ^ 2 + fenePotentialForm s u u) :=
      mul_nonneg hα.le hshen
    nlinarith [sq_nonneg ‖WeightedH1.value u‖, sq_nonneg ‖WeightedH1.gradient u‖]

/-- **Existence and Uniqueness of the BDF2 Step**: under $1 < s \le b / 2$, $\mathrm{De} > 0$,
$\Delta t > 0$, and $\frac{b - 2s}{\mathrm{De}} \gamma(s) < \frac{3}{2\Delta t}$ when $s < b / 2$,
for any given $h^{n-1}, h^n \in L^2_s(\Omega)$, the semi-implicit BDF2 variational problem admits
a unique solution $h^{n+1} \in H^1_s(\Omega)$. -/
theorem bdf2_existsUnique_solution {b s De dt : ℝ} (hs : 1 < s) (hsb : s ≤ b / 2)
    (hDe : 0 < De) (hdt : 0 < dt)
    (hcond : s < b / 2 → ((b - 2 * s) / De) * gammaThreshold s < 3 / (2 * dt))
    (K : Matrix (Fin 3) (Fin 3) ℝ) (hPrev hCurr : FeneL2 s) :
    ∃! hNext : FeneH1 s, IsBDF2StepSolution b s De dt K hPrev hCurr hNext := by
  let _ : CompleteSpace (FeneH1 s) := completeSpace_feneH1 s
  have hcoerc := isCoercive_bdf2BilinCLM (b := b) (De := De) (dt := dt) hs hsb hDe hdt hcond
  obtain ⟨u, hu, huniq⟩ := hcoerc.existsUnique_forall_eq (bdf2RhsCLM s dt K hCurr hPrev)
  refine ⟨u, ?_, ?_⟩
  · dsimp only
    rw [isBDF2StepSolution_iff_bdf2Bilin_eq_bdf2Rhs]
    intro g
    simpa only [bdf2BilinCLM_apply, bdf2RhsCLM_apply] using hu g
  · intro v hv
    rw [isBDF2StepSolution_iff_bdf2Bilin_eq_bdf2Rhs] at hv
    exact huniq v fun g ↦ by simpa only [bdf2BilinCLM_apply, bdf2RhsCLM_apply] using hv g

/-- Non-vacuity of the parameter hypotheses in `bdf2_existsUnique_solution` (witnessed in the
strict regime $1 < s < b / 2$). -/
theorem exists_valid_bdf2_params :
    ∃ b s De dt : ℝ, 1 < s ∧ s < b / 2 ∧ 0 < De ∧ 0 < dt ∧
      ((b - 2 * s) / De) * gammaThreshold s < 3 / (2 * dt) := by
  refine ⟨6, 2, 1, 1 / 10, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [gammaThreshold_def]
  norm_num

/-! ### Section 2: BDF2 Energy Stability (Case I and Case II) -/

/-- Discrete BDF2 modified energy $\mathcal{E}^{n+1} = \|h^{n+1}\|_s^2 + \|2h^{n+1} - h^n\|_s^2$. -/
def bdf2Energy (s : ℝ) (hCurr hPrev : FeneL2 s) : ℝ :=
  ‖hCurr‖ ^ 2 + ‖(2 : ℝ) • hCurr - hPrev‖ ^ 2

/-- Defining formula for `bdf2Energy`. -/
theorem bdf2Energy_def (s : ℝ) (hCurr hPrev : FeneL2 s) :
    bdf2Energy s hCurr hPrev = ‖hCurr‖ ^ 2 + ‖(2 : ℝ) • hCurr - hPrev‖ ^ 2 := by
  rfl

/-- `bdf2Energy` is nonnegative. -/
theorem bdf2Energy_nonneg (s : ℝ) (hCurr hPrev : FeneL2 s) : 0 ≤ bdf2Energy s hCurr hPrev := by
  rw [bdf2Energy_def]
  positivity

/-- Exact Hilbert-space BDF2 algebraic identity:
$2\langle 3a - 4b + c, a\rangle = \|a\|^2 + \|2a - b\|^2 - \|b\|^2 - \|2b - c\|^2
  + \|a - 2b + c\|^2$. -/
theorem bdf2_inner_identity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b c : E) :
    2 * ⟪(3 : ℝ) • a - (4 : ℝ) • b + c, a⟫_ℝ =
      ‖a‖ ^ 2 + ‖(2 : ℝ) • a - b‖ ^ 2 - ‖b‖ ^ 2 - ‖(2 : ℝ) • b - c‖ ^ 2 +
        ‖a - (2 : ℝ) • b + c‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm b a, real_inner_comm c a, real_inner_comm c b]
  ring

/-- Young's inequality estimate for the convection pairing:
$(f, (\bm{K}\cdot\bm{q})\cdot\nabla v)_s \le \frac{1}{2\mathrm{De}}\|\nabla v\|_s^2
  + \frac{\mathrm{De}\|\bm{K}\|_{\mathrm{op}}^2}{2}\|f\|_s^2$. -/
theorem convectionForm_young_le {s De : ℝ} (hDe : 0 < De)
    (K : Matrix (Fin 3) (Fin 3) ℝ) (f : FeneL2 s) (v : FeneH1 s) :
    convectionForm s K f v ≤
      (1 / (2 * De)) * ‖WeightedH1.gradient v‖ ^ 2 +
        (De * ‖matMulConfigCLM K‖ ^ 2 / 2) * ‖f‖ ^ 2 := by
  have habs := (le_abs_self _).trans (abs_convectionForm_le s K f v)
  have hsq : 0 ≤ (‖WeightedH1.gradient v‖ - De * (‖matMulConfigCLM K‖ * ‖f‖)) ^ 2 / (2 * De) :=
    div_nonneg (sq_nonneg _) (by positivity)
  have hid :
      (1 / (2 * De)) * ‖WeightedH1.gradient v‖ ^ 2 +
        (De * ‖matMulConfigCLM K‖ ^ 2 / 2) * ‖f‖ ^ 2 -
        ‖matMulConfigCLM K‖ * ‖f‖ * ‖WeightedH1.gradient v‖ =
      (‖WeightedH1.gradient v‖ - De * (‖matMulConfigCLM K‖ * ‖f‖)) ^ 2 / (2 * De) := by
    field_simp [hDe.ne']
    ring
  linarith

/-- Extracts the $L^2_s(\Omega)$ value at step $k$ along a BDF2 trajectory starting from
$h^0, h^1 \in L^2_s(\Omega)$ and $h^k \in H^1_s(\Omega)$ for $k \ge 2$. -/
def bdf2TrajVal (s : ℝ) (h0 h1 : FeneL2 s) (h : ℕ → FeneH1 s) : ℕ → FeneL2 s
  | 0 => h0
  | 1 => h1
  | k + 2 => WeightedH1.value (h (k + 2))

/-- Value of `bdf2TrajVal` at step `0`. -/
@[simp] theorem bdf2TrajVal_zero (s : ℝ) (h0 h1 : FeneL2 s) (h : ℕ → FeneH1 s) :
    bdf2TrajVal s h0 h1 h 0 = h0 := by rfl

/-- Value of `bdf2TrajVal` at step `1`. -/
@[simp] theorem bdf2TrajVal_one (s : ℝ) (h0 h1 : FeneL2 s) (h : ℕ → FeneH1 s) :
    bdf2TrajVal s h0 h1 h 1 = h1 := by rfl

/-- Value of `bdf2TrajVal` at step `k + 2`. -/
@[simp] theorem bdf2TrajVal_add_two (s : ℝ) (h0 h1 : FeneL2 s) (h : ℕ → FeneH1 s) (k : ℕ) :
    bdf2TrajVal s h0 h1 h (k + 2) = WeightedH1.value (h (k + 2)) := by rfl

/-- For `2 ≤ k`, `bdf2TrajVal s h0 h1 h k` equals `WeightedH1.value (h k)`. -/
theorem bdf2TrajVal_of_two_le (s : ℝ) (h0 h1 : FeneL2 s) (h : ℕ → FeneH1 s)
    {k : ℕ} (hk : 2 ≤ k) :
    bdf2TrajVal s h0 h1 h k = WeightedH1.value (h k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

/-- Trajectory predicate stating that `h (n + 1)` solves the semi-implicit BDF2 variational scheme
for every time step `1 ≤ n < N`, starting from initial data `h0, h1 : FeneL2 s`. -/
def IsBDF2Trajectory (b s De dt : ℝ) (K : Matrix (Fin 3) (Fin 3) ℝ)
    (h0 h1 : FeneL2 s) (h : ℕ → FeneH1 s) (N : ℕ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → n < N →
    IsBDF2StepSolution b s De dt K
      (bdf2TrajVal s h0 h1 h (n - 1)) (bdf2TrajVal s h0 h1 h n) (h (n + 1))

/-- Defining equivalence for `IsBDF2Trajectory`. -/
@[simp] theorem isBDF2Trajectory_iff (b s De dt : ℝ) (K : Matrix (Fin 3) (Fin 3) ℝ)
    (h0 h1 : FeneL2 s) (h : ℕ → FeneH1 s) (N : ℕ) :
    IsBDF2Trajectory b s De dt K h0 h1 h N ↔
      ∀ n : ℕ, 1 ≤ n → n < N →
        IsBDF2StepSolution b s De dt K
          (bdf2TrajVal s h0 h1 h (n - 1)) (bdf2TrajVal s h0 h1 h n) (h (n + 1)) :=
  Iff.rfl

private theorem sum_range_eq_sum_Ico_one {M : Type*} [AddCommMonoid M] (f : ℕ → M)
    {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.range (N - 1), f (k + 1) = ∑ n ∈ Finset.Ico 1 N, f n := by
  refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.mem_Ico]
    omega
  · intro k₁ _ k₂ _ h; omega
  · intro n hn
    rw [Finset.mem_Ico] at hn
    exact ⟨n - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro _ _; rfl

private def bdf2BaseSum (s De dt : ℝ) (h0 h1 : FeneL2 s) (h : ℕ → FeneH1 s) (N : ℕ) : ℝ :=
  ‖bdf2TrajVal s h0 h1 h N‖ ^ 2 +
    ‖(2 : ℝ) • bdf2TrajVal s h0 h1 h N - bdf2TrajVal s h0 h1 h (N - 1)‖ ^ 2 +
    ∑ n ∈ Finset.Ico 1 N,
      ‖bdf2TrajVal s h0 h1 h (n + 1) - (2 : ℝ) • bdf2TrajVal s h0 h1 h n +
        bdf2TrajVal s h0 h1 h (n - 1)‖ ^ 2 +
    (2 * dt / De) * ∑ n ∈ Finset.Ico 1 N, ‖WeightedH1.gradient (h (n + 1))‖ ^ 2

private def bdf2CaseIILhs (b s De dt γ : ℝ) (h0 h1 : FeneL2 s) (h : ℕ → FeneH1 s) (N : ℕ) : ℝ :=
  bdf2BaseSum s De dt h0 h1 h N +
    (4 * dt * (b - 2 * s) / De) * betaDissipation s γ *
      ∑ n ∈ Finset.Ico 1 N, weightedNormSq (s - 2) (WeightedH1.value (h (n + 1)))

private theorem bdf2_cumul_eq_Ico_caseII {b s De dt γ : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (h0 h1 : FeneL2 s) (h : ℕ → FeneH1 s) :
    let v := bdf2TrajVal s h0 h1 h
    bdf2Energy s (v (N - 1 + 1)) (v (N - 1)) +
        ∑ k ∈ Finset.range (N - 1),
          (‖v (k + 2) - (2 : ℝ) • v (k + 1) + v k‖ ^ 2 +
            (2 * dt / De) * ‖WeightedH1.gradient (h (k + 2))‖ ^ 2 +
            (4 * dt * ((b - 2 * s) / De)) * betaDissipation s γ *
              weightedNormSq (s - 2) (WeightedH1.value (h (k + 2)))) =
      bdf2CaseIILhs b s De dt γ h0 h1 h N := by
  intro v
  have hN1 : N - 1 + 1 = N := by omega
  have hs1 : ∑ k ∈ Finset.range (N - 1), ‖v (k + 2) - (2 : ℝ) • v (k + 1) + v k‖ ^ 2 =
      ∑ n ∈ Finset.Ico 1 N, ‖v (n + 1) - (2 : ℝ) • v n + v (n - 1)‖ ^ 2 :=
    sum_range_eq_sum_Ico_one (fun n ↦ ‖v (n + 1) - (2 : ℝ) • v n + v (n - 1)‖ ^ 2) hN
  have hs2 : ∑ k ∈ Finset.range (N - 1), ‖WeightedH1.gradient (h (k + 2))‖ ^ 2 =
      ∑ n ∈ Finset.Ico 1 N, ‖WeightedH1.gradient (h (n + 1))‖ ^ 2 :=
    sum_range_eq_sum_Ico_one (fun n ↦ ‖WeightedH1.gradient (h (n + 1))‖ ^ 2) hN
  have hs3 : ∑ k ∈ Finset.range (N - 1),
        weightedNormSq (s - 2) (WeightedH1.value (h (k + 2))) =
      ∑ n ∈ Finset.Ico 1 N, weightedNormSq (s - 2) (WeightedH1.value (h (n + 1))) :=
    sum_range_eq_sum_Ico_one
      (fun n ↦ weightedNormSq (s - 2) (WeightedH1.value (h (n + 1)))) hN
  dsimp only [bdf2CaseIILhs, bdf2BaseSum]
  rw [hN1, bdf2Energy_def, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, hs1, hs2, hs3]
  ring

private theorem bdf2_cumul_eq_Ico_caseI {s De dt : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (h0 h1 : FeneL2 s) (h : ℕ → FeneH1 s) :
    let v := bdf2TrajVal s h0 h1 h
    bdf2Energy s (v (N - 1 + 1)) (v (N - 1)) +
        ∑ k ∈ Finset.range (N - 1),
          (‖v (k + 2) - (2 : ℝ) • v (k + 1) + v k‖ ^ 2 +
            (2 * dt / De) * ‖WeightedH1.gradient (h (k + 2))‖ ^ 2) =
      bdf2BaseSum s De dt h0 h1 h N := by
  simpa [bdf2CaseIILhs, sub_self] using
    bdf2_cumul_eq_Ico_caseII (b := 2 * s) (De := De) (dt := dt) (γ := 0) hN h0 h1 h

private theorem bdf2_step_energy_ineq {b s De dt : ℝ} (hDe : 0 < De) (hdt : 0 < dt)
    (K : Matrix (Fin 3) (Fin 3) ℝ) (hPrev hCurr : FeneL2 s) (hNext : FeneH1 s)
    (hsol : IsBDF2StepSolution b s De dt K hPrev hCurr hNext) :
    bdf2Energy s (WeightedH1.value hNext) hCurr - bdf2Energy s hCurr hPrev +
        ‖WeightedH1.value hNext - (2 : ℝ) • hCurr + hPrev‖ ^ 2 +
        (2 * dt / De) * ‖WeightedH1.gradient hNext‖ ^ 2 +
        (4 * dt * ((b - 2 * s) / De)) * fenePotentialForm s hNext hNext ≤
      (2 * dt * De * ‖matMulConfigCLM K‖ ^ 2) * bdf2Energy s hCurr hPrev := by
  have heq := (isBDF2StepSolution_iff_bdf2Bilin_eq_bdf2Rhs b s De dt K hPrev hCurr hNext).mp
    hsol hNext
  rw [bdf2Bilin_def, bdf2Rhs_def] at heq
  have hlin :
      ⟪(3 : ℝ) • WeightedH1.value hNext - (4 : ℝ) • hCurr + hPrev,
          WeightedH1.value hNext⟫_ℝ =
        3 * ⟪WeightedH1.value hNext, WeightedH1.value hNext⟫_ℝ -
          ⟪(4 : ℝ) • hCurr - hPrev, WeightedH1.value hNext⟫_ℝ := by
    have hvec : (3 : ℝ) • WeightedH1.value hNext - (4 : ℝ) • hCurr + hPrev =
        (3 : ℝ) • WeightedH1.value hNext - ((4 : ℝ) • hCurr - hPrev) := by abel
    rw [hvec, inner_sub_left, real_inner_smul_left]
  have hmul := congrArg (fun x ↦ 4 * dt * x) heq
  have hid := bdf2_inner_identity (WeightedH1.value hNext) hCurr hPrev
  have hconv := convectionForm_young_le hDe K ((2 : ℝ) • hCurr - hPrev) hNext
  have hdtne : dt ≠ 0 := hdt.ne'
  have hDene : De ≠ 0 := hDe.ne'
  have htime_eq :
      4 * dt * (3 / (2 * dt) * ⟪WeightedH1.value hNext, WeightedH1.value hNext⟫_ℝ) -
        4 * dt * (1 / (2 * dt) * ⟪(4 : ℝ) • hCurr - hPrev, WeightedH1.value hNext⟫_ℝ) =
      2 * ⟪(3 : ℝ) • WeightedH1.value hNext - (4 : ℝ) • hCurr + hPrev,
          WeightedH1.value hNext⟫_ℝ := by
    rw [hlin]
    field_simp [hdtne]
    ring
  have hgrad_id : 4 * dt * (1 / De * ‖WeightedH1.gradient hNext‖ ^ 2) =
      (4 * dt / De) * ‖WeightedH1.gradient hNext‖ ^ 2 := by
    field_simp [hDene]
  have hconv_mul : 4 * dt * convectionForm s K ((2 : ℝ) • hCurr - hPrev) hNext ≤
      (2 * dt / De) * ‖WeightedH1.gradient hNext‖ ^ 2 +
        (2 * dt * De * ‖matMulConfigCLM K‖ ^ 2) * ‖(2 : ℝ) • hCurr - hPrev‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hconv (by positivity : 0 ≤ 4 * dt)
    have h2 : 4 * dt * ((1 / (2 * De)) * ‖WeightedH1.gradient hNext‖ ^ 2 +
          (De * ‖matMulConfigCLM K‖ ^ 2 / 2) * ‖(2 : ℝ) • hCurr - hPrev‖ ^ 2) =
        (2 * dt / De) * ‖WeightedH1.gradient hNext‖ ^ 2 +
          (2 * dt * De * ‖matMulConfigCLM K‖ ^ 2) * ‖(2 : ℝ) • hCurr - hPrev‖ ^ 2 := by
      field_simp [hDene]
      ring
    linarith
  have hEn : ‖(2 : ℝ) • hCurr - hPrev‖ ^ 2 ≤ bdf2Energy s hCurr hPrev := by
    rw [bdf2Energy_def]; linarith [sq_nonneg ‖hCurr‖]
  have hEn_mul : (2 * dt * De * ‖matMulConfigCLM K‖ ^ 2) * ‖(2 : ℝ) • hCurr - hPrev‖ ^ 2 ≤
      (2 * dt * De * ‖matMulConfigCLM K‖ ^ 2) * bdf2Energy s hCurr hPrev :=
    mul_le_mul_of_nonneg_left hEn (by positivity)
  rw [real_inner_self_eq_norm_sq (WeightedH1.gradient hNext), mul_add, mul_add, mul_add] at hmul
  rw [bdf2Energy_def] at hEn_mul
  rw [bdf2Energy_def, bdf2Energy_def]
  have hrew : 4 * dt * (((b - 2 * s) / De) * fenePotentialForm s hNext hNext) =
      (4 * dt * ((b - 2 * s) / De)) * fenePotentialForm s hNext hNext := by ring
  have h42 : (4 * dt / De) * ‖WeightedH1.gradient hNext‖ ^ 2 =
      (2 * dt / De) * ‖WeightedH1.gradient hNext‖ ^ 2 +
        (2 * dt / De) * ‖WeightedH1.gradient hNext‖ ^ 2 := by ring
  linarith [hmul, hid, htime_eq, hgrad_id, hrew, hconv_mul, hEn_mul, h42]

/-- **BDF2 Stability, Case I ($s = b / 2$)**: unconditionally stable for every $\Delta t > 0$,
satisfying the explicit discrete Grönwall energy estimate on $[0, T]$. -/
theorem bdf2_stability_caseI {b s De dt T : ℝ} (hsb : s = b / 2)
    (hDe : 0 < De) (hdt : 0 < dt) {N : ℕ} (hN : 1 ≤ N) (hT : (N : ℝ) * dt ≤ T)
    (K : Matrix (Fin 3) (Fin 3) ℝ) (h0 h1 : FeneL2 s) (h : ℕ → FeneH1 s)
    (htraj : IsBDF2Trajectory b s De dt K h0 h1 h N) :
    ‖bdf2TrajVal s h0 h1 h N‖ ^ 2 +
        ‖(2 : ℝ) • bdf2TrajVal s h0 h1 h N - bdf2TrajVal s h0 h1 h (N - 1)‖ ^ 2 +
        ∑ n ∈ Finset.Ico 1 N,
          ‖bdf2TrajVal s h0 h1 h (n + 1) - (2 : ℝ) • bdf2TrajVal s h0 h1 h n +
            bdf2TrajVal s h0 h1 h (n - 1)‖ ^ 2 +
        (2 * dt / De) * ∑ n ∈ Finset.Ico 1 N, ‖WeightedH1.gradient (h (n + 1))‖ ^ 2 ≤
      bdf2Energy s h1 h0 * Real.exp (2 * De * ‖matMulConfigCLM K‖ ^ 2 * T) := by
  let v := bdf2TrajVal s h0 h1 h
  let E : ℕ → ℝ := fun k ↦ bdf2Energy s (v (k + 1)) (v k)
  let D : ℕ → ℝ := fun k ↦
    ‖v (k + 2) - (2 : ℝ) • v (k + 1) + v k‖ ^ 2 +
      (2 * dt / De) * ‖WeightedH1.gradient (h (k + 2))‖ ^ 2
  let U : ℕ → ℝ := fun m ↦ E m + ∑ k ∈ Finset.range m, D k
  let B : ℝ := 2 * dt * De * ‖matMulConfigCLM K‖ ^ 2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hD_nonneg : ∀ k, 0 ≤ D k := fun k ↦ by dsimp [D]; positivity
  have hE_le_U : ∀ k, E k ≤ U k := fun k ↦ by
    dsimp [U]
    linarith [Finset.sum_nonneg (s := Finset.range k) fun j _ ↦ hD_nonneg j]
  have hstep : ∀ k, k < N - 1 → U (k + 1) - U k ≤ B * U k := by
    intro k hk
    have hsol := htraj (k + 1) (by omega) (by omega)
    have hineq := bdf2_step_energy_ineq hDe hdt K (v k) (v (k + 1)) (h (k + 2)) hsol
    have hzero : b - 2 * s = 0 := by linarith
    rw [hzero, zero_div, mul_zero, zero_mul, add_zero] at hineq
    have hUdiff : U (k + 1) - U k = E (k + 1) - E k + D k := by
      dsimp [U]; rw [Finset.sum_range_succ]; ring
    rw [hUdiff]
    have hEq : E (k + 1) - E k + D k =
        bdf2Energy s (WeightedH1.value (h (k + 2))) (v (k + 1)) -
          bdf2Energy s (v (k + 1)) (v k) +
          ‖WeightedH1.value (h (k + 2)) - (2 : ℝ) • v (k + 1) + v k‖ ^ 2 +
          (2 * dt / De) * ‖WeightedH1.gradient (h (k + 2))‖ ^ 2 := by
      dsimp [E, D, v]; simp only [bdf2TrajVal_add_two]; ring
    rw [hEq]
    exact hineq.trans (mul_le_mul_of_nonneg_left (hE_le_U k) hB)
  have hgron_hyp : ∀ m ≤ N - 1, U m ≤ U 0 + B * ∑ k ∈ Finset.range m, U k := by
    intro m hm
    have htel : U m - U 0 = ∑ k ∈ Finset.range m, (U (k + 1) - U k) :=
      (Finset.sum_range_sub U m).symm
    have hsum_le : ∑ k ∈ Finset.range m, (U (k + 1) - U k) ≤
        ∑ k ∈ Finset.range m, B * U k :=
      Finset.sum_le_sum fun k hk ↦ hstep k (lt_of_lt_of_le (Finset.mem_range.mp hk) hm)
    rw [← Finset.mul_sum] at hsum_le
    linarith
  have hU0 : 0 ≤ U 0 := by
    dsimp [U, E]; simp only [add_zero]
    exact bdf2Energy_nonneg s _ _
  have hgron := discrete_gronwall_exp hU0 hB hgron_hyp
  have hU0_eq : U 0 = bdf2Energy s h1 h0 := by
    dsimp [U, E, v]; simp
  have hUN_eq : U (N - 1) = bdf2BaseSum s De dt h0 h1 h N :=
    bdf2_cumul_eq_Ico_caseI hN h0 h1 h
  have hexp_le : Real.exp (B * ((N - 1 : ℕ) : ℝ)) ≤
      Real.exp (2 * De * ‖matMulConfigCLM K‖ ^ 2 * T) := by
    apply Real.exp_le_exp.mpr
    have hN_cast : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.sub_le N 1)
    have hNdt : ((N - 1 : ℕ) : ℝ) * dt ≤ T :=
      (mul_le_mul_of_nonneg_right hN_cast hdt.le).trans hT
    have hrew : B * ((N - 1 : ℕ) : ℝ) =
        (2 * De * ‖matMulConfigCLM K‖ ^ 2) * (((N - 1 : ℕ) : ℝ) * dt) := by
      dsimp [B]; ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_left hNdt (by positivity)
  change bdf2BaseSum s De dt h0 h1 h N ≤ _
  rw [← hUN_eq]
  rw [hU0_eq] at hgron
  exact hgron.trans (mul_le_mul_of_nonneg_left hexp_le (bdf2Energy_nonneg s h1 h0))

private theorem norm_add_sq_le_two {E : Type*} [NormedAddCommGroup E]
    (x y : E) : ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have h := norm_add_le x y
  have h0 : 0 ≤ ‖x + y‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

private theorem norm_sub_sq_le_two {E : Type*} [NormedAddCommGroup E]
    (x y : E) : ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have h := norm_add_sq_le_two x (-y)
  rw [norm_neg] at h
  rw [sub_eq_add_neg]
  exact h

private theorem bdf2_step_coercivity_bound {b s De dt γ δ₀ : ℝ}
    (hs : 1 < s) (hsb : s < b / 2) (hDe : 0 < De) (hdt : 0 < dt)
    (hγ : gammaThreshold s < γ) (hδ0 : 0 < δ₀)
    (hdt_le : dt ≤ (3 - δ₀) * De / (2 * (b - 2 * s) * γ))
    (K : Matrix (Fin 3) (Fin 3) ℝ) (hPrev hCurr : FeneL2 s) (hNext : FeneH1 s)
    (hsol : IsBDF2StepSolution b s De dt K hPrev hCurr hNext) :
    δ₀ * ‖WeightedH1.value hNext‖ ^ 2 +
        (2 * dt / De) * ‖WeightedH1.gradient hNext‖ ^ 2 +
        (4 * dt * ((b - 2 * s) / De)) * betaDissipation s γ *
          weightedNormSq (s - 2) (WeightedH1.value hNext) ≤
      (8 / δ₀ + 2 * De * ‖matMulConfigCLM K‖ ^ 2 *
        ((3 - δ₀) * De / (2 * (b - 2 * s) * γ))) * bdf2Energy s hCurr hPrev := by
  have hγ_pos : 0 < γ := (gammaThreshold_pos hs).trans hγ
  have hα_pos : 0 < (b - 2 * s) / De := div_pos (by linarith) hDe
  have hdtne : dt ≠ 0 := hdt.ne'
  have hDene : De ≠ 0 := hDe.ne'
  have heq := (isBDF2StepSolution_iff_bdf2Bilin_eq_bdf2Rhs b s De dt K hPrev hCurr hNext).mp
    hsol hNext
  rw [bdf2Bilin_def, bdf2Rhs_def, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at heq
  have hmul := congrArg (fun x ↦ 4 * dt * x) heq
  have hc1_le : 4 * dt * ((b - 2 * s) / De) * γ ≤ 6 - 2 * δ₀ := by
    have hden : 0 < 2 * (b - 2 * s) * γ := by nlinarith
    have h1 : dt * (2 * (b - 2 * s) * γ) ≤ (3 - δ₀) * De := (le_div_iff₀ hden).mp hdt_le
    have h2 : 4 * dt * ((b - 2 * s) / De) * γ =
        (2 * (dt * (2 * (b - 2 * s) * γ))) / De := by
      field_simp [hDene]; ring
    rw [h2, div_le_iff₀ hDe]
    linarith
  have hshen := shen_positivity hs hγ hNext
  have hconv := convectionForm_young_le hDe K ((2 : ℝ) • hCurr - hPrev) hNext
  have hinner_young :
      2 * ⟪(4 : ℝ) • hCurr - hPrev, WeightedH1.value hNext⟫_ℝ ≤
        δ₀ * ‖WeightedH1.value hNext‖ ^ 2 + (1 / δ₀) * ‖(4 : ℝ) • hCurr - hPrev‖ ^ 2 := by
    have hcs : 2 * ⟪(4 : ℝ) • hCurr - hPrev, WeightedH1.value hNext⟫_ℝ ≤
        2 * (‖(4 : ℝ) • hCurr - hPrev‖ * ‖WeightedH1.value hNext‖) := by
      have h1 := (le_abs_self _).trans (abs_real_inner_le_norm ((4 : ℝ) • hCurr - hPrev)
        (WeightedH1.value hNext))
      linarith
    have hsq : 0 ≤ (δ₀ * ‖WeightedH1.value hNext‖ - ‖(4 : ℝ) • hCurr - hPrev‖) ^ 2 / δ₀ :=
      div_nonneg (sq_nonneg _) hδ0.le
    have hid : δ₀ * ‖WeightedH1.value hNext‖ ^ 2 + (1 / δ₀) * ‖(4 : ℝ) • hCurr - hPrev‖ ^ 2 -
        2 * (‖(4 : ℝ) • hCurr - hPrev‖ * ‖WeightedH1.value hNext‖) =
        (δ₀ * ‖WeightedH1.value hNext‖ - ‖(4 : ℝ) • hCurr - hPrev‖) ^ 2 / δ₀ := by
      field_simp [hδ0.ne']; ring
    linarith
  have h4_le : ‖(4 : ℝ) • hCurr - hPrev‖ ^ 2 ≤ 8 * bdf2Energy s hCurr hPrev := by
    have hvec : (4 : ℝ) • hCurr - hPrev = (2 : ℝ) • hCurr + ((2 : ℝ) • hCurr - hPrev) := by
      rw [← add_sub_assoc, ← add_smul]; norm_num
    rw [hvec, bdf2Energy_def]
    have h1 := norm_add_sq_le_two ((2 : ℝ) • hCurr) ((2 : ℝ) • hCurr - hPrev)
    rw [norm_smul, Real.norm_ofNat, mul_pow] at h1
    nlinarith [sq_nonneg ‖(2 : ℝ) • hCurr - hPrev‖]
  have hEn_sub : ‖(2 : ℝ) • hCurr - hPrev‖ ^ 2 ≤ bdf2Energy s hCurr hPrev := by
    rw [bdf2Energy_def]; linarith [sq_nonneg ‖hCurr‖]
  have hLHS_id :
      4 * dt * (3 / (2 * dt) * ‖WeightedH1.value hNext‖ ^ 2 +
          1 / De * ‖WeightedH1.gradient hNext‖ ^ 2 +
          (b - 2 * s) / De * fenePotentialForm s hNext hNext) =
      (6 - 4 * dt * ((b - 2 * s) / De) * γ) * ‖WeightedH1.value hNext‖ ^ 2 +
        (4 * dt / De) * ‖WeightedH1.gradient hNext‖ ^ 2 +
        (4 * dt * ((b - 2 * s) / De)) *
          (γ * ‖WeightedH1.value hNext‖ ^ 2 + fenePotentialForm s hNext hNext) := by
    field_simp [hdtne, hDene]; ring
  have hRHS_id :
      4 * dt * (1 / (2 * dt) * ⟪(4 : ℝ) • hCurr - hPrev, WeightedH1.value hNext⟫_ℝ +
          convectionForm s K ((2 : ℝ) • hCurr - hPrev) hNext) =
      2 * ⟪(4 : ℝ) • hCurr - hPrev, WeightedH1.value hNext⟫_ℝ +
        4 * dt * convectionForm s K ((2 : ℝ) • hCurr - hPrev) hNext := by
    field_simp [hdtne]; ring
  have hconv_bound :
      4 * dt * convectionForm s K ((2 : ℝ) • hCurr - hPrev) hNext ≤
        (2 * dt / De) * ‖WeightedH1.gradient hNext‖ ^ 2 +
          (2 * De * ‖matMulConfigCLM K‖ ^ 2 *
            ((3 - δ₀) * De / (2 * (b - 2 * s) * γ))) * bdf2Energy s hCurr hPrev := by
    have h1 := mul_le_mul_of_nonneg_left hconv (by positivity : 0 ≤ 4 * dt)
    have h2 : 4 * dt * ((1 / (2 * De)) * ‖WeightedH1.gradient hNext‖ ^ 2 +
          (De * ‖matMulConfigCLM K‖ ^ 2 / 2) * ‖(2 : ℝ) • hCurr - hPrev‖ ^ 2) =
        (2 * dt / De) * ‖WeightedH1.gradient hNext‖ ^ 2 +
          (2 * De * ‖matMulConfigCLM K‖ ^ 2) * dt * ‖(2 : ℝ) • hCurr - hPrev‖ ^ 2 := by
      field_simp [hDene]; ring
    have h3 : (2 * De * ‖matMulConfigCLM K‖ ^ 2) * dt * ‖(2 : ℝ) • hCurr - hPrev‖ ^ 2 ≤
        (2 * De * ‖matMulConfigCLM K‖ ^ 2) *
          ((3 - δ₀) * De / (2 * (b - 2 * s) * γ)) * bdf2Energy s hCurr hPrev := by
      have hc2 : 0 ≤ 2 * De * ‖matMulConfigCLM K‖ ^ 2 := by positivity
      calc (2 * De * ‖matMulConfigCLM K‖ ^ 2) * dt * ‖(2 : ℝ) • hCurr - hPrev‖ ^ 2
          ≤ (2 * De * ‖matMulConfigCLM K‖ ^ 2) *
              ((3 - δ₀) * De / (2 * (b - 2 * s) * γ)) * ‖(2 : ℝ) • hCurr - hPrev‖ ^ 2 := by
            gcongr
        _ ≤ (2 * De * ‖matMulConfigCLM K‖ ^ 2) *
              ((3 - δ₀) * De / (2 * (b - 2 * s) * γ)) * bdf2Energy s hCurr hPrev := by
            gcongr
            exact mul_nonneg hc2 (hdt.le.trans hdt_le)
    linarith
  have hshen_mul :
      (4 * dt * ((b - 2 * s) / De)) * betaDissipation s γ *
        weightedNormSq (s - 2) (WeightedH1.value hNext) ≤
      (4 * dt * ((b - 2 * s) / De)) *
        (γ * ‖WeightedH1.value hNext‖ ^ 2 + fenePotentialForm s hNext hNext) := by
    have h1 := mul_le_mul_of_nonneg_left hshen (by positivity : 0 ≤ 4 * dt * ((b - 2 * s) / De))
    linarith [show (4 * dt * ((b - 2 * s) / De)) *
        (betaDissipation s γ * weightedNormSq (s - 2) (WeightedH1.value hNext)) =
      (4 * dt * ((b - 2 * s) / De)) * betaDissipation s γ *
        weightedNormSq (s - 2) (WeightedH1.value hNext) by ring]
  have h1_mul : (1 / δ₀) * ‖(4 : ℝ) • hCurr - hPrev‖ ^ 2 ≤
      (8 / δ₀) * bdf2Energy s hCurr hPrev := by
    have h1 := mul_le_mul_of_nonneg_left h4_le (by positivity : 0 ≤ 1 / δ₀)
    linarith [show (1 / δ₀) * (8 * bdf2Energy s hCurr hPrev) =
      (8 / δ₀) * bdf2Energy s hCurr hPrev by ring]
  have hδ_mul : (2 * δ₀) * ‖WeightedH1.value hNext‖ ^ 2 ≤
      (6 - 4 * dt * ((b - 2 * s) / De) * γ) * ‖WeightedH1.value hNext‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have h42 : (4 * dt / De) * ‖WeightedH1.gradient hNext‖ ^ 2 =
      (2 * dt / De) * ‖WeightedH1.gradient hNext‖ ^ 2 +
        (2 * dt / De) * ‖WeightedH1.gradient hNext‖ ^ 2 := by ring
  have hdist :
      (8 / δ₀ + 2 * De * ‖matMulConfigCLM K‖ ^ 2 *
        ((3 - δ₀) * De / (2 * (b - 2 * s) * γ))) * bdf2Energy s hCurr hPrev =
      (8 / δ₀) * bdf2Energy s hCurr hPrev +
        2 * De * ‖matMulConfigCLM K‖ ^ 2 *
          ((3 - δ₀) * De / (2 * (b - 2 * s) * γ)) * bdf2Energy s hCurr hPrev := by ring
  rw [hLHS_id, hRHS_id] at hmul
  linarith [hmul, hshen_mul, hinner_young, h1_mul, hconv_bound, hδ_mul, h42, hdist]

private theorem bdf2_caseII_subcaseA {b s De dt T γ : ℝ}
    (hs : 1 < s) (hsb : s < b / 2) (hDe : 0 < De) (hdt : 0 < dt)
    (hγ : gammaThreshold s < γ)
    (hdt_small : dt ≤ De / (8 * (b - 2 * s) * γ))
    {N : ℕ} (hN : 1 ≤ N) (hNT : (N : ℝ) * dt ≤ T)
    (K : Matrix (Fin 3) (Fin 3) ℝ) (h0 h1 : FeneL2 s) (h : ℕ → FeneH1 s)
    (htraj : IsBDF2Trajectory b s De dt K h0 h1 h N) :
    bdf2CaseIILhs b s De dt γ h0 h1 h N ≤
      (2 * Real.exp (2 * (4 * ((b - 2 * s) / De) * γ +
        2 * De * ‖matMulConfigCLM K‖ ^ 2) * T)) * bdf2Energy s h1 h0 := by
  have hγ_pos : 0 < γ := (gammaThreshold_pos hs).trans hγ
  have hα_pos : 0 < (b - 2 * s) / De := div_pos (by linarith) hDe
  have hβ_pos : 0 < betaDissipation s γ := betaDissipation_pos hs hγ
  let c₁ : ℝ := 4 * ((b - 2 * s) / De) * γ
  let c₂ : ℝ := 2 * De * ‖matMulConfigCLM K‖ ^ 2
  have hc1_pos : 0 < c₁ := by dsimp [c₁]; positivity
  have hc2_nonneg : 0 ≤ c₂ := by dsimp [c₂]; positivity
  have hc1dt : c₁ * dt ≤ 1 / 2 := by
    have h1 : c₁ * (De / (8 * (b - 2 * s) * γ)) = 1 / 2 := by
      dsimp [c₁]
      have hne1 : b - 2 * s ≠ 0 := by linarith
      field_simp [hDe.ne', hne1, hγ_pos.ne']
      ring
    calc c₁ * dt ≤ c₁ * (De / (8 * (b - 2 * s) * γ)) :=
          mul_le_mul_of_nonneg_left hdt_small hc1_pos.le
      _ = 1 / 2 := h1
  let v := bdf2TrajVal s h0 h1 h
  let E : ℕ → ℝ := fun k ↦ bdf2Energy s (v (k + 1)) (v k)
  let D : ℕ → ℝ := fun k ↦
    ‖v (k + 2) - (2 : ℝ) • v (k + 1) + v k‖ ^ 2 +
      (2 * dt / De) * ‖WeightedH1.gradient (h (k + 2))‖ ^ 2 +
      (4 * dt * ((b - 2 * s) / De)) * betaDissipation s γ *
        weightedNormSq (s - 2) (WeightedH1.value (h (k + 2)))
  let U : ℕ → ℝ := fun m ↦ E m + ∑ k ∈ Finset.range m, D k
  have hD_nonneg : ∀ k, 0 ≤ D k := fun k ↦ by
    dsimp [D]
    have hw := weightedNormSq_nonneg (s - 2) (WeightedH1.value (h (k + 2)))
    positivity
  have hU_nonneg : ∀ m, 0 ≤ U m := fun m ↦
    add_nonneg (bdf2Energy_nonneg s _ _) (Finset.sum_nonneg fun j _ ↦ hD_nonneg j)
  have hE_le_U : ∀ m, E m ≤ U m := fun m ↦ by
    dsimp [U]; linarith [Finset.sum_nonneg (s := Finset.range m) fun j _ ↦ hD_nonneg j]
  have hstepA : ∀ k, k < N - 1 → U (k + 1) - U k ≤ c₁ * dt * U (k + 1) + c₂ * dt * U k := by
    intro k hk
    have hsol := htraj (k + 1) (by omega) (by omega)
    have hineq := bdf2_step_energy_ineq hDe hdt K (v k) (v (k + 1)) (h (k + 2)) hsol
    have hshen := shen_positivity hs hγ (h (k + 2))
    have hshen_mul := mul_le_mul_of_nonneg_left hshen
      (by positivity : 0 ≤ 4 * dt * ((b - 2 * s) / De))
    have hnorm_le_E : ‖WeightedH1.value (h (k + 2))‖ ^ 2 ≤ E (k + 1) := by
      dsimp [E, v]; simp only [bdf2TrajVal_add_two, bdf2Energy_def]
      linarith [sq_nonneg ‖(2 : ℝ) • WeightedH1.value (h (k + 2)) - v (k + 1)‖]
    have hUdiff : U (k + 1) - U k = E (k + 1) - E k + D k := by
      dsimp [U]; rw [Finset.sum_range_succ]; ring
    have hEq : E (k + 1) - E k + D k =
        bdf2Energy s (WeightedH1.value (h (k + 2))) (v (k + 1)) -
          bdf2Energy s (v (k + 1)) (v k) +
          ‖WeightedH1.value (h (k + 2)) - (2 : ℝ) • v (k + 1) + v k‖ ^ 2 +
          (2 * dt / De) * ‖WeightedH1.gradient (h (k + 2))‖ ^ 2 +
          (4 * dt * ((b - 2 * s) / De)) * betaDissipation s γ *
            weightedNormSq (s - 2) (WeightedH1.value (h (k + 2))) := by
      dsimp [E, D, v]; simp only [bdf2TrajVal_add_two]; ring
    have hc1_rew : (4 * dt * ((b - 2 * s) / De)) * (γ * ‖WeightedH1.value (h (k + 2))‖ ^ 2) =
        c₁ * dt * ‖WeightedH1.value (h (k + 2))‖ ^ 2 := by dsimp [c₁]; ring
    have hc2_rew : (2 * dt * De * ‖matMulConfigCLM K‖ ^ 2) * bdf2Energy s (v (k + 1)) (v k) =
        c₂ * dt * E k := by dsimp [c₂, E]; ring
    have h1 : U (k + 1) - U k ≤ c₁ * dt * ‖WeightedH1.value (h (k + 2))‖ ^ 2 + c₂ * dt * E k := by
      rw [hUdiff, hEq]; linarith
    have h2 : c₁ * dt * ‖WeightedH1.value (h (k + 2))‖ ^ 2 ≤ c₁ * dt * U (k + 1) :=
      mul_le_mul_of_nonneg_left (hnorm_le_E.trans (hE_le_U (k + 1))) (by positivity)
    have h3 : c₂ * dt * E k ≤ c₂ * dt * U k :=
      mul_le_mul_of_nonneg_left (hE_le_U k) (by positivity)
    linarith
  have hgron_hyp : ∀ m ≤ N - 1,
      U m ≤ 2 * U 0 + 2 * (c₁ + c₂) * dt * ∑ j ∈ Finset.range m, U j := by
    intro m hm
    rcases eq_or_ne m 0 with rfl | hm0
    · simp only [Finset.sum_range_zero, mul_zero, add_zero]
      linarith [hU_nonneg 0]
    · have htel : U m - U 0 = ∑ k ∈ Finset.range m, (U (k + 1) - U k) :=
        (Finset.sum_range_sub U m).symm
      have hsum_le : U m - U 0 ≤
          c₁ * dt * (∑ k ∈ Finset.range m, U (k + 1)) +
          c₂ * dt * (∑ k ∈ Finset.range m, U k) := by
        rw [htel, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun k hk ↦ hstepA k (lt_of_lt_of_le (Finset.mem_range.mp hk) hm)
      have hshift : ∑ k ∈ Finset.range m, U (k + 1) ≤ (∑ j ∈ Finset.range m, U j) + U m := by
        obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
        rw [Finset.sum_range_succ, Finset.sum_range_succ']
        linarith [hU_nonneg 0]
      have hshift_mul : c₁ * dt * ∑ k ∈ Finset.range m, U (k + 1) ≤
          c₁ * dt * (∑ j ∈ Finset.range m, U j) + c₁ * dt * U m := by
        have := mul_le_mul_of_nonneg_left hshift (by positivity : 0 ≤ c₁ * dt)
        linarith
      have habs : (1 / 2 : ℝ) * U m ≤ (1 - c₁ * dt) * U m := by
        nlinarith [hU_nonneg m]
      linarith
  have hgron := discrete_gronwall_exp (mul_nonneg two_pos.le (hU_nonneg 0))
    (by positivity : 0 ≤ 2 * (c₁ + c₂) * dt) hgron_hyp
  have hU0_eq : U 0 = bdf2Energy s h1 h0 := by dsimp [U, E, v]; simp
  have hUN_eq : U (N - 1) = bdf2CaseIILhs b s De dt γ h0 h1 h N :=
    bdf2_cumul_eq_Ico_caseII hN h0 h1 h
  have hexp_le : Real.exp (2 * (c₁ + c₂) * dt * ((N - 1 : ℕ) : ℝ)) ≤
      Real.exp (2 * (c₁ + c₂) * T) := by
    apply Real.exp_le_exp.mpr
    have hN_cast : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.sub_le N 1)
    have hNdt : ((N - 1 : ℕ) : ℝ) * dt ≤ T :=
      (mul_le_mul_of_nonneg_right hN_cast hdt.le).trans hNT
    have hrew : 2 * (c₁ + c₂) * dt * ((N - 1 : ℕ) : ℝ) =
        2 * (c₁ + c₂) * (((N - 1 : ℕ) : ℝ) * dt) := by ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_left hNdt (by positivity)
  rw [← hUN_eq]
  rw [hU0_eq] at hgron
  have h2E : 0 ≤ 2 * bdf2Energy s h1 h0 := mul_nonneg two_pos.le (bdf2Energy_nonneg s h1 h0)
  calc U (N - 1)
      ≤ 2 * bdf2Energy s h1 h0 * Real.exp (2 * (c₁ + c₂) * dt * ((N - 1 : ℕ) : ℝ)) := hgron
    _ ≤ 2 * bdf2Energy s h1 h0 * Real.exp (2 * (c₁ + c₂) * T) :=
        mul_le_mul_of_nonneg_left hexp_le h2E
    _ = (2 * Real.exp (2 * (c₁ + c₂) * T)) * bdf2Energy s h1 h0 := by ring

private theorem bdf2_caseII_subcaseB {b s De dt T γ δ₀ : ℝ}
    (hs : 1 < s) (hsb : s < b / 2) (hDe : 0 < De) (hdt : 0 < dt)
    (hγ : gammaThreshold s < γ) (hδ0 : 0 < δ₀) (hδ3 : δ₀ < 3)
    (hdt_gt : De / (8 * (b - 2 * s) * γ) < dt)
    (hdt_le : dt ≤ (3 - δ₀) * De / (2 * (b - 2 * s) * γ))
    {N : ℕ} (hN : 1 ≤ N) (hNT : (N : ℝ) * dt ≤ T)
    (K : Matrix (Fin 3) (Fin 3) ℝ) (h0 h1 : FeneL2 s) (h : ℕ → FeneH1 s)
    (htraj : IsBDF2Trajectory b s De dt K h0 h1 h N) :
    let dt₀ : ℝ := De / (8 * (b - 2 * s) * γ)
    let dtMax : ℝ := (3 - δ₀) * De / (2 * (b - 2 * s) * γ)
    let K₀ : ℝ := 8 / δ₀ + 2 * De * ‖matMulConfigCLM K‖ ^ 2 * dtMax
    let M : ℝ := 9 * K₀ / δ₀ + 2 + (2 * K₀ / δ₀ + 2) + K₀
    bdf2CaseIILhs b s De dt γ h0 h1 h N ≤
      (2 * M + 1) ^ Nat.ceil (T / dt₀) * bdf2Energy s h1 h0 := by
  intro dt₀ dtMax K₀ M
  have hγ_pos : 0 < γ := (gammaThreshold_pos hs).trans hγ
  have hα_pos : 0 < (b - 2 * s) / De := div_pos (by linarith) hDe
  have hβ_pos : 0 < betaDissipation s γ := betaDissipation_pos hs hγ
  have hdt0_pos : 0 < dt₀ := by dsimp [dt₀]; apply div_pos hDe; nlinarith
  have hdtMax_pos : 0 < dtMax := by dsimp [dtMax]; apply div_pos (by nlinarith); nlinarith
  have hK0_pos : 0 < K₀ := by dsimp [K₀]; positivity
  have hM_nonneg : 0 ≤ M := by dsimp [M]; positivity
  have hM1_ge_one : 1 ≤ 2 * M + 1 := by linarith
  let v := bdf2TrajVal s h0 h1 h
  let E : ℕ → ℝ := fun k ↦ bdf2Energy s (v (k + 1)) (v k)
  let D : ℕ → ℝ := fun k ↦
    ‖v (k + 2) - (2 : ℝ) • v (k + 1) + v k‖ ^ 2 +
      (2 * dt / De) * ‖WeightedH1.gradient (h (k + 2))‖ ^ 2 +
      (4 * dt * ((b - 2 * s) / De)) * betaDissipation s γ *
        weightedNormSq (s - 2) (WeightedH1.value (h (k + 2)))
  let U : ℕ → ℝ := fun m ↦ E m + ∑ k ∈ Finset.range m, D k
  have hD_nonneg : ∀ k, 0 ≤ D k := fun k ↦ by
    dsimp [D]
    have hw := weightedNormSq_nonneg (s - 2) (WeightedH1.value (h (k + 2)))
    positivity
  have hstepB : ∀ k, k < N - 1 → U (k + 1) ≤ (2 * M + 1) * U k := by
    intro k hk
    have hsol := htraj (k + 1) (by omega) (by omega)
    have hcb := bdf2_step_coercivity_bound hs hsb hDe hdt hγ hδ0 hdt_le K
      (v k) (v (k + 1)) (h (k + 2)) hsol
    have hEk0 : 0 ≤ E k := bdf2Energy_nonneg s _ _
    have hw_nonneg : 0 ≤ (4 * dt * ((b - 2 * s) / De)) * betaDissipation s γ *
        weightedNormSq (s - 2) (WeightedH1.value (h (k + 2))) := by
      have := weightedNormSq_nonneg (s - 2) (WeightedH1.value (h (k + 2)))
      positivity
    have hg_nonneg : 0 ≤ (2 * dt / De) * ‖WeightedH1.gradient (h (k + 2))‖ ^ 2 := by positivity
    have hv_sq : ‖WeightedH1.value (h (k + 2))‖ ^ 2 ≤ (K₀ / δ₀) * E k := by
      have h1 : δ₀ * ‖WeightedH1.value (h (k + 2))‖ ^ 2 ≤ K₀ * E k := by
        dsimp [K₀, dtMax, E]; linarith
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ0]
      linarith
    have hdiss_le :
        (2 * dt / De) * ‖WeightedH1.gradient (h (k + 2))‖ ^ 2 +
          (4 * dt * ((b - 2 * s) / De)) * betaDissipation s γ *
            weightedNormSq (s - 2) (WeightedH1.value (h (k + 2))) ≤ K₀ * E k := by
      dsimp [K₀, dtMax, E]
      nlinarith [sq_nonneg ‖WeightedH1.value (h (k + 2))‖]
    have hvn_le : ‖v (k + 1)‖ ^ 2 ≤ E k := by
      dsimp [E]; rw [bdf2Energy_def]
      linarith [sq_nonneg ‖(2 : ℝ) • v (k + 1) - v k‖]
    have h2vn_le : ‖(2 : ℝ) • v (k + 1) - v k‖ ^ 2 ≤ E k := by
      dsimp [E]; rw [bdf2Energy_def]; linarith [sq_nonneg ‖v (k + 1)‖]
    have hE_next : E (k + 1) ≤ (9 * K₀ / δ₀ + 2) * E k := by
      dsimp [E]
      rw [show v (k + 2) = WeightedH1.value (h (k + 2)) from rfl, bdf2Energy_def]
      have h1 := norm_sub_sq_le_two ((2 : ℝ) • WeightedH1.value (h (k + 2))) (v (k + 1))
      rw [norm_smul, Real.norm_ofNat, mul_pow] at h1
      have h2 : 9 * ‖WeightedH1.value (h (k + 2))‖ ^ 2 ≤ (9 * K₀ / δ₀) * E k := by
        have := mul_le_mul_of_nonneg_left hv_sq (by norm_num : (0 : ℝ) ≤ 9)
        linarith [show 9 * (K₀ / δ₀ * E k) = (9 * K₀ / δ₀) * E k by ring]
      linarith
    have hdiff_sq : ‖v (k + 2) - (2 : ℝ) • v (k + 1) + v k‖ ^ 2 ≤ (2 * K₀ / δ₀ + 2) * E k := by
      have hvec : v (k + 2) - (2 : ℝ) • v (k + 1) + v k =
          WeightedH1.value (h (k + 2)) - ((2 : ℝ) • v (k + 1) - v k) := by
        rw [show v (k + 2) = WeightedH1.value (h (k + 2)) from rfl]; abel
      rw [hvec]
      have h1 := norm_sub_sq_le_two (WeightedH1.value (h (k + 2))) ((2 : ℝ) • v (k + 1) - v k)
      have h2 : 2 * ‖WeightedH1.value (h (k + 2))‖ ^ 2 ≤ (2 * K₀ / δ₀) * E k := by
        have := mul_le_mul_of_nonneg_left hv_sq (by norm_num : (0 : ℝ) ≤ 2)
        linarith [show 2 * (K₀ / δ₀ * E k) = (2 * K₀ / δ₀) * E k by ring]
      linarith
    have hD_le : D k ≤ M * E k := by
      dsimp [D, M]
      have h1 : 0 ≤ (9 * K₀ / δ₀ + 2) * E k := by positivity
      linarith
    have hE_le_M : E (k + 1) ≤ M * E k := by
      dsimp [M]
      have h1 : 0 ≤ (2 * K₀ / δ₀ + 2 + K₀) * E k := by positivity
      linarith
    have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.range k, D j :=
      Finset.sum_nonneg fun j _ ↦ hD_nonneg j
    dsimp [U]
    rw [Finset.sum_range_succ]
    nlinarith
  have hpow : ∀ m ≤ N - 1, U m ≤ (2 * M + 1) ^ m * U 0 := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have h1 := hstepB m (by omega)
      have h2 := ih (by omega)
      calc U (m + 1) ≤ (2 * M + 1) * U m := h1
        _ ≤ (2 * M + 1) * ((2 * M + 1) ^ m * U 0) :=
            mul_le_mul_of_nonneg_left h2 (by linarith)
        _ = (2 * M + 1) ^ (m + 1) * U 0 := by rw [pow_succ']; ring
  have hN_le_ceil : N - 1 ≤ Nat.ceil (T / dt₀) := by
    have hN_real : (N : ℝ) ≤ T / dt₀ := by
      rw [le_div_iff₀ hdt0_pos]
      have h1 : (N : ℝ) * dt₀ ≤ (N : ℝ) * dt :=
        mul_le_mul_of_nonneg_left hdt_gt.le (Nat.cast_nonneg N)
      exact h1.trans hNT
    have hN_le : N ≤ Nat.ceil (T / dt₀) := Nat.le_ceil _ |>.trans' (by
      exact_mod_cast le_trans hN_real (Nat.le_ceil (T / dt₀)))
    omega
  have hU0_eq : U 0 = bdf2Energy s h1 h0 := by dsimp [U, E, v]; simp
  have hUN_eq : U (N - 1) = bdf2CaseIILhs b s De dt γ h0 h1 h N :=
    bdf2_cumul_eq_Ico_caseII hN h0 h1 h
  rw [← hUN_eq]
  have hfinal := hpow (N - 1) le_rfl
  rw [hU0_eq] at hfinal
  exact hfinal.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hM1_ge_one hN_le_ceil) (bdf2Energy_nonneg s h1 h0))

/-- **Uniform-in-$\Delta t$ BDF2 Stability, Case II ($1 < s < b / 2$)**: for any fixed
$\gamma > \gamma(s)$ and margin $\delta_0 \in (0, 3)$, there exists a constant $C \ge 0$ depending
only on $(b, s, \mathrm{De}, \bm{K}, T, \gamma, \delta_0)$ (independent of $\Delta t$, $N$, and
the initial data) such that for every $0 < \Delta t \le \frac{(3 - \delta_0)\mathrm{De}}
{2(b - 2s)\gamma}$ and $N \ge 1$ with $N \Delta t \le T$, every BDF2 trajectory satisfies both
the weighted FENE dissipation bound and the literal eq. (243) dissipation bound. -/
theorem bdf2_stability_caseII_uniform {b s De T γ δ₀ : ℝ}
    (hs : 1 < s) (hsb : s < b / 2) (hDe : 0 < De)
    (hγ : gammaThreshold s < γ) (hδ0 : 0 < δ₀) (hδ3 : δ₀ < 3)
    (K : Matrix (Fin 3) (Fin 3) ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {dt : ℝ} {N : ℕ}, 0 < dt →
        dt ≤ (3 - δ₀) * De / (2 * (b - 2 * s) * γ) →
        1 ≤ N → (N : ℝ) * dt ≤ T →
        ∀ (h0 h1 : FeneL2 s) (h : ℕ → FeneH1 s),
        IsBDF2Trajectory b s De dt K h0 h1 h N →
          (‖bdf2TrajVal s h0 h1 h N‖ ^ 2 +
            ‖(2 : ℝ) • bdf2TrajVal s h0 h1 h N - bdf2TrajVal s h0 h1 h (N - 1)‖ ^ 2 +
            ∑ n ∈ Finset.Ico 1 N,
              ‖bdf2TrajVal s h0 h1 h (n + 1) - (2 : ℝ) • bdf2TrajVal s h0 h1 h n +
                bdf2TrajVal s h0 h1 h (n - 1)‖ ^ 2 +
            (2 * dt / De) * ∑ n ∈ Finset.Ico 1 N, ‖WeightedH1.gradient (h (n + 1))‖ ^ 2 +
            (4 * dt * (b - 2 * s) / De) * betaDissipation s γ *
              ∑ n ∈ Finset.Ico 1 N, weightedNormSq (s - 2) (WeightedH1.value (h (n + 1))) ≤
            C * bdf2Energy s h1 h0) ∧
          (‖bdf2TrajVal s h0 h1 h N‖ ^ 2 +
            ‖(2 : ℝ) • bdf2TrajVal s h0 h1 h N - bdf2TrajVal s h0 h1 h (N - 1)‖ ^ 2 +
            ∑ n ∈ Finset.Ico 1 N,
              ‖bdf2TrajVal s h0 h1 h (n + 1) - (2 : ℝ) • bdf2TrajVal s h0 h1 h n +
                bdf2TrajVal s h0 h1 h (n - 1)‖ ^ 2 +
            (2 * dt / De) * ∑ n ∈ Finset.Ico 1 N, ‖WeightedH1.gradient (h (n + 1))‖ ^ 2 +
            (2 * dt) * betaDissipation s γ *
              ∑ n ∈ Finset.Ico 1 N, weightedNormSq (s - 2) (WeightedH1.value (h (n + 1))) ≤
            C * bdf2Energy s h1 h0) := by
  have hγ_pos : 0 < γ := (gammaThreshold_pos hs).trans hγ
  have hβ_pos : 0 < betaDissipation s γ := betaDissipation_pos hs hγ
  let c₁ : ℝ := 4 * ((b - 2 * s) / De) * γ
  let c₂ : ℝ := 2 * De * ‖matMulConfigCLM K‖ ^ 2
  let dt₀ : ℝ := De / (8 * (b - 2 * s) * γ)
  let dtMax : ℝ := (3 - δ₀) * De / (2 * (b - 2 * s) * γ)
  let K₀ : ℝ := 8 / δ₀ + c₂ * dtMax
  let M : ℝ := 9 * K₀ / δ₀ + 2 + (2 * K₀ / δ₀ + 2) + K₀
  let C_base : ℝ := max (2 * Real.exp (2 * (c₁ + c₂) * T)) ((2 * M + 1) ^ Nat.ceil (T / dt₀))
  let scale : ℝ := 1 + De / (2 * (b - 2 * s))
  have hC_base_nonneg : 0 ≤ C_base := le_trans (by positivity) (le_max_left _ _)
  have hscale_ge_one : 1 ≤ scale := by
    dsimp [scale]; linarith [div_nonneg hDe.le (by linarith : 0 ≤ 2 * (b - 2 * s))]
  refine ⟨scale * C_base, mul_nonneg (by linarith) hC_base_nonneg, ?_⟩
  intro dt N hdt hdt_le hN hNT h0 h1 h htraj
  have hbase_bound : bdf2CaseIILhs b s De dt γ h0 h1 h N ≤ C_base * bdf2Energy s h1 h0 := by
    by_cases hsub : dt ≤ dt₀
    · exact (bdf2_caseII_subcaseA hs hsb hDe hdt hγ hsub hN hNT K h0 h1 h htraj).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (bdf2Energy_nonneg s h1 h0))
    · push Not at hsub
      exact (bdf2_caseII_subcaseB hs hsb hDe hdt hγ hδ0 hδ3 hsub hdt_le hN hNT K h0 h1 h
        htraj).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (bdf2Energy_nonneg s h1 h0))
  have h1_bound : bdf2CaseIILhs b s De dt γ h0 h1 h N ≤ scale * C_base * bdf2Energy s h1 h0 :=
    hbase_bound.trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left hC_base_nonneg hscale_ge_one) (bdf2Energy_nonneg s h1 h0))
  let S : ℝ := ∑ n ∈ Finset.Ico 1 N, weightedNormSq (s - 2) (WeightedH1.value (h (n + 1)))
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun n _ ↦ weightedNormSq_nonneg _ _
  have hbase_nonneg : 0 ≤ bdf2BaseSum s De dt h0 h1 h N := by
    dsimp only [bdf2BaseSum]
    have h1 : 0 ≤ ∑ n ∈ Finset.Ico 1 N,
        ‖bdf2TrajVal s h0 h1 h (n + 1) - (2 : ℝ) • bdf2TrajVal s h0 h1 h n +
          bdf2TrajVal s h0 h1 h (n - 1)‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h2 : 0 ≤ ∑ n ∈ Finset.Ico 1 N, ‖WeightedH1.gradient (h (n + 1))‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    positivity
  have hpot_nonneg : 0 ≤ (4 * dt * (b - 2 * s) / De) * betaDissipation s γ * S := by
    have h4 : 0 ≤ 4 * dt * (b - 2 * s) / De := div_nonneg (by nlinarith) hDe.le
    exact mul_nonneg (mul_nonneg h4 hβ_pos.le) hS_nonneg
  have hbase_unfold : bdf2BaseSum s De dt h0 h1 h N +
      (4 * dt * (b - 2 * s) / De) * betaDissipation s γ * S ≤ C_base * bdf2Energy s h1 h0 :=
    hbase_bound
  have hpot_le : (4 * dt * (b - 2 * s) / De) * betaDissipation s γ * S ≤
      C_base * bdf2Energy s h1 h0 := by linarith
  have hlit_pot : (2 * dt) * betaDissipation s γ * S ≤
      (De / (2 * (b - 2 * s))) * (C_base * bdf2Energy s h1 h0) := by
    have hrew : (2 * dt) * betaDissipation s γ * S =
        (De / (2 * (b - 2 * s))) *
          ((4 * dt * (b - 2 * s) / De) * betaDissipation s γ * S) := by
      have hne : b - 2 * s ≠ 0 := by linarith
      field_simp [hDe.ne', hne]; ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_left hpot_le (div_nonneg hDe.le (by linarith))
  refine ⟨h1_bound, ?_⟩
  change bdf2BaseSum s De dt h0 h1 h N + (2 * dt) * betaDissipation s γ * S ≤
    scale * C_base * bdf2Energy s h1 h0
  dsimp [scale]
  linarith

/-- **BDF2 Stability, Case II ($1 < s < b / 2$)**: under the exact time-step condition
$\Delta t < \frac{3\mathrm{De}}{2(b - 2s)\gamma(s)}$, with $\gamma = \frac{1}{2}\left(\gamma(s)
+ \frac{3\mathrm{De}}{2(b - 2s)\Delta t}\right) > \gamma(s)$, there exists $C \ge 0$ (independent
of $N$ for $N \Delta t \le T$ and of $h^0, h^1$) bounding both the weighted potential dissipation
sum and the literal eq. (243) dissipation sum $2\Delta t \beta(\gamma) \sum \|h^{n+1}\|_{s-2}^2$. -/
theorem bdf2_stability_caseII {b s De dt T : ℝ}
    (hs : 1 < s) (hsb : s < b / 2) (hDe : 0 < De) (hdt : 0 < dt)
    (hdt_lt : dt < 3 * De / (2 * (b - 2 * s) * gammaThreshold s))
    (K : Matrix (Fin 3) (Fin 3) ℝ) :
    let γ : ℝ := (gammaThreshold s + 3 * De / (2 * (b - 2 * s) * dt)) / 2
    gammaThreshold s < γ ∧
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ {N : ℕ}, 1 ≤ N → (N : ℝ) * dt ≤ T →
          ∀ (h0 h1 : FeneL2 s) (h : ℕ → FeneH1 s),
          IsBDF2Trajectory b s De dt K h0 h1 h N →
            (‖bdf2TrajVal s h0 h1 h N‖ ^ 2 +
              ‖(2 : ℝ) • bdf2TrajVal s h0 h1 h N - bdf2TrajVal s h0 h1 h (N - 1)‖ ^ 2 +
              ∑ n ∈ Finset.Ico 1 N,
                ‖bdf2TrajVal s h0 h1 h (n + 1) - (2 : ℝ) • bdf2TrajVal s h0 h1 h n +
                  bdf2TrajVal s h0 h1 h (n - 1)‖ ^ 2 +
              (2 * dt / De) * ∑ n ∈ Finset.Ico 1 N, ‖WeightedH1.gradient (h (n + 1))‖ ^ 2 +
              (4 * dt * (b - 2 * s) / De) * betaDissipation s γ *
                ∑ n ∈ Finset.Ico 1 N, weightedNormSq (s - 2) (WeightedH1.value (h (n + 1))) ≤
              C * bdf2Energy s h1 h0) ∧
            (‖bdf2TrajVal s h0 h1 h N‖ ^ 2 +
              ‖(2 : ℝ) • bdf2TrajVal s h0 h1 h N - bdf2TrajVal s h0 h1 h (N - 1)‖ ^ 2 +
              ∑ n ∈ Finset.Ico 1 N,
                ‖bdf2TrajVal s h0 h1 h (n + 1) - (2 : ℝ) • bdf2TrajVal s h0 h1 h n +
                  bdf2TrajVal s h0 h1 h (n - 1)‖ ^ 2 +
              (2 * dt / De) * ∑ n ∈ Finset.Ico 1 N, ‖WeightedH1.gradient (h (n + 1))‖ ^ 2 +
              (2 * dt) * betaDissipation s γ *
                ∑ n ∈ Finset.Ico 1 N, weightedNormSq (s - 2) (WeightedH1.value (h (n + 1))) ≤
              C * bdf2Energy s h1 h0) := by
  intro γ
  have hgt_pos : 0 < gammaThreshold s := gammaThreshold_pos hs
  have hb2s_pos : 0 < b - 2 * s := by linarith
  have hprod_lt : dt * (2 * (b - 2 * s) * gammaThreshold s) < 3 * De :=
    (lt_div_iff₀ (by positivity)).mp hdt_lt
  have hgt_lt_upper : gammaThreshold s < 3 * De / (2 * (b - 2 * s) * dt) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have hγ_gt : gammaThreshold s < γ := by dsimp [γ]; linarith
  have hγ_lt : γ < 3 * De / (2 * (b - 2 * s) * dt) := by dsimp [γ]; linarith
  have hγ_pos : 0 < γ := hgt_pos.trans hγ_gt
  let δ₀ : ℝ := 3 - 2 * (b - 2 * s) * γ * dt / De
  have hδ0_pos : 0 < δ₀ := by
    dsimp [δ₀]
    rw [sub_pos, div_lt_iff₀ hDe]
    have h1 := (lt_div_iff₀ (by positivity : 0 < 2 * (b - 2 * s) * dt)).mp hγ_lt
    linarith
  have hδ0_lt3 : δ₀ < 3 := by
    dsimp [δ₀]
    linarith [div_pos (by positivity : 0 < 2 * (b - 2 * s) * γ * dt) hDe]
  have hdt_eq : dt = (3 - δ₀) * De / (2 * (b - 2 * s) * γ) := by
    dsimp [δ₀]
    field_simp [hDe.ne', hb2s_pos.ne', hγ_pos.ne']
    ring
  obtain ⟨C, hC0, hC⟩ :=
    bdf2_stability_caseII_uniform (T := T) hs hsb hDe hγ_gt hδ0_pos hδ0_lt3 K
  exact ⟨hγ_gt, C, hC0, fun hN hNT h0 h1 h htraj ↦ hC hdt hdt_eq.le hN hNT h0 h1 h htraj⟩

/-- Proof-step arithmetic note for Case II: setting $\gamma = \frac{\mathrm{De}}
{2\Delta t (b - 2s)}$ at $\Delta t = \frac{\mathrm{De}}{(b - 2s)\gamma(s)}$ satisfies the
stability condition $\Delta t < \frac{3\mathrm{De}}{2(b - 2s)\gamma(s)}$ yet yields
$\gamma = \frac{1}{2}\gamma(s) < \gamma(s)$. -/
theorem paper_proof_gamma_counterexample {b s De : ℝ} (hs : 1 < s) (hsb : s < b / 2)
    (hDe : 0 < De) :
    let dt : ℝ := De / ((b - 2 * s) * gammaThreshold s)
    let γ : ℝ := De / (2 * dt * (b - 2 * s))
    0 < dt ∧ dt < 3 * De / (2 * (b - 2 * s) * gammaThreshold s) ∧ γ < gammaThreshold s := by
  intro dt γ
  have hb2s : 0 < b - 2 * s := by linarith
  have hgt : 0 < gammaThreshold s := gammaThreshold_pos hs
  have hprod : 0 < (b - 2 * s) * gammaThreshold s := mul_pos hb2s hgt
  have hdt_pos : 0 < dt := div_pos hDe hprod
  refine ⟨hdt_pos, ?_, ?_⟩
  · dsimp [dt]
    rw [div_lt_div_iff₀ hprod (by positivity)]
    nlinarith [mul_pos hDe hprod]
  · have hγ_eq : γ = gammaThreshold s / 2 := by
      dsimp [γ, dt]
      field_simp [hDe.ne', hb2s.ne', hgt.ne']
    rw [hγ_eq]
    linarith

/-! ### Section 3: Low-Deborah-Number Scaling (Remark 3.1) -/

/-- For a fixed weight exponent $1 < s < b / 2$, the positive Case II time-step bound
$\frac{3\mathrm{De}}{2(b - 2s)\gamma(s)}$ tends to $0^+$ as $\mathrm{De} \to 0^+$. -/
theorem dtBound_tendsto_zero_of_fixed_s {b s : ℝ} (hs : 1 < s) (hsb : s < b / 2) :
    Tendsto (fun De : ℝ ↦ 3 * De / (2 * (b - 2 * s) * gammaThreshold s)) (𝓝[>] 0) (𝓝[>] 0) := by
  have hden : 0 < 2 * (b - 2 * s) * gammaThreshold s :=
    mul_pos (by linarith) (gammaThreshold_pos hs)
  have hcont : Continuous (fun De : ℝ ↦ 3 * De / (2 * (b - 2 * s) * gammaThreshold s)) :=
    (continuous_id.const_mul (3 : ℝ)).div_const (2 * (b - 2 * s) * gammaThreshold s)
  have h0 : Tendsto (fun De : ℝ ↦ 3 * De / (2 * (b - 2 * s) * gammaThreshold s)) (𝓝 0) (𝓝 0) := by
    simpa using hcont.tendsto (0 : ℝ)
  refine tendsto_nhdsWithin_iff.mpr ⟨h0.mono_left nhdsWithin_le_nhds, ?_⟩
  exact eventually_nhdsWithin_of_forall fun De hDe ↦ div_pos (mul_pos (by norm_num) hDe) hden

/-- Under the proportional scaling $b - 2s = c\,\mathrm{De}$ with $c > 0$, the Case II time-step
bound becomes independent of $\mathrm{De}$. -/
theorem dtBound_of_proportional_scaling {b s De c : ℝ} (hs : 1 < s) (hc : 0 < c)
    (hDe : 0 < De) (hscale : b - 2 * s = c * De) :
    3 * De / (2 * (b - 2 * s) * gammaThreshold s) = 3 / (2 * c * gammaThreshold s) := by
  have hgt : gammaThreshold s ≠ 0 := (gammaThreshold_pos hs).ne'
  rw [hscale]
  field_simp [hDe.ne', hc.ne', hgt]

/-! ### Section 4: Section 2 Derivations, Section 6.1 MMS, and FENE-P Equilibrium Check -/

private theorem hasFDerivAt_one_sub_norm_sq_local (q : ConfigSpace) :
    HasFDerivAt (fun x : ConfigSpace ↦ 1 - ‖x‖ ^ 2)
      ((InnerProductSpace.toDual ℝ ConfigSpace) (-((2 : ℝ) • q))) q := by
  have hnorm : HasFDerivAt (fun x : ConfigSpace ↦ ‖x‖ ^ 2)
      ((InnerProductSpace.toDual ℝ ConfigSpace) ((2 : ℝ) • q)) q := by
    have h1 := (hasFDerivAt_id q).inner ℝ (hasFDerivAt_id q)
    convert h1 using 1
    · ext x; exact (real_inner_self_eq_norm_sq x).symm
    · ext v
      simp only [InnerProductSpace.toDual_apply_apply, real_inner_smul_left,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, fderivInnerCLM_apply, id_eq]
      rw [real_inner_comm v q]; ring
  have hsub := (hasFDerivAt_const (1 : ℝ) q).sub hnorm
  convert hsub using 1
  simp

/-- Exact gradient of the FENE weight $w_s(\bm{q}) = (1 - |\bm{q}|^2)^s$ on `unitBall`. -/
theorem hasGradientAt_feneWeight (s : ℝ) {q : ConfigSpace} (hq : q ∈ unitBall) :
    HasGradientAt (feneWeight s) ((-2 * s * feneWeight (s - 1) q) • q) q := by
  have hpos : 0 < 1 - ‖q‖ ^ 2 := one_sub_norm_sq_pos hq
  have hrpow : HasDerivAt (fun t : ℝ ↦ t ^ s) (s * (1 - ‖q‖ ^ 2) ^ (s - 1)) (1 - ‖q‖ ^ 2) :=
    Real.hasDerivAt_rpow_const (Or.inl hpos.ne')
  have hcomp : HasFDerivAt (feneWeight s)
      ((s * (1 - ‖q‖ ^ 2) ^ (s - 1)) •
        (InnerProductSpace.toDual ℝ ConfigSpace) (-((2 : ℝ) • q))) q := by
    have h := hrpow.comp_hasFDerivAt q (hasFDerivAt_one_sub_norm_sq_local q)
    convert h using 1
    ext x
    simp [feneWeight_def]
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hcomp using 1
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, smul_apply,
    real_inner_smul_left, inner_neg_left, smul_eq_mul, feneWeight_def]
  ring

/-- Pointwise weighted weak-form transformation: setting $f(\bm{q}) = (1 - |\bm{q}|^2)^s h(\bm{q})$
on `unitBall`, the diffusion and elastic-drift pairing transforms to the weighted pairing with
reduced drift coefficient $b - 2s$. -/
theorem weighted_weak_form_transform (b s : ℝ) {h g : ConfigSpace → ℝ} {q : ConfigSpace}
    (hq : q ∈ unitBall) (hh : DifferentiableAt ℝ h q) :
    ⟪gradient (fun x ↦ feneWeight s x * h x) q, gradient g q⟫_ℝ +
        b * (feneWeight s q * h q) * (⟪q, gradient g q⟫_ℝ / (1 - ‖q‖ ^ 2)) =
      (⟪gradient h q, gradient g q⟫_ℝ +
        (b - 2 * s) * h q * (⟪q, gradient g q⟫_ℝ / (1 - ‖q‖ ^ 2))) * feneWeight s q := by
  have hw := (hasGradientAt_feneWeight s hq).hasFDerivAt
  have hh' := hh.hasGradientAt.hasFDerivAt
  have hprod : HasGradientAt (fun x ↦ feneWeight s x * h x)
      (feneWeight s q • gradient h q + h q • ((-2 * s * feneWeight (s - 1) q) • q)) q := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hm := hw.mul hh'
    convert hm using 1
    ext v
    simp only [InnerProductSpace.toDual_apply_apply, add_apply, smul_apply,
      inner_add_left, real_inner_smul_left, smul_eq_mul]
  rw [hprod.gradient, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left, ← feneWeight_div_one_sub_norm_sq hq]
  ring

private theorem inner_matMulConfig_symm {D : Matrix (Fin 3) (Fin 3) ℝ} (hD : Dᵀ = D)
    (u v : ConfigSpace) :
    ⟪u, matMulConfig D v⟫_ℝ = ⟪matMulConfig D u, v⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, matMulConfig_coord, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hij : D j i = D i j := by
    have := congrFun (congrFun hD i) j
    simpa [Matrix.transpose_apply] using this
  rw [hij]
  ring

private theorem hasGradientAt_tensorContract {D : Matrix (Fin 3) (Fin 3) ℝ} (hD : Dᵀ = D)
    (q : ConfigSpace) :
    HasGradientAt (tensorContract D) ((2 : ℝ) • matMulConfig D q) q := by
  have h1 := (hasFDerivAt_id q).inner ℝ (matMulConfigCLM D).hasFDerivAt
  rw [hasGradientAt_iff_hasFDerivAt]
  convert h1 using 1
  · ext x
    simp [tensorContract_def]
  · ext v
    simp only [InnerProductSpace.toDual_apply_apply, real_inner_smul_left,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply, id_eq, matMulConfig_apply]
    have hsym := inner_matMulConfig_symm hD q v
    rw [matMulConfig_apply, matMulConfig_apply] at hsym
    rw [hsym, real_inner_comm (matMulConfigCLM D q) v]
    ring

/-- Vanishing of the steady-state Fokker–Planck probability flux on `unitBall` for the irrotational
steady-state distribution `fEqD` whenever $\bm{D}^\top = \bm{D}$ and $\mathrm{De} \ne 0$. -/
theorem fEqD_steady_state_flux_zero (b : ℝ) {De : ℝ} (hDe : De ≠ 0)
    {D : Matrix (Fin 3) (Fin 3) ℝ} (hD : Dᵀ = D) (Z : ℝ) {q : ConfigSpace}
    (hq : q ∈ unitBall) :
    (1 / De) • gradient (fEqD b De D Z) q +
        (b / De) • ((fEqD b De D Z q / (1 - ‖q‖ ^ 2)) • q) -
        (fEqD b De D Z q) • matMulConfig D q = 0 := by
  have hw := (hasGradientAt_feneWeight (b / 2) hq).hasFDerivAt
  have htc := (hasGradientAt_tensorContract hD q).hasFDerivAt
  have hexp : HasFDerivAt (fun x ↦ Real.exp ((De / 2) * tensorContract D x))
      ((Real.exp ((De / 2) * tensorContract D q) * (De / 2)) •
        (InnerProductSpace.toDual ℝ ConfigSpace) ((2 : ℝ) • matMulConfig D q)) q := by
    have h1 := (htc.const_mul (De / 2)).exp
    convert h1 using 1
    ext v; simp [smul_eq_mul]; ring
  have hmul : HasGradientAt (fEqD b De D Z)
      ((-(b * fEqD b De D Z q / (1 - ‖q‖ ^ 2))) • q +
        (De * fEqD b De D Z q) • matMulConfig D q) q := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hprod := (hw.const_mul Z⁻¹).mul hexp
    convert hprod using 1
    · ext x; simp [fEqD_def, mul_assoc]
    · ext v
      simp only [InnerProductSpace.toDual_apply_apply, add_apply, smul_apply,
        inner_add_left, real_inner_smul_left, smul_eq_mul, fEqD_def]
      rw [show feneWeight (b / 2 - 1) q = feneWeight (b / 2) q / (1 - ‖q‖ ^ 2) from
        (feneWeight_div_one_sub_norm_sq hq).symm]
      ring
  rw [hmul.gradient, smul_add, smul_smul, smul_smul, smul_smul]
  have h1 : (1 / De) * -(b * fEqD b De D Z q / (1 - ‖q‖ ^ 2)) +
      (b / De) * (fEqD b De D Z q / (1 - ‖q‖ ^ 2)) = 0 := by
    field_simp [hDe]; ring
  have h2 : (1 / De) * (De * fEqD b De D Z q) = fEqD b De D Z q := by
    field_simp [hDe]
  rw [h2]
  have hrearr :
      ((1 / De) * -(b * fEqD b De D Z q / (1 - ‖q‖ ^ 2))) • q +
          fEqD b De D Z q • matMulConfig D q +
          ((b / De) * (fEqD b De D Z q / (1 - ‖q‖ ^ 2))) • q -
          fEqD b De D Z q • matMulConfig D q =
        ((1 / De) * -(b * fEqD b De D Z q / (1 - ‖q‖ ^ 2)) +
          (b / De) * (fEqD b De D Z q / (1 - ‖q‖ ^ 2))) • q := by
    rw [add_smul]; abel
  rw [hrearr, h1, zero_smul]

/-- Time derivative of the manufactured solution $f_{\mathrm{exact}}(\bm{q}, t) =
f_{eq}^{\bm{D}}(\bm{q})\exp(-1 / t)$: equals the source term
$S(\bm{q}, t) = \frac{1}{t^2} f_{eq}^{\bm{D}}(\bm{q})\exp(-1 / t)$ for $t \ne 0$. -/
theorem mms_time_deriv (b De : ℝ) (D : Matrix (Fin 3) (Fin 3) ℝ) (Z : ℝ)
    (q : ConfigSpace) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun τ ↦ fEqD b De D Z q * Real.exp (-1 / τ))
      ((1 / t ^ 2) * fEqD b De D Z q * Real.exp (-1 / t)) t := by
  have hinv : HasDerivAt (fun τ : ℝ ↦ -1 / τ) (1 / t ^ 2) t := by
    have h1 := (hasDerivAt_inv ht).neg
    convert h1 using 1
    · ext τ; simp [div_eq_mul_inv]
    · ring
  have hexp := hinv.exp.const_mul (fEqD b De D Z q)
  convert hexp using 1
  ring

/-- The spatial Fokker–Planck flux of the manufactured solution
$f_{\mathrm{exact}}(\bm{q}, t) = f_{eq}^{\bm{D}}(\bm{q})\exp(-1 / t)$ vanishes identically on
`unitBall` for symmetric $\bm{D}$ and $\mathrm{De} \ne 0$. -/
theorem mms_spatial_flux_zero (b : ℝ) {De : ℝ} (hDe : De ≠ 0)
    {D : Matrix (Fin 3) (Fin 3) ℝ} (hD : Dᵀ = D) (Z t : ℝ) {q : ConfigSpace}
    (hq : q ∈ unitBall) :
    let fExact : ConfigSpace → ℝ := fun x ↦ fEqD b De D Z x * Real.exp (-1 / t)
    (1 / De) • gradient fExact q +
        (b / De) • ((fExact q / (1 - ‖q‖ ^ 2)) • q) -
        (fExact q) • matMulConfig D q = 0 := by
  intro fExact
  have hgrad_base : HasGradientAt (fEqD b De D Z) (gradient (fEqD b De D Z) q) q := by
    have hw := (hasGradientAt_feneWeight (b / 2) hq).hasFDerivAt
    have htc := (hasGradientAt_tensorContract hD q).hasFDerivAt
    have hf_eq : fEqD b De D Z =
        fun x ↦ Z⁻¹ * feneWeight (b / 2) x * Real.exp ((De / 2) * tensorContract D x) :=
      funext (fEqD_def b De D Z)
    have hdiff : DifferentiableAt ℝ (fEqD b De D Z) q := by
      rw [hf_eq]
      exact (hw.differentiableAt.const_mul Z⁻¹).mul ((htc.differentiableAt.const_mul (De / 2)).exp)
    exact hdiff.hasGradientAt
  have hgrad_f : HasGradientAt fExact (Real.exp (-1 / t) • gradient (fEqD b De D Z) q) q := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have h1 := hgrad_base.hasFDerivAt.mul_const (Real.exp (-1 / t))
    convert h1 using 1
    ext v
    simp only [InnerProductSpace.toDual_apply_apply, smul_apply,
      real_inner_smul_left, smul_eq_mul]
  have hflux0 := fEqD_steady_state_flux_zero b hDe hD Z hq
  have hsc := congrArg (fun x ↦ Real.exp (-1 / t) • x) hflux0
  simp only [smul_zero, smul_sub, smul_add, smul_smul] at hsc
  rw [hgrad_f.gradient, smul_smul, smul_smul]
  dsimp [fExact]
  have hrew1 : (1 / De) * Real.exp (-1 / t) = Real.exp (-1 / t) * (1 / De) := mul_comm _ _
  have hrew2 : (b / De) * (fEqD b De D Z q * Real.exp (-1 / t) / (1 - ‖q‖ ^ 2)) =
      Real.exp (-1 / t) * ((b / De) * (fEqD b De D Z q / (1 - ‖q‖ ^ 2))) := by ring
  have hrew3 : fEqD b De D Z q * Real.exp (-1 / t) = Real.exp (-1 / t) * fEqD b De D Z q :=
    mul_comm _ _
  rw [hrew1, hrew2, hrew3]
  simpa only [smul_smul] using hsc

/-- FENE-P zero-flow equilibrium check comparing the exact unclosed spring-force factor $2b$ against
the literal eq. (410) coefficient $b$: at $\bm{K} = \bm{0}$ and
$\bm{C} = \frac{1}{b + 3}\bm{I}$ (for $b > 0$, $\mathrm{De} > 0$), the corrected FENE-P
right-hand side vanishes identically while the literal eq. (410) right-hand side equals
$\frac{1}{\mathrm{De}}\bm{I} \ne \bm{0}$. -/
theorem feneP_equilibrium_factor_check {b De : ℝ} (hb : 0 < b) (hDe : 0 < De) :
    let C : Matrix (Fin 3) (Fin 3) ℝ := (1 / (b + 3)) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
    (2 / De) • (1 : Matrix (Fin 3) (Fin 3) ℝ) -
        (2 * b / De) • ((1 - Matrix.trace C)⁻¹ • C) = 0 ∧
      (2 / De) • (1 : Matrix (Fin 3) (Fin 3) ℝ) -
        (b / De) • ((1 - Matrix.trace C)⁻¹ • C) =
        (1 / De) • (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
      (2 / De) • (1 : Matrix (Fin 3) (Fin 3) ℝ) -
        (b / De) • ((1 - Matrix.trace C)⁻¹ • C) ≠ 0 := by
  intro C
  have hb3 : b + 3 ≠ 0 := by linarith
  have htr : Matrix.trace C = 3 / (b + 3) := by
    dsimp [C]
    rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
    simp [smul_eq_mul]
    ring
  have hsub : 1 - Matrix.trace C = b / (b + 3) := by
    rw [htr]; field_simp [hb3]; ring
  have hterm : (1 - Matrix.trace C)⁻¹ • C = (1 / b) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [hsub]
    dsimp [C]
    rw [smul_smul]
    congr 1
    field_simp [hb.ne', hb3]
  have hlit : (2 / De) • (1 : Matrix (Fin 3) (Fin 3) ℝ) -
      (b / De) • ((1 - Matrix.trace C)⁻¹ • C) =
      (1 / De) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [hterm, smul_smul, ← sub_smul]
    congr 1
    field_simp [hb.ne', hDe.ne']
    ring
  refine ⟨?_, hlit, ?_⟩
  · rw [hterm, smul_smul, ← sub_smul]
    have h0 : 2 / De - 2 * b / De * (1 / b) = 0 := by
      field_simp [hb.ne', hDe.ne']; ring
    rw [h0, zero_smul]
  · rw [hlit]
    intro hzero
    have h00 := congrFun (congrFun hzero 0) 0
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      Matrix.zero_apply] at h00
    exact (div_pos one_pos hDe).ne' h00

end Papers.arxiv_2602_07752
