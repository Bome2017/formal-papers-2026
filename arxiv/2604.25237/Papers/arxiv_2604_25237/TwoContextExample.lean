module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaniv Shulman, "Generalized Local
   Polynomial Regression with Decomposed Context-Aware Kernels", arXiv:2604.25237 (v1),
   https://arxiv.org/abs/2604.25237. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_25237.Consistency
public import Papers.arxiv_2604_25237.CounterexampleMoments
public import TauCeti.Probability.Distributions.Uniform.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace

/-!
# Generalized Context-Aware LPR: Non-Degenerate Two-Context Joint Non-Vacuity Model

This module constructs a concrete, non-degenerate `d = 2`, `p = 1` (local linear), `J = 2`
two-context GC-LPR model instantiating the shared-coordinate continuous + discrete context kernel
pattern of Section 3.2 (`gclpr.tex:213-230`):

- Primary Euclidean coordinates `Z = (Z_0, Z_1) ∈ ℝ^2` distributed i.i.d. `Uniform(-1, 1)^2`
  with product Epanechnikov kernel `K_0` and shrinking bandwidth `H_n = (n + 2)^{-1/3} I_2`.
- Overlapping continuous context `ψ_1(Z, C) = Z_1` with Cauchy kernel `(1 + (a - b)^2)⁻¹` and
  discrete categorical context `ψ_2(Z, C) = C ∈ Bool` (`Bernoulli(1/2)`) with Aitchison–Aitken
  kernel (`1` on match, `1/2` on mismatch).
- Context-dependent mean `m_C(Z) = Z_0 + 1_{C = true}` and independent Rademacher `±1` noise
  (`σ^2 = 1`).

At `x★ = ((0, 0), true)`, all Section 5.1 assumptions (`IsDesignSmoothAt`,
`IsObservationRegressionModel`, `IsEuclideanKernelRegular`, `HasCompactSupport`,
`IsContextKernelRegularAt`, `IsContextWeightPositiveAt`, `IsResidualMomentRegularAt`) hold jointly,
with non-constant `γ_{x★}`, nonzero context-smoothing bias `m_W(0; x★) = 2/3 ≠ 1 = m_{true}(0)`,
variance inflation `Φ(x★) = 106/81 > 1 = σ^2`, and full instantiation of Proposition 1,
Proposition 2, and Corollary 1 under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2604.25237».twoCtxBaseKernel`, `Papers.«arxiv-2604.25237».twoCtxBandwidth`,
  `Papers.«arxiv-2604.25237».twoCtx_kernel_regular`: 2D product Epanechnikov kernel and regularity.
- `Papers.«arxiv-2604.25237».twoCtxKernel`, `Papers.«arxiv-2604.25237».twoCtxQuery`,
  `Papers.«arxiv-2604.25237».twoCtxMeasure`, `Papers.«arxiv-2604.25237».twoCtxX`,
  `Papers.«arxiv-2604.25237».twoCtxY`, `Papers.«arxiv-2604.25237».twoCtxCondKernel`:
  two-context (`J = 2`) local-linear GC-LPR setup and data-generating process.
- `Papers.«arxiv-2604.25237».twoCtx_assumptions`,
  `Papers.«arxiv-2604.25237».twoCtx_nontriviality`: joint inhabitation of all Section 5.1
  assumptions and non-degenerate instantiation of Propositions 1–2 and Corollary 1.

## Source correspondence

- Section 3.2 Example (`gclpr.tex:213-230`)
- Section 5.1 (`gclpr.tex:331-393`, `\label{ass:data}`–`\label{ass:variance_moment}`)
- Section 5.2 (`gclpr.tex:425-507`, `\label{prop:bias}`, `\label{prop:variance}`,
  `\label{cor:mw_consistency}`)

-/

public section

namespace Papers.arxiv_2604_25237

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped BigOperators Matrix ENNReal

private abbrev E₂ := EuclideanSpace ℝ (Fin 2)
private abbrev E₁' := EuclideanSpace ℝ (Fin 1)

/-! ### 2D Euclidean transport, bandwidth sequence, and product Epanechnikov kernel -/

/-- Canonical embedding `ℝ × ℝ → EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def toE₂ (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.consEquivL ℝ 1 (p.1, toE₁ p.2)

private lemma toE₂_def (p : ℝ × ℝ) :
    toE₂ p = EuclideanSpace.consEquivL ℝ 1 (p.1, toE₁ p.2) := by rfl

@[simp]
lemma toE₂_ofLp_zero (p : ℝ × ℝ) : (toE₂ p).ofLp 0 = p.1 := by
  exact EuclideanSpace.consEquivL_apply_zero (𝕜 := ℝ) (p.1, toE₁ p.2)

@[simp]
lemma toE₂_ofLp_one (p : ℝ × ℝ) : (toE₂ p).ofLp 1 = p.2 := by
  have h : (toE₂ p).ofLp (Fin.succ (0 : Fin 1)) = (toE₁ p.2).ofLp 0 :=
    EuclideanSpace.consEquivL_apply_succ (𝕜 := ℝ) (p.1, toE₁ p.2) 0
  simpa [toE₁_ofLp] using h

private lemma continuous_toE₂ : Continuous toE₂ := by
  rw [show toE₂ = fun p : ℝ × ℝ ↦ EuclideanSpace.consEquivL ℝ 1 (p.1, toE₁ p.2) from rfl]
  exact (EuclideanSpace.consEquivL ℝ 1).continuous.comp
    (continuous_fst.prodMk (continuous_toE₁.comp continuous_snd))

private lemma measurable_toE₂ : Measurable toE₂ := continuous_toE₂.measurable

private lemma continuous_e₂_proj (j : Fin 2) :
    Continuous (fun t : E₂ ↦ t.ofLp j) :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).continuous

private lemma measurable_e₂_proj (j : Fin 2) :
    Measurable (fun t : E₂ ↦ t.ofLp j) :=
  (continuous_e₂_proj j).measurable

private noncomputable def e₂MeasEquiv : (ℝ × ℝ) ≃ᵐ E₂ where
  toFun := toE₂
  invFun t := (t.ofLp 0, t.ofLp 1)
  left_inv p := by ext <;> simp
  right_inv t := by
    ext j
    fin_cases j <;> simp
  measurable_toFun := measurable_toE₂
  measurable_invFun := (measurable_e₂_proj 0).prodMk (measurable_e₂_proj 1)

private lemma measurePreserving_toE₂ :
    MeasurePreserving toE₂ (volume.prod volume) (volume : Measure E₂) := by
  let e1 : ℝ ≃ᵐ E₁' :=
    { toFun := toE₁
      invFun := fun t ↦ t.ofLp 0
      left_inv := fun r ↦ toE₁_ofLp r
      right_inv := toE₁_surj
      measurable_toFun := measurable_toE₁
      measurable_invFun := measurable_ofLp₀ }
  have hm1 : MeasurePreserving (Prod.map (id : ℝ → ℝ) toE₁)
      (volume.prod volume) (volume.prod (volume : Measure E₁')) :=
    (MeasurePreserving.id volume).prod measurePreserving_toE₁
  have hm2 : MeasurePreserving (EuclideanSpace.consEquivL ℝ 1)
      ((volume : Measure ℝ).prod (volume : Measure E₁')) (volume : Measure E₂) :=
    EuclideanSpace.measurePreserving_consEquivL 1
  have hcomp : toE₂ = (EuclideanSpace.consEquivL ℝ 1) ∘ Prod.map (id : ℝ → ℝ) toE₁ := rfl
  rw [hcomp]
  exact hm2.comp hm1

private lemma measurePreserving_e₂ :
    MeasurePreserving e₂MeasEquiv (volume.prod volume) (volume : Measure E₂) :=
  measurePreserving_toE₂

private lemma integral_e₂_mul (f g : ℝ → ℝ) :
    ∫ t : E₂, f (t.ofLp 0) * g (t.ofLp 1) = (∫ r, f r) * (∫ r, g r) := by
  rw [← measurePreserving_e₂.integral_comp']
  have hEq : (fun p : ℝ × ℝ ↦ f ((e₂MeasEquiv p).ofLp 0) * g ((e₂MeasEquiv p).ofLp 1)) =
      fun p : ℝ × ℝ ↦ f p.1 * g p.2 := by
    ext p; simp [e₂MeasEquiv]
  rw [hEq, integral_prod_mul]

/-- 1D Epanechnikov kernel `r ↦ (3/4)(1 - r^2) 1_{|r| ≤ 1}`. -/
noncomputable def epa1D (r : ℝ) : ℝ :=
  if |r| ≤ 1 then (3 / 4 : ℝ) * (1 - r ^ 2) else 0

@[simp]
lemma epa1D_apply (r : ℝ) :
    epa1D r = if |r| ≤ 1 then (3 / 4 : ℝ) * (1 - r ^ 2) else 0 := by rfl

private lemma epa1D_eq_max (r : ℝ) : epa1D r = max 0 ((3 / 4 : ℝ) * (1 - r ^ 2)) := by
  rw [epa1D_apply]
  split_ifs with hr
  · have hsq : r ^ 2 ≤ 1 := by nlinarith [sq_abs r, abs_le.mp hr]
    exact (max_eq_right (by linarith)).symm
  · have hlt : 1 < |r| := lt_of_not_ge hr
    have hsq : 1 < r ^ 2 := by nlinarith [sq_abs r]
    exact (max_eq_left (by linarith)).symm

private lemma continuous_epa1D : Continuous epa1D := by
  rw [show epa1D = fun r ↦ max 0 ((3 / 4 : ℝ) * (1 - r ^ 2)) from funext epa1D_eq_max]
  exact continuous_const.max (continuous_const.mul (continuous_const.sub (continuous_pow 2)))

private lemma epa1D_nonneg (r : ℝ) : 0 ≤ epa1D r := by
  rw [epa1D_eq_max]; exact le_max_left _ _

private lemma epa1D_even (r : ℝ) : epa1D (-r) = epa1D r := by
  simp [epa1D_apply]

private lemma epa1D_integral_one : ∫ r : ℝ, epa1D r = 1 := by
  have h1 : epa1D = Set.indicator (Set.Icc (-1 : ℝ) 1) (fun r ↦ (3 / 4 : ℝ) * (1 - r ^ 2)) := by
    ext r; simp only [epa1D_apply, Set.indicator_apply, Set.mem_Icc, abs_le]
  rw [h1, integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num)]
  simp_rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub intervalIntegrable_const
      ((continuous_pow 2).intervalIntegrable _ _),
    intervalIntegral.integral_const, integral_pow]
  norm_num

private lemma epa1D_integral_lin : ∫ r : ℝ, r * epa1D r = 0 := by
  have h1 : (fun r : ℝ ↦ r * epa1D r) =
      Set.indicator (Set.Icc (-1 : ℝ) 1) (fun r ↦ (3 / 4 : ℝ) * (r - r ^ 3)) := by
    ext r; simp only [epa1D_apply, Set.indicator_apply, Set.mem_Icc, abs_le]; split_ifs <;> ring
  rw [h1, integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      ((continuous_pow 3).intervalIntegrable _ _)]
  simp only [integral_pow]
  change (3 / 4 : ℝ) * ((∫ x : ℝ in (-1 : ℝ)..1, x) - _) = 0
  rw [integral_id]
  norm_num

private lemma epa1D_integral_sq : ∫ r : ℝ, r ^ 2 * epa1D r = 1 / 5 := by
  have h1 : (fun r : ℝ ↦ r ^ 2 * epa1D r) =
      Set.indicator (Set.Icc (-1 : ℝ) 1) (fun r ↦ (3 / 4 : ℝ) * (r ^ 2 - r ^ 4)) := by
    ext r; simp only [epa1D_apply, Set.indicator_apply, Set.mem_Icc, abs_le]; split_ifs <;> ring
  rw [h1, integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub ((continuous_pow 2).intervalIntegrable _ _)
      ((continuous_pow 4).intervalIntegrable _ _),
    integral_pow, integral_pow]
  norm_num

/-- Product Epanechnikov kernel `K_0(t) = epa1D(t_0) * epa1D(t_1)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def twoCtxBaseKernel (t : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  epa1D (t.ofLp 0) * epa1D (t.ofLp 1)

@[simp]
lemma twoCtxBaseKernel_apply (t : EuclideanSpace ℝ (Fin 2)) :
    twoCtxBaseKernel t = epa1D (t.ofLp 0) * epa1D (t.ofLp 1) := by rfl

private lemma continuous_twoCtxBaseKernel : Continuous twoCtxBaseKernel :=
  (continuous_epa1D.comp (continuous_e₂_proj 0)).mul (continuous_epa1D.comp (continuous_e₂_proj 1))

private lemma hasCompactSupport_twoCtxBaseKernel : HasCompactSupport twoCtxBaseKernel := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E₂) 2) ?_
  intro t ht
  rw [Function.mem_support, twoCtxBaseKernel_apply] at ht
  have h0 : |t.ofLp 0| ≤ 1 := by
    by_contra hnot
    exact ht (by simp [epa1D_apply, hnot])
  have h1 : |t.ofLp 1| ≤ 1 := by
    by_contra hnot
    exact ht (by simp [epa1D_apply, hnot])
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖t‖ ^ 2 ≤ 4 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_abs (t.ofLp 0), sq_abs (t.ofLp 1), abs_le.mp h0, abs_le.mp h1]
  nlinarith [norm_nonneg t]

/-- Shrinking `2 × 2` isotropic bandwidth matrix `H_n = (n + 2)^{-1/3} I_2`. -/
noncomputable def twoCtxBandwidth (n : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ((n + 2 : ℝ) ^ (-(1 / 3 : ℝ))) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

private lemma twoCtxBandwidth_eq (n : ℕ) :
    twoCtxBandwidth n = ceScalarBandwidth n • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [twoCtxBandwidth, ceScalarBandwidth_def]

private lemma twoCtxBandwidth_det (n : ℕ) :
    (twoCtxBandwidth n).det = (ceScalarBandwidth n) ^ 2 := by
  rw [twoCtxBandwidth_eq, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]

private lemma posDef_twoCtxBandwidth (n : ℕ) : (twoCtxBandwidth n).PosDef := by
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [twoCtxBandwidth_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
  · rw [twoCtxBandwidth_eq]
    have hsum : ∀ f : Fin 2 → ℝ → ℝ, (∀ i, f i 0 = 0) →
        x.sum f = f 0 (x 0) + f 1 (x 1) := fun f hf ↦ by
      rw [Finsupp.sum_fintype _ _ hf, Fin.sum_univ_two]
    rw [hsum _ (fun i ↦ by simp), hsum _ (fun j ↦ by simp), hsum _ (fun j ↦ by simp)]
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [star_trivial, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      ↓reduceIte, h01, h10]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h0
      rw [not_or, not_ne_iff, not_ne_iff] at h0
      exact hx (Finsupp.ext fun j ↦ by fin_cases j <;> simp [h0.1, h0.2])
    have hpos : 0 < x 0 * x 0 + x 1 * x 1 := by
      rcases hne with h | h
      · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr h) (mul_self_nonneg _)
      · exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr h)
    calc
      0 < ceScalarBandwidth n * (x 0 * x 0 + x 1 * x 1) :=
          mul_pos (ceScalarBandwidth_pos n) hpos
      _ = x 0 * (ceScalarBandwidth n * 1) * x 0 + x 0 * (ceScalarBandwidth n * 0) * x 1 +
            (x 1 * (ceScalarBandwidth n * 0) * x 0 + x 1 * (ceScalarBandwidth n * 1) * x 1) := by
          ring

private lemma tendsto_bandwidthOpNorm_twoCtx :
    Tendsto (fun n ↦ bandwidthOpNorm (twoCtxBandwidth n)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n ↦ bandwidthOpNorm (counterexampleBandwidth n)) atTop (𝓝 0) :=
    tendsto_bandwidthOpNorm_counterexampleBandwidth
  have hle : ∀ n, bandwidthOpNorm (twoCtxBandwidth n) ≤ ceScalarBandwidth n := fun n ↦ by
    rw [bandwidthOpNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (ceScalarBandwidth_pos n).le fun v ↦ ?_
    have hApp : (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (twoCtxBandwidth n))) v =
        applyMatrix (twoCtxBandwidth n) v := by
      rw [applyMatrix_def]; rfl
    rw [hApp, twoCtxBandwidth_eq, applyMatrix_smul_one, norm_smul, Real.norm_eq_abs,
      abs_of_pos (ceScalarBandwidth_pos n)]
  refine squeeze_zero (fun n ↦ bandwidthOpNorm_nonneg _) hle ?_
  have hEq : ceScalarBandwidth = fun n ↦ bandwidthOpNorm (counterexampleBandwidth n) := by
    ext n
    refine le_antisymm ?_ ?_
    · have hv : ‖toE₁ 1‖ = 1 := by simp [norm_e₁]
      have h1' := norm_applyMatrix_le (counterexampleBandwidth n) (toE₁ 1)
      rw [counterexampleBandwidth_eq, applyMatrix_smul_one, norm_smul, Real.norm_eq_abs,
        abs_of_pos (ceScalarBandwidth_pos n), hv, mul_one, mul_one,
        ← counterexampleBandwidth_eq] at h1'
      exact h1'
    · rw [bandwidthOpNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ (ceScalarBandwidth_pos n).le fun v ↦ ?_
      have hApp : (LinearMap.toContinuousLinearMap
          (Matrix.toEuclideanLin (counterexampleBandwidth n))) v =
          applyMatrix (counterexampleBandwidth n) v := by
        rw [applyMatrix_def]; rfl
      rw [hApp, counterexampleBandwidth_eq, applyMatrix_smul_one, norm_smul, Real.norm_eq_abs,
        abs_of_pos (ceScalarBandwidth_pos n)]
  simpa [hEq] using h1

private lemma tendsto_nh_top_twoCtx :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * |(twoCtxBandwidth n).det|) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  let B : ℝ := max b 0
  refine ⟨max 2 (Nat.ceil (9 * B ^ 3)), fun n hn ↦ ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hnB : 9 * B ^ 3 ≤ (n : ℝ) :=
    le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (le_max_right _ _) hn))
  rw [twoCtxBandwidth_det, abs_of_nonneg (sq_nonneg _)]
  have hnonneg : 0 ≤ (n : ℝ) * (ceScalarBandwidth n) ^ 2 :=
    mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _)
  have hpow : B ^ 3 ≤ ((n : ℝ) * (ceScalarBandwidth n) ^ 2) ^ 3 := by
    have hsq3 : ((ceScalarBandwidth n) ^ 2) ^ 3 = ((ceScalarBandwidth n) ^ 3) ^ 2 := by ring
    rw [mul_pow, hsq3, ceScalarBandwidth_pow_three]
    have hn_pos : (0 : ℝ) < n := by positivity
    have h2 : (n : ℝ) + 2 ≤ 2 * (n : ℝ) := by
      have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn2
      linarith
    have hInvSq : ((2 * (n : ℝ)) ^ 2)⁻¹ ≤ (((n : ℝ) + 2) ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) h2 2)
    have h1 : (n : ℝ) / 9 ≤ (n : ℝ) / 4 := by linarith
    have h3 : (n : ℝ) ^ 3 * (((n : ℝ) + 2) ^ 2)⁻¹ =
        (n : ℝ) ^ 3 * ((n : ℝ) + 2)⁻¹ ^ 2 := by
      rw [inv_pow]
    calc
      B ^ 3 ≤ (n : ℝ) / 9 := by linarith
      _ ≤ (n : ℝ) / 4 := h1
      _ = (n : ℝ) ^ 3 * ((2 * (n : ℝ)) ^ 2)⁻¹ := by field_simp [hn_pos.ne']; norm_num
      _ ≤ (n : ℝ) ^ 3 * (((n : ℝ) + 2) ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left hInvSq (by positivity)
      _ = (n : ℝ) ^ 3 * ((n : ℝ) + 2)⁻¹ ^ 2 := h3
  exact le_trans (le_max_left b 0) (le_of_pow_le_pow_left₀ three_ne_zero hnonneg hpow)

private def multiIndex21EquivFin3 : MultiIndex 2 1 ≃ Fin 3 where
  toFun α :=
    if α.exp 0 = 1 then 1 else if α.exp 1 = 1 then 2 else 0
  invFun
    | ⟨0, _⟩ => ⟨![0, 0], by simp⟩
    | ⟨1, _⟩ => ⟨![1, 0], by simp⟩
    | ⟨2, _⟩ => ⟨![0, 1], by simp⟩
  left_inv α := by
    dsimp only
    have hsum := α.sum_le
    rw [Fin.sum_univ_two] at hsum
    split_ifs with h0 h1
    · have h1' : α.exp 1 = 0 := by omega
      ext j; fin_cases j <;> simp [h0, h1']
    · have h0' : α.exp 0 = 0 := by omega
      ext j; fin_cases j <;> simp [h0', h1]
    · have h0' : α.exp 0 = 0 := by omega
      have h1' : α.exp 1 = 0 := by omega
      ext j; fin_cases j <;> simp [h0', h1']
  right_inv k := by
    fin_cases k <;> simp

private lemma twoCtx_M0_entry_eq {f g : ℝ → ℝ} {I : E₂ → ℝ}
    (h : ∀ t : E₂, I t = f (t.ofLp 0) * g (t.ofLp 1)) :
    ∫ t : E₂, I t = (∫ r, f r) * (∫ r, g r) := by
  rw [show I = fun t ↦ f (t.ofLp 0) * g (t.ofLp 1) from funext h, integral_e₂_mul]

private lemma isUnit_det_M0_twoCtx :
    IsUnit (kernelMomentMatrix 2 1 twoCtxBaseKernel).det := by
  let e := multiIndex21EquivFin3
  have hdiag : (kernelMomentMatrix 2 1 twoCtxBaseKernel).reindex e e =
      Matrix.diagonal ![(1 : ℝ), 1 / 5, 1 / 5] := by
    ext i j
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, kernelMomentMatrix_apply]
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.diagonal_apply, Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk,
        ↓reduceIte, Fin.reduceEq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        monomialBasis_apply, Fin.prod_univ_two, e, multiIndex21EquivFin3, Equiv.coe_fn_symm_mk,
        Matrix.cons_val_fin_one, twoCtxBaseKernel_apply]
    · rw [twoCtx_M0_entry_eq (f := epa1D) (g := epa1D) (fun _ ↦ by ring),
        epa1D_integral_one, mul_one]
    · rw [twoCtx_M0_entry_eq (f := fun r ↦ r * epa1D r) (g := epa1D) (fun _ ↦ by ring),
        epa1D_integral_lin, zero_mul]
    · rw [twoCtx_M0_entry_eq (f := epa1D) (g := fun r ↦ r * epa1D r) (fun _ ↦ by ring),
        epa1D_integral_lin, mul_zero]
    · rw [twoCtx_M0_entry_eq (f := fun r ↦ r * epa1D r) (g := epa1D) (fun _ ↦ by ring),
        epa1D_integral_lin, zero_mul]
    · rw [twoCtx_M0_entry_eq (f := fun r ↦ r ^ 2 * epa1D r) (g := epa1D) (fun _ ↦ by ring),
        epa1D_integral_sq, epa1D_integral_one, mul_one]
    · rw [twoCtx_M0_entry_eq (f := fun r ↦ r * epa1D r) (g := fun r ↦ r * epa1D r)
        (fun _ ↦ by ring), epa1D_integral_lin, zero_mul]
    · rw [twoCtx_M0_entry_eq (f := epa1D) (g := fun r ↦ r * epa1D r) (fun _ ↦ by ring),
        epa1D_integral_lin, mul_zero]
    · rw [twoCtx_M0_entry_eq (f := fun r ↦ r * epa1D r) (g := fun r ↦ r * epa1D r)
        (fun _ ↦ by ring), epa1D_integral_lin, zero_mul]
    · rw [twoCtx_M0_entry_eq (f := epa1D) (g := fun r ↦ r ^ 2 * epa1D r) (fun _ ↦ by ring),
        epa1D_integral_one, epa1D_integral_sq, one_mul]
  rw [← Matrix.det_reindex_self e, hdiag, Matrix.det_diagonal, Fin.prod_univ_three]
  norm_num

/-- `HasCompactSupport` and `IsEuclideanKernelRegular` for the 2D product Epanechnikov kernel
with `p = 1` and `twoCtxBandwidth`. -/
theorem twoCtx_kernel_regular :
    HasCompactSupport twoCtxBaseKernel ∧
      IsEuclideanKernelRegular 1 twoCtxBaseKernel twoCtxBandwidth where
  left := hasCompactSupport_twoCtxBaseKernel
  right :=
    { measurable_K₀ := continuous_twoCtxBaseKernel.measurable
      nonneg_K₀ := fun t ↦ mul_nonneg (epa1D_nonneg _) (epa1D_nonneg _)
      even_K₀ := fun t ↦ by simp [twoCtxBaseKernel_apply]
      integrable_moment := fun k _ ↦
        ((continuous_norm.pow k).mul continuous_twoCtxBaseKernel).integrable_of_hasCompactSupport
          hasCompactSupport_twoCtxBaseKernel.mul_left
      integral_eq_one := by
        simp_rw [twoCtxBaseKernel_apply]
        rw [integral_e₂_mul, epa1D_integral_one, mul_one]
      posDef_H := posDef_twoCtxBandwidth
      tendsto_opNorm_zero := tendsto_bandwidthOpNorm_twoCtx
      tendsto_nh_top := tendsto_nh_top_twoCtx
      integrable_M₀ := fun α γ ↦ by
        have hCont : Continuous (fun t : E₂ ↦
            monomialBasis 2 1 t α * monomialBasis 2 1 t γ * twoCtxBaseKernel t) := by
          simp_rw [monomialBasis_apply]
          exact ((continuous_finsetProd Finset.univ fun j _ ↦
            (continuous_e₂_proj j).pow _).mul
            (continuous_finsetProd Finset.univ fun j _ ↦
              (continuous_e₂_proj j).pow _)).mul continuous_twoCtxBaseKernel
        exact hCont.integrable_of_hasCompactSupport hasCompactSupport_twoCtxBaseKernel.mul_left
      integrable_Ω₀ := fun α γ ↦ by
        have hEq : (fun t : E₂ ↦
            monomialBasis 2 1 t α * monomialBasis 2 1 t γ * (twoCtxBaseKernel t) ^ 2) =
            fun t ↦ (monomialBasis 2 1 t α * monomialBasis 2 1 t γ * twoCtxBaseKernel t) *
              twoCtxBaseKernel t := by ext t; ring
        have hCont : Continuous (fun t : E₂ ↦
            (monomialBasis 2 1 t α * monomialBasis 2 1 t γ * twoCtxBaseKernel t) *
              twoCtxBaseKernel t) := by
          simp_rw [monomialBasis_apply]
          exact (((continuous_finsetProd Finset.univ fun j _ ↦
            (continuous_e₂_proj j).pow _).mul
            (continuous_finsetProd Finset.univ fun j _ ↦
              (continuous_e₂_proj j).pow _)).mul continuous_twoCtxBaseKernel).mul
            continuous_twoCtxBaseKernel
        rw [hEq]
        exact hCont.integrable_of_hasCompactSupport hasCompactSupport_twoCtxBaseKernel.mul_left
      isUnit_det_M₀ := isUnit_det_M0_twoCtx }

/-! ### Two-context (`J = 2`) decomposed kernel, data-generating process, and conditional law -/

/-- Context codomain family for the `J = 2` example: continuous `Z_geo : ℝ` and categorical
`C_cat : Bool`. -/
abbrev twoCtxSpace : Fin 2 → Type
  | ⟨0, _⟩ => ℝ
  | ⟨1, _⟩ => Bool

/-- Compound two-context decomposed kernel sharing coordinate `1` (`Z_geo`) between the 2D
Euclidean fitting chart and the Cauchy context factor, combined with a discrete Aitchison–Aitken
categorical factor on `Bool` (`gclpr.tex:213-230`). -/
noncomputable def twoCtxKernel :
    DecomposedKernel (EuclideanSpace ℝ (Fin 2) × Bool) 2 2 twoCtxSpace (fun _ ↦ ℝ) where
  chart := Prod.fst
  baseKernel := twoCtxBaseKernel
  contextMap
    | ⟨0, _⟩ => fun x ↦ x.1.ofLp 1
    | ⟨1, _⟩ => fun x ↦ x.2
  contextFactor
    | ⟨0, _⟩ => fun η a b ↦ (1 + (a - b) ^ 2 / η ^ 2)⁻¹
    | ⟨1, _⟩ => fun η c₁ c₂ ↦ if c₁ = c₂ then 1 else (1 + η)⁻¹
  contextBandwidth := fun _ ↦ 1

/-- Query point `x★ = ((0, 0), true)`. -/
def twoCtxQuery : EuclideanSpace ℝ (Fin 2) × Bool :=
  (0, true)

lemma twoCtxKernel_contextWeight_query (x : EuclideanSpace ℝ (Fin 2) × Bool) :
    twoCtxKernel.contextWeight twoCtxQuery x =
      (1 + (x.1.ofLp 1) ^ 2)⁻¹ * (if x.2 then 1 else (1 / 2 : ℝ)) := by
  rw [DecomposedKernel.contextWeight_apply, Fin.prod_univ_two]
  simp only [twoCtxKernel, twoCtxQuery, Fin.isValue]
  have h0 : (1 + ((0 : E₂).ofLp 1 - x.1.ofLp 1) ^ 2 / (1 : ℝ) ^ 2)⁻¹ =
      (1 + (x.1.ofLp 1) ^ 2)⁻¹ := by
    simp
  have h1 : (if (true = x.2) then (1 : ℝ) else (1 + (1 : ℝ))⁻¹) =
      if x.2 then 1 else (1 / 2 : ℝ) := by
    cases x.2 <;> norm_num
  rw [h0, h1]

private noncomputable def twoCtxBoolMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac false + Measure.dirac true)

private instance instIsProbabilityMeasureTwoCtxBool : IsProbabilityMeasure twoCtxBoolMeasure := by
  refine ⟨?_⟩
  rw [twoCtxBoolMeasure, smul_apply, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Measure.dirac_apply' _ MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply, smul_eq_mul, ← two_mul, mul_one]
  exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top

private lemma twoCtxBoolMeasure_integral (f : Bool → ℝ) :
    ∫ b : Bool, f b ∂twoCtxBoolMeasure = (1 / 2 : ℝ) * (f false + f true) := by
  have hInt : ∀ μ : Measure Bool, [IsFiniteMeasure μ] → Integrable f μ :=
    fun μ _ ↦ Integrable.of_finite
  rw [twoCtxBoolMeasure, integral_smul_measure, integral_add_measure (hInt _) (hInt _),
    integral_dirac, integral_dirac]
  norm_num

private noncomputable def twoCtxUnif2Measure : Measure (ℝ × ℝ) :=
  (TauCeti.Probability.uniformMeasure (-1) 1).prod (TauCeti.Probability.uniformMeasure (-1) 1)

private instance instIsProbabilityMeasureTwoCtxUnif2 :
    IsProbabilityMeasure twoCtxUnif2Measure := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-1) 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  unfold twoCtxUnif2Measure
  infer_instance

private noncomputable def twoCtxStepMeasure : Measure ((ℝ × ℝ) × Bool × Bool) :=
  twoCtxUnif2Measure.prod (twoCtxBoolMeasure.prod twoCtxBoolMeasure)

private instance instIsProbabilityMeasureTwoCtxStep :
    IsProbabilityMeasure twoCtxStepMeasure := by
  unfold twoCtxStepMeasure
  infer_instance

/-- Canonical i.i.d. probability measure for the two-context model on
`ℕ → (ℝ × ℝ) × Bool × Bool`. -/
noncomputable def twoCtxMeasure : Measure (ℕ → (ℝ × ℝ) × Bool × Bool) :=
  Measure.infinitePi (fun _ : ℕ ↦ twoCtxStepMeasure)

instance instIsProbabilityMeasureTwoCtxMeasure : IsProbabilityMeasure twoCtxMeasure := by
  unfold twoCtxMeasure
  infer_instance

/-- Marginal design density `f_Z(u) = uniformPDFReal(-1, 1)(u_0) * uniformPDFReal(-1, 1)(u_1)`
on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def twoCtxDesignDensity (u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  TauCeti.Probability.uniformPDFReal (-1) 1 (u.ofLp 0) *
    TauCeti.Probability.uniformPDFReal (-1) 1 (u.ofLp 1)

@[simp]
lemma twoCtxDesignDensity_apply (u : EuclideanSpace ℝ (Fin 2)) :
    twoCtxDesignDensity u =
      TauCeti.Probability.uniformPDFReal (-1) 1 (u.ofLp 0) *
        TauCeti.Probability.uniformPDFReal (-1) 1 (u.ofLp 1) := by rfl

private lemma twoCtxDesignDensity_nonneg (u : E₂) : 0 ≤ twoCtxDesignDensity u := by
  have h1 : ∀ r : ℝ, 0 ≤ TauCeti.Probability.uniformPDFReal (-1) 1 r := fun r ↦ by
    by_cases hr : r ∈ Set.Ioc (-1 : ℝ) 1
    · rw [TauCeti.Probability.uniformPDFReal_of_mem hr]; norm_num
    · rw [TauCeti.Probability.uniformPDFReal_of_notMem hr]
  exact mul_nonneg (h1 _) (h1 _)

private lemma measurable_twoCtxDesignDensity : Measurable twoCtxDesignDensity :=
  (TauCeti.Probability.measurable_uniformPDFReal.comp (measurable_e₂_proj 0)).mul
    (TauCeti.Probability.measurable_uniformPDFReal.comp (measurable_e₂_proj 1))

private lemma twoCtxDesignDensity_eq_quarter {u : E₂}
    (hu0 : |u.ofLp 0| < 1) (hu1 : |u.ofLp 1| < 1) :
    twoCtxDesignDensity u = 1 / 4 := by
  have h0 : u.ofLp 0 ∈ Set.Ioc (-1 : ℝ) 1 := by
    rcases abs_lt.mp hu0 with ⟨ha, hb⟩; exact ⟨ha, hb.le⟩
  have h1 : u.ofLp 1 ∈ Set.Ioc (-1 : ℝ) 1 := by
    rcases abs_lt.mp hu1 with ⟨ha, hb⟩; exact ⟨ha, hb.le⟩
  rw [twoCtxDesignDensity_apply, TauCeti.Probability.uniformPDFReal_of_mem h0,
    TauCeti.Probability.uniformPDFReal_of_mem h1]
  norm_num

/-- Context-dependent true regression function `m_C(Z) = Z_0 + 1_{C = true}`. -/
def twoCtxMeanFn (c : Bool) (u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if c then u.ofLp 0 + 1 else u.ofLp 0

@[simp]
lemma twoCtxMeanFn_apply (c : Bool) (u : EuclideanSpace ℝ (Fin 2)) :
    twoCtxMeanFn c u = if c then u.ofLp 0 + 1 else u.ofLp 0 := by rfl

private def twoCtxRadVal (b : Bool) : ℝ := if b then 1 else -1

private noncomputable def twoCtxRadMeasure : Measure ℝ :=
  twoCtxBoolMeasure.map twoCtxRadVal

private instance instIsProbabilityMeasureTwoCtxRad :
    IsProbabilityMeasure twoCtxRadMeasure := by
  refine ⟨?_⟩
  rw [twoCtxRadMeasure, Measure.map_apply (measurable_of_finite _) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

/-- Predictor sample `X_i(ω) = ((Z_{i,0}, Z_{i,1}), C_i) ∈ ℝ^2 × Bool`. -/
noncomputable def twoCtxX (i : ℕ) (ω : ℕ → (ℝ × ℝ) × Bool × Bool) :
    EuclideanSpace ℝ (Fin 2) × Bool :=
  (toE₂ (ω i).1, (ω i).2.1)

/-- Response sample `Y_i(ω) = m_{C_i}(Z_i) + ε_i` with independent Rademacher noise
`ε_i ∈ {-1, 1}`. -/
noncomputable def twoCtxY (i : ℕ) (ω : ℕ → (ℝ × ℝ) × Bool × Bool) : ℝ :=
  twoCtxMeanFn (ω i).2.1 (toE₂ (ω i).1) + twoCtxRadVal (ω i).2.2

private lemma measurable_twoCtxMeanFn_prod :
    Measurable (fun x : E₂ × Bool ↦ twoCtxMeanFn x.2 x.1) := by
  have h1 : Measurable (fun x : E₂ × Bool ↦ x.1.ofLp 0 + 1) :=
    ((measurable_e₂_proj 0).comp measurable_fst).add measurable_const
  have h0 : Measurable (fun x : E₂ × Bool ↦ x.1.ofLp 0) :=
    (measurable_e₂_proj 0).comp measurable_fst
  have hm : MeasurableSet {x : E₂ × Bool | x.2 = true} :=
    (measurableSet_singleton true).preimage measurable_snd
  exact Measurable.ite hm h1 h0

@[simp]
lemma twoCtxKernel_chart :
    twoCtxKernel.chart = (Prod.fst : EuclideanSpace ℝ (Fin 2) × Bool → EuclideanSpace ℝ (Fin 2)) :=
  by rfl

@[simp]
lemma twoCtxKernel_baseKernel : twoCtxKernel.baseKernel = twoCtxBaseKernel := by rfl

private lemma twoCtxKernel_baseKernel_eq : twoCtxKernel.baseKernel = twoCtxBaseKernel := rfl

private lemma twoCtxBoolMeasure_singleton (b : Bool) : twoCtxBoolMeasure {b} = 2⁻¹ := by
  rw [twoCtxBoolMeasure, smul_apply, add_apply,
    Measure.dirac_apply' _ (measurableSet_singleton b),
    Measure.dirac_apply' _ (measurableSet_singleton b)]
  cases b <;> simp

private lemma twoCtxRadMeasure_integrable_sq :
    Integrable (fun y : ℝ ↦ y ^ 2) twoCtxRadMeasure := by
  rw [twoCtxRadMeasure]
  exact (integrable_map_measure (by fun_prop) (measurable_of_finite _).aemeasurable).mpr
    Integrable.of_finite

private lemma twoCtxRadMeasure_integral_id :
    ∫ y : ℝ, y ∂twoCtxRadMeasure = 0 := by
  rw [twoCtxRadMeasure, integral_map (measurable_of_finite _).aemeasurable (by fun_prop),
    twoCtxBoolMeasure_integral]
  simp [twoCtxRadVal]

private lemma twoCtxRadMeasure_integral_sq :
    ∫ y : ℝ, y ^ 2 ∂twoCtxRadMeasure = 1 := by
  rw [twoCtxRadMeasure, integral_map (measurable_of_finite _).aemeasurable (by fun_prop),
    twoCtxBoolMeasure_integral]
  simp [twoCtxRadVal]
  norm_num

/-- Conditional predictor kernel `κ_X(u) = δ_u ⊗ Bernoulli(1/2)`. -/
noncomputable def twoCtxCondKernelX :
    Kernel (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2) × Bool) :=
  (Kernel.deterministic id measurable_id) ⊗ₖ
    ((Kernel.const (EuclideanSpace ℝ (Fin 2)) twoCtxBoolMeasure).comap Prod.snd measurable_snd)

private noncomputable def twoCtxNoiseKernel :
    Kernel (EuclideanSpace ℝ (Fin 2) × Bool) (ℝ × ℝ) :=
  (Kernel.deterministic (fun x' : E₂ × Bool ↦ twoCtxMeanFn x'.2 x'.1)
      measurable_twoCtxMeanFn_prod) ⊗ₖ
    Kernel.const ((E₂ × Bool) × ℝ) twoCtxRadMeasure

/-- Conditional response kernel `κ_Y(x') = δ_{m_C(Z)} * Rademacher`. -/
noncomputable def twoCtxCondKernelY :
    Kernel (EuclideanSpace ℝ (Fin 2) × Bool) ℝ :=
  twoCtxNoiseKernel.map (fun p : ℝ × ℝ ↦ p.1 + p.2)

/-- Joint conditional distribution kernel `κ = κ_X ⊗ₖ (κ_Y ∘ snd)`. -/
noncomputable def twoCtxCondKernel :
    Kernel (EuclideanSpace ℝ (Fin 2)) ((EuclideanSpace ℝ (Fin 2) × Bool) × ℝ) :=
  twoCtxCondKernelX ⊗ₖ (twoCtxCondKernelY.comap Prod.snd measurable_snd)

instance instIsMarkovKernelTwoCtxCondKernelX : IsMarkovKernel twoCtxCondKernelX := by
  unfold twoCtxCondKernelX
  infer_instance

private instance instIsMarkovKernelTwoCtxNoiseKernel : IsMarkovKernel twoCtxNoiseKernel := by
  unfold twoCtxNoiseKernel
  infer_instance

instance instIsMarkovKernelTwoCtxCondKernelY : IsMarkovKernel twoCtxCondKernelY := by
  unfold twoCtxCondKernelY
  exact Kernel.IsMarkovKernel.map _ (by fun_prop)

instance instIsMarkovKernelTwoCtxCondKernel : IsMarkovKernel twoCtxCondKernel := by
  unfold twoCtxCondKernel
  infer_instance

lemma twoCtxCondKernel_eq :
    twoCtxCondKernel = twoCtxCondKernelX ⊗ₖ (twoCtxCondKernelY.comap Prod.snd measurable_snd) := by
  rfl

private lemma twoCtxCondKernelX_apply (u : E₂) :
    twoCtxCondKernelX u = (Measure.dirac u).prod twoCtxBoolMeasure := by
  have hComap : (Kernel.const E₂ twoCtxBoolMeasure).comap Prod.snd measurable_snd =
      Kernel.const (E₂ × E₂) twoCtxBoolMeasure := by
    ext p s hs; rfl
  rw [twoCtxCondKernelX, hComap]
  ext s hs
  rw [Kernel.compProd_apply hs, Measure.prod_apply hs]
  simp [Kernel.deterministic_apply]

private lemma twoCtxNoiseKernel_apply (x' : E₂ × Bool) :
    twoCtxNoiseKernel x' =
      (Measure.dirac (twoCtxMeanFn x'.2 x'.1)).prod twoCtxRadMeasure := by
  rw [twoCtxNoiseKernel]
  ext s hs
  rw [Kernel.compProd_apply hs, Measure.prod_apply hs]
  simp [Kernel.deterministic_apply]

private lemma twoCtxCondKernelY_apply (x' : E₂ × Bool) :
    twoCtxCondKernelY x' = twoCtxRadMeasure.map (fun r ↦ twoCtxMeanFn x'.2 x'.1 + r) := by
  rw [twoCtxCondKernelY, Kernel.map_apply _ (by fun_prop), twoCtxNoiseKernel_apply]
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs, Measure.map_apply (by fun_prop) hs,
    Measure.prod_apply ((by fun_prop : Continuous fun p : ℝ × ℝ ↦ p.1 + p.2).measurable hs),
    lintegral_dirac]
  rfl

private def twoCtxFiberMap (u : E₂) (bc : Bool × Bool) : (E₂ × Bool) × ℝ :=
  ((u, bc.1), twoCtxMeanFn bc.1 u + twoCtxRadVal bc.2)

private lemma measurable_twoCtxFiberMap (u : E₂) : Measurable (twoCtxFiberMap u) :=
  measurable_of_finite _

private lemma twoCtxCondKernel_apply (u : E₂) :
    twoCtxCondKernel u =
      (twoCtxBoolMeasure.prod twoCtxBoolMeasure).map (twoCtxFiberMap u) := by
  ext s hs
  rw [twoCtxCondKernel_eq, Kernel.compProd_apply hs, twoCtxCondKernelX_apply,
    Measure.map_apply (measurable_twoCtxFiberMap u) hs,
    Measure.prod_apply (measurable_twoCtxFiberMap u hs),
    lintegral_prod _ (Kernel.measurable_kernel_prodMk_left' hs u).aemeasurable, lintegral_dirac]
  congr 1
  ext c
  rw [Kernel.comap_apply]
  dsimp only
  rw [twoCtxCondKernelY_apply,
    Measure.map_apply (by fun_prop) (measurable_prodMk_left hs),
    twoCtxRadMeasure, Measure.map_apply (measurable_of_finite _)
      ((by fun_prop : Continuous fun r ↦ twoCtxMeanFn c u + r).measurable
        (measurable_prodMk_left hs))]
  exact congrArg twoCtxBoolMeasure (Set.ext fun b ↦ by simp [twoCtxFiberMap])

private lemma twoCtxCondKernel_integrable (u : E₂) {f : (E₂ × Bool) × ℝ → ℝ}
    (hf : Measurable f) : Integrable f (twoCtxCondKernel u) := by
  rw [twoCtxCondKernel_apply]
  exact (integrable_map_measure hf.aestronglyMeasurable
    (measurable_twoCtxFiberMap u).aemeasurable).mpr Integrable.of_finite

private lemma twoCtxCondKernel_integral (u : E₂) {f : (E₂ × Bool) × ℝ → ℝ}
    (hf : Measurable f) :
    ∫ xy, f xy ∂(twoCtxCondKernel u) =
      (1 / 4 : ℝ) *
        (f (twoCtxFiberMap u (false, false)) + f (twoCtxFiberMap u (false, true)) +
          f (twoCtxFiberMap u (true, false)) + f (twoCtxFiberMap u (true, true))) := by
  rw [twoCtxCondKernel_apply,
    integral_map (measurable_twoCtxFiberMap u).aemeasurable hf.aestronglyMeasurable,
    integral_prod _ Integrable.of_finite]
  simp only [twoCtxBoolMeasure_integral]
  ring

private lemma measurable_twoCtxWeight_query :
    Measurable (twoCtxKernel.contextWeight twoCtxQuery) := by
  have hEq : twoCtxKernel.contextWeight twoCtxQuery =
      fun x : E₂ × Bool ↦
        (1 + (x.1.ofLp 1) ^ 2)⁻¹ * (if x.2 then (1 : ℝ) else 1 / 2) := by
    ext x; exact twoCtxKernel_contextWeight_query x
  rw [hEq]
  have h0 : Measurable (fun x : E₂ × Bool ↦ (1 + (x.1.ofLp 1) ^ 2)⁻¹) :=
    ((measurable_const.add ((measurable_e₂_proj 1).comp measurable_fst |>.pow_const 2))).inv
  have h1 : Measurable (fun x : E₂ × Bool ↦ if x.2 then (1 : ℝ) else 1 / 2) :=
    Measurable.ite ((measurableSet_singleton true).preimage measurable_snd)
      measurable_const measurable_const
  exact h0.mul h1

/-- Exact conditional context weight `γ_{x★}(u) = (1 + u_1^2)⁻¹ * (3 / 4)` for the two-context
model. -/
theorem twoCtx_condWeight (u : EuclideanSpace ℝ (Fin 2)) :
    twoCtxKernel.condWeight twoCtxCondKernel twoCtxQuery u =
      (1 + (u.ofLp 1) ^ 2)⁻¹ * (3 / 4 : ℝ) := by
  have hm : Measurable (fun xy : (E₂ × Bool) × ℝ ↦
      twoCtxKernel.contextWeight twoCtxQuery xy.1) :=
    measurable_twoCtxWeight_query.comp measurable_fst
  have hInt := twoCtxCondKernel_integral u hm
  rw [DecomposedKernel.condWeight_apply, hInt]
  simp only [twoCtxFiberMap, twoCtxKernel_contextWeight_query, Bool.false_eq_true, ↓reduceIte]
  ring

/-- Exact context-smoothed conditional mean `m_W(u; x★) = u_0 + 2 / 3` for the two-context
model. -/
theorem twoCtx_smoothedMean (u : EuclideanSpace ℝ (Fin 2)) :
    twoCtxKernel.smoothedMean twoCtxCondKernel twoCtxQuery u = u.ofLp 0 + 2 / 3 := by
  have hm : Measurable (fun xy : (E₂ × Bool) × ℝ ↦
      xy.2 * twoCtxKernel.contextWeight twoCtxQuery xy.1) :=
    measurable_snd.mul (measurable_twoCtxWeight_query.comp measurable_fst)
  have hInt := twoCtxCondKernel_integral u hm
  rw [DecomposedKernel.smoothedMean_apply, twoCtx_condWeight,
    DecomposedKernel.condWeightedResponse_apply, hInt]
  simp only [twoCtxFiberMap, twoCtxKernel_contextWeight_query, twoCtxMeanFn_apply, twoCtxRadVal,
    Bool.false_eq_true, ↓reduceIte]
  have hne : (1 + (u.ofLp 1) ^ 2)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
  field_simp [hne]
  ring

/-- Exact effective residual conditional second moment
`ν_{x★}(u) = ((1 + u_1^2)⁻¹)^2 * (53 / 72)` for the two-context model. -/
theorem twoCtx_residualMoment (u : EuclideanSpace ℝ (Fin 2)) :
    twoCtxKernel.residualMoment twoCtxCondKernel twoCtxQuery u =
      ((1 + (u.ofLp 1) ^ 2)⁻¹) ^ 2 * (53 / 72 : ℝ) := by
  rw [DecomposedKernel.residualMoment_apply]
  have hm : Measurable (fun xy : (E₂ × Bool) × ℝ ↦
      (twoCtxKernel.contextWeight twoCtxQuery xy.1) ^ 2 *
        (xy.2 - twoCtxKernel.smoothedMean twoCtxCondKernel twoCtxQuery u) ^ 2) :=
    ((measurable_twoCtxWeight_query.comp measurable_fst).pow_const 2).mul
      ((measurable_snd.sub measurable_const).pow_const 2)
  rw [twoCtxCondKernel_integral u hm]
  simp only [twoCtx_smoothedMean, twoCtxFiberMap, twoCtxKernel_contextWeight_query,
    twoCtxMeanFn_apply, twoCtxRadVal, Bool.false_eq_true, ↓reduceIte]
  ring

/-- Exact effective residual variance factor `Φ(x★) = 106 / 81 > 1` for the two-context model. -/
theorem twoCtx_residualFactor :
    twoCtxKernel.residualFactor twoCtxCondKernel twoCtxQuery = 106 / 81 := by
  rw [DecomposedKernel.residualFactor_apply, twoCtxKernel_chart,
    twoCtx_residualMoment, twoCtx_condWeight]
  simp only [twoCtxQuery, PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero, inv_one, one_pow, one_mul]
  norm_num

private lemma map_toE₂_unif2Measure :
    twoCtxUnif2Measure.map toE₂ =
      volume.withDensity fun u : EuclideanSpace ℝ (Fin 2) ↦
        ENNReal.ofReal (twoCtxDesignDensity u) := by
  have hU := TauCeti.Probability.uniformMeasure_eq_withDensity (a := (-1 : ℝ)) (b := 1)
  have hDens : (fun r : ℝ ↦ pdf.uniformPDF (Set.Ioc (-1 : ℝ) 1) r volume) =
      fun r ↦ ENNReal.ofReal (TauCeti.Probability.uniformPDFReal (-1) 1 r) := by
    ext r; exact TauCeti.Probability.uniformPDF_eq_ofReal_uniformPDFReal r
  let f : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal (TauCeti.Probability.uniformPDFReal (-1) 1 r)
  have hf_meas : Measurable f :=
    ENNReal.continuous_ofReal.measurable.comp TauCeti.Probability.measurable_uniformPDFReal
  have hUf : TauCeti.Probability.uniformMeasure (-1) 1 = volume.withDensity f := by
    rw [hU, hDens]
  have : IsProbabilityMeasure (volume.withDensity f) :=
    hUf ▸ TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have hProd : (volume.withDensity f).prod (volume.withDensity f) =
      (volume.prod volume).withDensity (fun p : ℝ × ℝ ↦ f p.1 * f p.2) := by
    refine Measure.prod_eq (μ := volume.withDensity f) (ν := volume.withDensity f)
      (μν := (volume.prod volume).withDensity fun p : ℝ × ℝ ↦ f p.1 * f p.2)
      fun s t hs ht ↦ ?_
    rw [withDensity_apply _ (hs.prod ht), ← lintegral_indicator (hs.prod ht)]
    have hEq : (fun p : ℝ × ℝ ↦ (s ×ˢ t).indicator (fun p ↦ f p.1 * f p.2) p) =
        fun p ↦ s.indicator f p.1 * t.indicator f p.2 := by
      ext p; by_cases hp1 : p.1 ∈ s <;> by_cases hp2 : p.2 ∈ t <;> simp [hp1, hp2]
    rw [hEq, lintegral_prod_mul (hf_meas.indicator hs).aemeasurable
      (hf_meas.indicator ht).aemeasurable, lintegral_indicator hs, lintegral_indicator ht,
      withDensity_apply _ hs, withDensity_apply _ ht]
  rw [twoCtxUnif2Measure, hUf, hProd]
  ext s hs
  rw [Measure.map_apply measurable_toE₂ hs, withDensity_apply _ (measurable_toE₂ hs),
    withDensity_apply _ hs, ← lintegral_indicator (measurable_toE₂ hs), ← lintegral_indicator hs]
  have hInd : (fun p : ℝ × ℝ ↦ (toE₂ ⁻¹' s).indicator (fun p ↦ f p.1 * f p.2) p) =
      fun p ↦ s.indicator (fun u ↦ ENNReal.ofReal (twoCtxDesignDensity u)) (toE₂ p) := by
    ext p
    have hnn : 0 ≤ TauCeti.Probability.uniformPDFReal (-1) 1 p.1 := by
      by_cases hp : p.1 ∈ Set.Ioc (-1 : ℝ) 1
      · rw [TauCeti.Probability.uniformPDFReal_of_mem hp]; norm_num
      · rw [TauCeti.Probability.uniformPDFReal_of_notMem hp]
    by_cases hp : toE₂ p ∈ s
    · simp only [Set.mem_preimage, hp, Set.indicator_of_mem, f, twoCtxDesignDensity_apply,
        toE₂_ofLp_zero, toE₂_ofLp_one, ENNReal.ofReal_mul hnn]
    · simp only [Set.mem_preimage, hp, not_false_eq_true, Set.indicator_of_notMem]
  rw [hInd]
  exact measurePreserving_e₂.lintegral_comp_emb e₂MeasEquiv.measurableEmbedding
    (fun u ↦ s.indicator (fun u ↦ ENNReal.ofReal (twoCtxDesignDensity u)) u)

private lemma twoCtx_hasCondDistrib :
    HasCondDistrib (fun ω ↦ (twoCtxX 0 ω, twoCtxY 0 ω))
      (fun ω ↦ twoCtxKernel.chart (twoCtxX 0 ω)) twoCtxCondKernel twoCtxMeasure := by
  have hm0 : Measurable (fun ω : ℕ → (ℝ × ℝ) × Bool × Bool ↦ ω 0) :=
    (continuous_apply 0).measurable
  have hmZ : Measurable (fun ω : ℕ → (ℝ × ℝ) × Bool × Bool ↦ toE₂ (ω 0).1) :=
    measurable_toE₂.comp (measurable_fst.comp hm0)
  have hmC : Measurable (fun ω : ℕ → (ℝ × ℝ) × Bool × Bool ↦ (ω 0).2.1) :=
    measurable_fst.comp (measurable_snd.comp hm0)
  have hmE : Measurable (fun ω : ℕ → (ℝ × ℝ) × Bool × Bool ↦ (ω 0).2.2) :=
    measurable_snd.comp (measurable_snd.comp hm0)
  have hmX : Measurable (twoCtxX 0) := hmZ.prodMk hmC
  have hmY : Measurable (twoCtxY 0) :=
    (measurable_twoCtxMeanFn_prod.comp (hmZ.prodMk hmC)).add
      ((measurable_of_finite twoCtxRadVal).comp hmE)
  refine ⟨(hmZ.prodMk (hmX.prodMk hmY)).aemeasurable, ?_⟩
  have hEval0 : twoCtxMeasure.map (fun ω ↦ ω 0) = twoCtxStepMeasure := by
    rw [twoCtxMeasure, Measure.infinitePi_map_eval]
  let g : E₂ × Bool × Bool → E₂ × (E₂ × Bool) × ℝ :=
    fun p ↦ (p.1, twoCtxFiberMap p.1 p.2)
  have hg_meas : Measurable g :=
    measurable_fst.prodMk ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_twoCtxMeanFn_prod.comp (measurable_fst.prodMk (measurable_fst.comp
        measurable_snd))).add ((measurable_of_finite twoCtxRadVal).comp
          (measurable_snd.comp measurable_snd))))
  have hMapStep :
      twoCtxMeasure.map
          (fun ω ↦ (twoCtxKernel.chart (twoCtxX 0 ω), (twoCtxX 0 ω, twoCtxY 0 ω))) =
        ((twoCtxUnif2Measure.map toE₂).prod (twoCtxBoolMeasure.prod twoCtxBoolMeasure)).map g := by
    have hComp1 :
        (fun ω : ℕ → (ℝ × ℝ) × Bool × Bool ↦
          (twoCtxKernel.chart (twoCtxX 0 ω), (twoCtxX 0 ω, twoCtxY 0 ω))) =
          (g ∘ Prod.map toE₂ id) ∘ (fun ω ↦ ω 0) := by
      funext ω
      simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq, g, twoCtxFiberMap,
        twoCtxX, twoCtxY, twoCtxKernel_chart]
    have hProdMap :
        twoCtxStepMeasure.map (Prod.map toE₂ id) =
          (twoCtxUnif2Measure.map toE₂).prod (twoCtxBoolMeasure.prod twoCtxBoolMeasure) := by
      rw [twoCtxStepMeasure, ← Measure.map_prod_map _ _ measurable_toE₂ measurable_id,
        Measure.map_id]
    rw [hComp1, ← Measure.map_map (hg_meas.comp (measurable_toE₂.prodMap measurable_id)) hm0,
      hEval0, ← Measure.map_map hg_meas (measurable_toE₂.prodMap measurable_id), hProdMap]
  have hMapChart :
      twoCtxMeasure.map (fun ω ↦ twoCtxKernel.chart (twoCtxX 0 ω)) =
        twoCtxUnif2Measure.map toE₂ := by
    have hComp : (fun ω : ℕ → (ℝ × ℝ) × Bool × Bool ↦ twoCtxKernel.chart (twoCtxX 0 ω)) =
        toE₂ ∘ Prod.fst ∘ (fun ω ↦ ω 0) := rfl
    rw [hComp, ← Measure.map_map measurable_toE₂ (measurable_fst.comp hm0),
      ← Measure.map_map measurable_fst hm0, hEval0, twoCtxStepMeasure,
      show Measure.map Prod.fst
          (twoCtxUnif2Measure.prod (twoCtxBoolMeasure.prod twoCtxBoolMeasure)) =
        (twoCtxUnif2Measure.prod (twoCtxBoolMeasure.prod twoCtxBoolMeasure)).fst from rfl,
      Measure.fst_prod]
  rw [hMapStep, hMapChart]
  ext s hs
  rw [Measure.map_apply hg_meas hs, Measure.compProd_apply hs,
    Measure.prod_apply (hg_meas hs)]
  congr 1
  ext u
  rw [twoCtxCondKernel_apply u, Measure.map_apply (measurable_twoCtxFiberMap u)
    (measurable_prodMk_left hs)]
  rfl

/-- All seven Section 5.1 assumptions (`IsDesignSmoothAt`, `IsObservationRegressionModel`,
`IsEuclideanKernelRegular`, `HasCompactSupport`, `IsContextKernelRegularAt`,
`IsContextWeightPositiveAt`, and `IsResidualMomentRegularAt`) hold jointly on the `J = 2`
two-context model at `x★ = ((0, 0), true)`. -/
theorem twoCtx_assumptions :
    IsDesignSmoothAt (p := 1) twoCtxMeasure twoCtxX twoCtxY (twoCtxX 0) (twoCtxY 0)
        twoCtxKernel twoCtxCondKernel twoCtxDesignDensity twoCtxQuery ∧
      IsObservationRegressionModel twoCtxKernel Prod.snd twoCtxMeanFn (fun _ _ ↦ 1)
        twoCtxCondKernelX twoCtxCondKernelY ∧
      IsEuclideanKernelRegular 1 twoCtxBaseKernel twoCtxBandwidth ∧
      HasCompactSupport twoCtxBaseKernel ∧
      IsContextKernelRegularAt twoCtxKernel twoCtxCondKernel twoCtxQuery ∧
      IsContextWeightPositiveAt twoCtxKernel twoCtxCondKernel twoCtxQuery ∧
      IsResidualMomentRegularAt twoCtxKernel twoCtxCondKernel twoCtxQuery := by
  have hm0 (i : ℕ) : Measurable (fun ω : ℕ → (ℝ × ℝ) × Bool × Bool ↦ ω i) :=
    (continuous_apply i).measurable
  have hmX : ∀ i, Measurable (twoCtxX i) := fun i ↦
    (measurable_toE₂.comp (measurable_fst.comp (hm0 i))).prodMk
      (measurable_fst.comp (measurable_snd.comp (hm0 i)))
  have hmY : ∀ i, Measurable (twoCtxY i) := fun i ↦
    (measurable_twoCtxMeanFn_prod.comp (hmX i)).add
      ((measurable_of_finite twoCtxRadVal).comp (measurable_snd.comp (measurable_snd.comp (hm0 i))))
  have hStepXY : Measurable (fun p : (ℝ × ℝ) × Bool × Bool ↦
      ((toE₂ p.1, p.2.1), twoCtxMeanFn p.2.1 (toE₂ p.1) + twoCtxRadVal p.2.2)) :=
    ((measurable_toE₂.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_twoCtxMeanFn_prod.comp
        ((measurable_toE₂.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))).add
        ((measurable_of_finite twoCtxRadVal).comp (measurable_snd.comp measurable_snd)))
  have hData : IsDesignSmoothAt (p := 1) twoCtxMeasure twoCtxX twoCtxY (twoCtxX 0) (twoCtxY 0)
      twoCtxKernel twoCtxCondKernel twoCtxDesignDensity twoCtxQuery :=
    { measurable_chart := measurable_fst
      measurable_X₀ := hmX 0
      measurable_Y₀ := hmY 0
      measurable_X := hmX
      measurable_Y := hmY
      iid_indep := iIndepFun_infinitePi fun _ ↦ hStepXY
      iid_ident := fun i ↦
        { aemeasurable_fst := ((hmX i).prodMk (hmY i)).aemeasurable
          aemeasurable_snd := ((hmX 0).prodMk (hmY 0)).aemeasurable
          map_eq := by
            have hMap (k : ℕ) : twoCtxMeasure.map (fun ω ↦ (twoCtxX k ω, twoCtxY k ω)) =
                twoCtxStepMeasure.map (fun p : (ℝ × ℝ) × Bool × Bool ↦
                  ((toE₂ p.1, p.2.1), twoCtxMeanFn p.2.1 (toE₂ p.1) + twoCtxRadVal p.2.2)) := by
              have hC : (fun ω ↦ (twoCtxX k ω, twoCtxY k ω)) =
                  (fun p : (ℝ × ℝ) × Bool × Bool ↦
                    ((toE₂ p.1, p.2.1),
                      twoCtxMeanFn p.2.1 (toE₂ p.1) + twoCtxRadVal p.2.2)) ∘
                    (fun ω ↦ ω k) := rfl
              rw [hC, ← Measure.map_map hStepXY (hm0 k), twoCtxMeasure, Measure.infinitePi_map_eval]
            rw [hMap i, hMap 0] }
      hasCondDistrib := twoCtx_hasCondDistrib
      fZ_nonneg := twoCtxDesignDensity_nonneg
      measurable_fZ := measurable_twoCtxDesignDensity
      hasLaw_Z := ⟨Measurable.aemeasurable (measurable_fst.comp (hmX 0)), by
        have hComp : (fun ω : ℕ → (ℝ × ℝ) × Bool × Bool ↦
            twoCtxKernel.chart (twoCtxX 0 ω)) = toE₂ ∘ Prod.fst ∘ (fun ω ↦ ω 0) := rfl
        rw [hComp, ← Measure.map_map measurable_toE₂ (measurable_fst.comp (hm0 0)),
          ← Measure.map_map measurable_fst (hm0 0), twoCtxMeasure, Measure.infinitePi_map_eval,
          twoCtxStepMeasure,
          show Measure.map Prod.fst
              (twoCtxUnif2Measure.prod (twoCtxBoolMeasure.prod twoCtxBoolMeasure)) =
            (twoCtxUnif2Measure.prod (twoCtxBoolMeasure.prod twoCtxBoolMeasure)).fst from rfl,
          Measure.fst_prod, map_toE₂_unif2Measure]⟩
      fZ_pos := by
        rw [twoCtxKernel_chart]
        simp only [twoCtxQuery, twoCtxDesignDensity_eq_quarter (by simp : |(0 : E₂).ofLp 0| < 1)
          (by simp : |(0 : E₂).ofLp 1| < 1)]
        norm_num
      exists_local_smooth := by
        refine ⟨Metric.ball (0 : E₂) (1 / 2), Metric.isOpen_ball,
          by simp [twoCtxQuery], ?_, ?_, ?_⟩
        · have hEq : Set.EqOn twoCtxDesignDensity (fun _ ↦ (1 / 4 : ℝ))
              (Metric.ball 0 (1 / 2)) := fun u hu ↦ by
            have hn : ‖u‖ < 1 / 2 := by simpa using hu
            have h0 : |u.ofLp 0| < 1 := by
              have hle : |u.ofLp 0| ≤ ‖u‖ := PiLp.norm_apply_le u 0
              linarith
            have h1 : |u.ofLp 1| < 1 := by
              have hle : |u.ofLp 1| ≤ ‖u‖ := PiLp.norm_apply_le u 1
              linarith
            exact twoCtxDesignDensity_eq_quarter h0 h1
          exact continuousOn_const.congr hEq
        · intro u _
          exact twoCtxCondKernel_integrable u
            (measurable_snd.mul (measurable_twoCtxWeight_query.comp measurable_fst))
        · have hEq : Set.EqOn (twoCtxKernel.smoothedMean twoCtxCondKernel twoCtxQuery)
              (fun u : E₂ ↦ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) u + 2 / 3)
              (Metric.ball 0 (1 / 2)) := fun u _ ↦ twoCtx_smoothedMean u
          have hSmooth : ContDiff ℝ ((1 + 1 : ℕ) : WithTop ℕ∞)
              (fun u : E₂ ↦ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) u + 2 / 3) :=
            ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.of_le le_top).add contDiff_const
          exact hSmooth.contDiffOn.congr hEq }
  have hModel : IsObservationRegressionModel twoCtxKernel Prod.snd twoCtxMeanFn (fun _ _ ↦ 1)
      twoCtxCondKernelX twoCtxCondKernelY :=
    { chart_ae_eq := fun u ↦ by
        rw [twoCtxCondKernelX_apply, ae_iff]
        have hSet :
            {x' : E₂ × Bool | ¬ twoCtxKernel.chart x' = u} = ({u}ᶜ : Set E₂) ×ˢ Set.univ := by
          ext x'
          simp [twoCtxKernel_chart]
        rw [hSet, Measure.prod_prod]
        simp [Measure.dirac_apply' _ (measurableSet_singleton u).compl]
      integrable_sq := fun x' ↦ by
        rw [twoCtxCondKernelY_apply]
        exact (integrable_map_measure (by fun_prop) (by fun_prop : Continuous fun r : ℝ ↦
          twoCtxMeanFn x'.2 x'.1 + r).measurable.aemeasurable).mpr
          (by rw [twoCtxRadMeasure]; exact (integrable_map_measure (by fun_prop)
            (measurable_of_finite _).aemeasurable).mpr Integrable.of_finite)
      cond_mean_eq := fun x' ↦ by
        rw [twoCtxKernel_chart, twoCtxCondKernelY_apply,
          integral_map (by fun_prop : Continuous fun r : ℝ ↦
            twoCtxMeanFn x'.2 x'.1 + r).measurable.aemeasurable (by fun_prop),
          twoCtxRadMeasure, integral_map (measurable_of_finite _).aemeasurable (by fun_prop),
          twoCtxBoolMeasure_integral]
        simp only [twoCtxRadVal, Bool.false_eq_true, ↓reduceIte]
        ring
      cond_var_eq := fun x' ↦ by
        rw [twoCtxKernel_chart, twoCtxCondKernelY_apply,
          integral_map (by fun_prop : Continuous fun r : ℝ ↦
            twoCtxMeanFn x'.2 x'.1 + r).measurable.aemeasurable (by fun_prop),
          twoCtxRadMeasure, integral_map (measurable_of_finite _).aemeasurable (by fun_prop),
          twoCtxBoolMeasure_integral]
        simp only [twoCtxRadVal, Bool.false_eq_true, ↓reduceIte]
        ring }
  have hCtx : IsContextKernelRegularAt twoCtxKernel twoCtxCondKernel twoCtxQuery :=
    { symm_factor := fun j c₁ c₂ ↦ by
        fin_cases j
        · simp only [twoCtxKernel]; ring_nf
        · simp only [twoCtxKernel]; by_cases h : c₁ = c₂ <;> simp [h, eq_comm]
      nonneg_factor := fun j c₁ c₂ ↦ by
        fin_cases j
        · simp only [twoCtxKernel]; positivity
        · simp only [twoCtxKernel]; split_ifs <;> norm_num
      exists_upper_bound := ⟨fun _ ↦ 1, fun j c₁ c₂ ↦ by
        fin_cases j
        · simp only [twoCtxKernel]
          exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))
        · simp only [twoCtxKernel]; split_ifs <;> norm_num⟩
      measurable_weight := measurable_twoCtxWeight_query
      locally_lipschitz := by
        refine ⟨3 / 4, by norm_num, 1, zero_lt_one, fun u _ ↦ ?_⟩
        rw [twoCtx_condWeight, twoCtx_condWeight, twoCtxKernel_chart]
        simp only [twoCtxQuery, PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, add_zero, inv_one, one_mul, sub_zero]
        have hAlg : |(1 + (u.ofLp 1) ^ 2)⁻¹ * (3 / 4 : ℝ) - 3 / 4| =
            (3 / 4 : ℝ) * ((u.ofLp 1) ^ 2 / (1 + (u.ofLp 1) ^ 2)) := by
          have hden : 0 < 1 + (u.ofLp 1) ^ 2 := by positivity
          have hSub : (1 + (u.ofLp 1) ^ 2)⁻¹ * (3 / 4 : ℝ) - 3 / 4 =
              -((3 / 4 : ℝ) * ((u.ofLp 1) ^ 2 / (1 + (u.ofLp 1) ^ 2))) := by
            field_simp [hden.ne']; ring
          rw [hSub, abs_neg, abs_of_nonneg (by positivity)]
        have hIneq : (u.ofLp 1) ^ 2 / (1 + (u.ofLp 1) ^ 2) ≤ |u.ofLp 1| := by
          have hden : 0 < 1 + (u.ofLp 1) ^ 2 := by positivity
          rw [div_le_iff₀ hden]
          have h1 : |u.ofLp 1| ^ 2 ≤ |u.ofLp 1| * (1 + (u.ofLp 1) ^ 2) := by
            have hsq := mul_nonneg (abs_nonneg (u.ofLp 1)) (sq_nonneg (|u.ofLp 1| - 1 / 2))
            nlinarith [sq_abs (u.ofLp 1)]
          simpa [sq_abs] using h1
        rw [hAlg]
        exact (mul_le_mul_of_nonneg_left hIneq (by norm_num)).trans
          (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le u 1) (by norm_num)) }
  have hPos : IsContextWeightPositiveAt twoCtxKernel twoCtxCondKernel twoCtxQuery := by
    rw [isContextWeightPositiveAt_iff_pos, twoCtx_condWeight]
    positivity
  have hVar : IsResidualMomentRegularAt twoCtxKernel twoCtxCondKernel twoCtxQuery := by
    refine ⟨⟨Set.univ, isOpen_univ, Set.mem_univ _, fun u _ ↦ ?_, 53 / 72, by norm_num,
        fun u _ ↦ ?_⟩, ?_⟩
    · exact twoCtxCondKernel_integrable u
        (((measurable_twoCtxWeight_query.comp measurable_fst).pow_const 2).mul
          ((measurable_snd.sub measurable_const).pow_const 2))
    · rw [twoCtx_residualMoment]
      have h1 : (1 + (u.ofLp 1) ^ 2)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _))
      have hsq : ((1 + (u.ofLp 1) ^ 2)⁻¹) ^ 2 ≤ 1 := by
        nlinarith [inv_nonneg.mpr (by positivity : 0 ≤ 1 + (u.ofLp 1) ^ 2)]
      exact mul_le_of_le_one_left (by norm_num) hsq
    · have hEq : twoCtxKernel.residualMoment twoCtxCondKernel twoCtxQuery =
          fun u : E₂ ↦ ((1 + (u.ofLp 1) ^ 2)⁻¹) ^ 2 * (53 / 72 : ℝ) :=
        funext twoCtx_residualMoment
      rw [hEq]
      have hCont : Continuous (fun u : E₂ ↦ ((1 + (u.ofLp 1) ^ 2)⁻¹) ^ 2 * (53 / 72 : ℝ)) :=
        (((continuous_const.add ((continuous_e₂_proj 1).pow 2)).inv₀
          (fun u ↦ ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg (u.ofLp 1))))).pow
          2).mul continuous_const
      exact hCont.continuousAt
  exact ⟨hData, hModel, twoCtx_kernel_regular.2, twoCtx_kernel_regular.1, hCtx, hPos, hVar⟩

/-- Nontriviality and Proposition 1, Proposition 2, and Corollary 1 instantiation on the
`J = 2` two-context model: non-constant `γ_{x★}`, nonzero context-smoothing bias
`m_W(0; x★) = 2/3 ≠ 1 = m_{true}(0)`, variance inflation `Φ(x★) = 106/81 > 1`, `O(‖H_n‖^2)`
linearized bias, exact `(n |det H_n|)⁻¹` asymptotic variance expansion, `L²` convergence of
`linearizedEstimator`, and in-probability consistency of `sampleEstimator` to `2 / 3`. -/
theorem twoCtx_nontriviality :
    twoCtxKernel.condWeight twoCtxCondKernel twoCtxQuery 0 = 3 / 4 ∧
      twoCtxKernel.condWeight twoCtxCondKernel twoCtxQuery (toE₂ (0, 1)) = 3 / 8 ∧
      twoCtxKernel.smoothedMean twoCtxCondKernel twoCtxQuery 0 = 2 / 3 ∧
      twoCtxMeanFn true 0 = 1 ∧
      twoCtxKernel.residualFactor twoCtxCondKernel twoCtxQuery = 106 / 81 ∧
      1 < twoCtxKernel.residualFactor twoCtxCondKernel twoCtxQuery ∧
      ((fun n ↦ (∫ ω, linearizedEstimator 1 twoCtxKernel twoCtxCondKernel
            twoCtxDesignDensity twoCtxBandwidth twoCtxX twoCtxY twoCtxQuery n ω ∂twoCtxMeasure) -
          (2 / 3 : ℝ)) =O[atTop] (fun n ↦ (bandwidthOpNorm (twoCtxBandwidth n)) ^ 2)) ∧
      ((fun n ↦ Var[linearizedEstimator 1 twoCtxKernel twoCtxCondKernel twoCtxDesignDensity
            twoCtxBandwidth twoCtxX twoCtxY twoCtxQuery n; twoCtxMeasure] -
          ((n : ℝ) * |(twoCtxBandwidth n).det|)⁻¹ *
            asympVarianceCoeff 1 twoCtxKernel twoCtxCondKernel
              twoCtxDesignDensity twoCtxQuery) =o[atTop]
        (fun n ↦ ((n : ℝ) * |(twoCtxBandwidth n).det|)⁻¹)) ∧
      Tendsto (fun n ↦ ∫ ω, (linearizedEstimator 1 twoCtxKernel twoCtxCondKernel
          twoCtxDesignDensity twoCtxBandwidth twoCtxX twoCtxY twoCtxQuery n ω - (2 / 3 : ℝ)) ^ 2
          ∂twoCtxMeasure) atTop (𝓝 0) ∧
      TendstoInMeasure twoCtxMeasure
        (sampleEstimator 1 twoCtxKernel twoCtxBandwidth twoCtxX twoCtxY twoCtxQuery) atTop
        (fun _ ↦ (2 / 3 : ℝ)) := by
  have hA := twoCtx_assumptions
  have hData := hA.1
  have hK : IsEuclideanKernelRegular 1 twoCtxKernel.baseKernel twoCtxBandwidth :=
    twoCtxKernel_baseKernel_eq.symm ▸ hA.2.2.1
  have hSupp : HasCompactSupport twoCtxKernel.baseKernel :=
    twoCtxKernel_baseKernel_eq.symm ▸ hA.2.2.2.1
  have hCtx := hA.2.2.2.2.1
  have hPos := hA.2.2.2.2.2.1
  have hRes := hA.2.2.2.2.2.2
  have hmZ :
      twoCtxKernel.smoothedMean twoCtxCondKernel twoCtxQuery (twoCtxKernel.chart twoCtxQuery) =
        2 / 3 := by
    rw [twoCtxKernel_chart, twoCtx_smoothedMean]
    simp [twoCtxQuery]
  refine ⟨?_, ?_, ?_, ?_, twoCtx_residualFactor, ?_, ?_, ?_, ?_, ?_⟩
  · rw [twoCtx_condWeight]; simp
  · rw [twoCtx_condWeight, toE₂_ofLp_one]; norm_num
  · rw [twoCtx_smoothedMean]; simp
  · simp [twoCtxMeanFn]
  · rw [twoCtx_residualFactor]; norm_num
  · simpa only [hmZ] using isBigO_bias_linearizedEstimator hData hK hCtx hSupp hRes
  · exact isLittleO_var_linearizedEstimator hData hK hCtx hSupp hRes hPos
  · simpa only [hmZ] using tendsto_mse_linearizedEstimator hData hK hCtx hSupp hRes hPos
  · simpa only [hmZ] using tendstoInMeasure_sampleEstimator hData hK hCtx hSupp hRes hPos

end Papers.arxiv_2604_25237
