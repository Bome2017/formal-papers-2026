module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Y. Zhong, "Contact Large Deviations of
   Stochastic Vector Bundles", arXiv:2609.19679 (v1), https://arxiv.org/abs/2609.19679. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Papers.arxiv_2609_19679.Defs
public import Papers.arxiv_2609_19679.PathMeasureAction
public import Papers.arxiv_2609_19679.PotentialConstruction

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Data.EReal.Operations

/-!
# Entropy Production Rate, Tilted Potential, and Eigenvalue Separation

Formalization of Section 4.3 (`\label{subsec:scgf}`, Part 1) of *Contact Large Deviations of
Stochastic Vector Bundles* (`arXiv:2609.19679v1`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- **Entropy production rate & irreversibility (`def:entropy-prod`, `rmk:degeneracy-irrev`)**:
  `posSemidef_inner_eq_zero_iff_apply_eq_zero`, `integral_entropyProdRate_mul_eq`,
  `stationaryDegeneracy_at_zero_iff`.
- **Tilted contact potential, eigenvalue separation & gauge cancellation (`def:tilted-H`,
  `prop:temporal-cancel`, `rmk:fk-link`, `rmk:general-div`, `eq:mgf`)**:
  `tiltedContactPotential_quad_eq`, `eigenvalue_separation_iff`, `coboundary_gauge_cancellation`,
  `tendsto_normalizedSCGF_of_bounded_gauge`, `mgfRank1Witness`, `eq_mgf_counterexample`.

## Source correspondence

- `CLDT-theory-2026-09-14-ver-2.4.tex` (`arXiv:2609.19679v1`),
  Section 4.3 (`\label{subsec:scgf}`):
  - `\label{def:entropy-prod}`, `\label{rmk:degeneracy-irrev}`:
    `posSemidef_inner_eq_zero_iff_apply_eq_zero`, `integral_entropyProdRate_mul_eq`,
    `stationaryDegeneracy_at_zero_iff`.
  - `\label{def:tilted-H}`, `\label{prop:temporal-cancel}`, `\label{rmk:fk-link}`,
    `\label{rmk:general-div}`: `tiltedContactPotential_quad_eq`, `eigenvalue_separation_iff`,
    `coboundary_gauge_cancellation`, `tendsto_normalizedSCGF_of_bounded_gauge`.
  - `\label{eq:mgf}` counterexamples (`Ag = 0` and `Ag ≠ 0`): `mgfRank1Witness`,
    `eq_mgf_counterexample`.

## Formalization notes

Display `\label{eq:mgf}` omits the fluctuation term `(1/2) g^T A g` and carries the opposite sign
on the contraction rate `σ`; `eq_mgf_counterexample` exhibits explicit counterexamples in both the
reversible (`Ag = 0`) and irreversible (`Ag ≠ 0`) regimes.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_19679

open MeasureTheory Filter Topology Set Real InnerProductSpace
open scoped ENNReal NNReal Matrix Interval ProbabilityTheory
open scoped ENNReal NNReal Matrix Interval ProbabilityTheory

/-! ### Entropy production rate and irreversibility -/

section EntropyProduction

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For a real positive-semidefinite matrix `A`, `⟪u, A u⟫ = 0` iff `A u = 0`. -/
theorem posSemidef_inner_eq_zero_iff_apply_eq_zero {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (u : EuclideanSpace ℝ ι) :
    ⟪u, A.toEuclideanLin u⟫_ℝ = 0 ↔ A.toEuclideanLin u = 0 := by
  refine ⟨fun hu ↦ ?_, fun h ↦ by rw [h, inner_zero_right]⟩
  by_contra hne
  let w : EuclideanSpace ℝ ι := A.toEuclideanLin u
  have hw_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  let a : ℝ := ⟪w, A.toEuclideanLin w⟫_ℝ
  have ha_nn : 0 ≤ a := posSemidef_toEuclideanLin_nonneg hA w
  have hsym : ⟪w, A.toEuclideanLin u⟫_ℝ = ⟪u, A.toEuclideanLin w⟫_ℝ := by
    rw [real_inner_comm, (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA.isHermitian) u w]
  let t : ℝ := -(‖w‖ ^ 2) / (a + 1)
  have hnonneg : 0 ≤ ⟪u + t • w, A.toEuclideanLin (u + t • w)⟫_ℝ :=
    posSemidef_toEuclideanLin_nonneg hA (u + t • w)
  have hwu : ⟪w, A.toEuclideanLin u⟫_ℝ = ‖w‖ ^ 2 := real_inner_self_eq_norm_sq w
  have hexp : ⟪u + t • w, A.toEuclideanLin (u + t • w)⟫_ℝ =
      ⟪u, A.toEuclideanLin u⟫_ℝ + 2 * t * ‖w‖ ^ 2 + t ^ 2 * a := by
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, starRingEnd_apply, star_trivial]
    rw [← hsym, hwu]; dsimp only [a]; ring
  rw [hexp, hu, zero_add] at hnonneg
  have hneg : 2 * t * ‖w‖ ^ 2 + t ^ 2 * a =
      -((‖w‖ ^ 2) ^ 2 * (a + 2) / (a + 1) ^ 2) := by
    dsimp only [t]; field_simp [show a + 1 ≠ 0 by linarith]; ring
  have hdiv : 0 < (‖w‖ ^ 2) ^ 2 * (a + 2) / (a + 1) ^ 2 := by positivity
  linarith

private lemma spatialDivergence_log_mul_smul {ρ : EuclideanSpace ℝ ι → ℝ}
    {v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hρ_diff : Differentiable ℝ ρ)
    (hρ_pos : ∀ z, 0 < ρ z) (hv_diff : Differentiable ℝ v)
    (hliouville : ∀ z, spatialDivergence (fun u ↦ ρ u • v u) z = 0)
    (y : EuclideanSpace ℝ ι) :
    spatialDivergence (fun z ↦ (Real.log (ρ z) * ρ z) • v z) y =
      contractionRate (fun _ ↦ v) 0 y * ρ y := by
  have hlog_diff : Differentiable ℝ (fun z ↦ Real.log (ρ z)) :=
    fun z ↦ (Real.hasDerivAt_log (hρ_pos z).ne').differentiableAt.comp z (hρ_diff z)
  have hdiv : ∀ (f : EuclideanSpace ℝ ι → ℝ) (w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
      (z : EuclideanSpace ℝ ι), DifferentiableAt ℝ f z → DifferentiableAt ℝ w z →
      spatialDivergence (fun u ↦ f u • w u) z =
        ⟪w z, gradient f z⟫_ℝ + f z * spatialDivergence w z := by
    intro f w z hf hw
    rw [spatialDivergence_def, spatialDivergence_def, Finset.mul_sum]
    have hsum : ∑ i : ι, (fderiv ℝ (fun u ↦ f u • w u) z (EuclideanSpace.single i 1)) i =
        ∑ i : ι, (fderiv ℝ f z (EuclideanSpace.single i 1) * w z i +
          f z * (fderiv ℝ w z (EuclideanSpace.single i 1)) i) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [(hf.hasFDerivAt.fun_smul hw.hasFDerivAt).fderiv]
        simp [smul_eq_mul, add_comm]
    rw [hsum, Finset.sum_add_distrib]
    congr 1
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← EuclideanSpace.basisFun_inner (𝕜 := ℝ) (ι := ι) (gradient f z) i,
      EuclideanSpace.basisFun_apply (𝕜 := ℝ) (ι := ι) i, real_inner_comm,
      inner_gradient_left, mul_comm]
  have h1 := hdiv (fun z ↦ Real.log (ρ z)) (fun z ↦ ρ z • v z) y (hlog_diff y)
    ((hρ_diff.smul hv_diff) y)
  have h2 := (liouville_iff_inner_grad_log_eq_contractionRate (v := fun _ ↦ v) (t := 0)
    (hρ_diff y) (hρ_pos y) (hv_diff y)).mp (hliouville y)
  have heq : (fun z ↦ Real.log (ρ z) • (ρ z • v z)) =
      fun z ↦ (Real.log (ρ z) * ρ z) • v z := funext fun z ↦ by rw [mul_smul]
  rw [← heq, h1, hliouville y, mul_zero, add_zero, real_inner_smul_left, h2, mul_comm]

/-- Under Liouville continuity and the integrability assumptions of
`integral_spatialDivergence_and_contractionRate_eq_zero`, the $\rho$-mean entropy production rate
equals $\frac{1}{2}\int \langle g, A g\rangle \rho \ge 0$, and when continuous with $\rho > 0$
it vanishes iff $A g = 0$ everywhere (`\label{def:entropy-prod}`). -/
theorem integral_entropyProdRate_mul_eq {ρ : EuclideanSpace ℝ ι → ℝ}
    {v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {A : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hρ_diff : Differentiable ℝ ρ) (hρ_pos : ∀ z, 0 < ρ z) (hv_diff : Differentiable ℝ v)
    (hliouville : ∀ z, spatialDivergence (fun u ↦ ρ u • v u) z = 0)
    (hwi : ∀ i : ι, Integrable (fun z ↦ (Real.log (ρ z) * ρ z) * v z i))
    (hdw_i : ∀ i : ι, Integrable (fun z ↦
      (fderiv ℝ (fun u ↦ (Real.log (ρ u) * ρ u) • v u) z (EuclideanSpace.single i 1)) i))
    (hA_psd : ∀ z, (A z).PosSemidef)
    (hint_quad : Integrable (fun y ↦
      ⟪logDensityGrad ρ y, (A y).toEuclideanLin (logDensityGrad ρ y)⟫_ℝ * ρ y)) :
    ∫ y : EuclideanSpace ℝ ι, entropyProdRate ρ v A y * ρ y =
        (1 / 2 : ℝ) * ∫ y : EuclideanSpace ℝ ι,
          ⟪logDensityGrad ρ y, (A y).toEuclideanLin (logDensityGrad ρ y)⟫_ℝ * ρ y ∧
      0 ≤ ∫ y : EuclideanSpace ℝ ι, entropyProdRate ρ v A y * ρ y ∧
      (Continuous (fun y ↦
          ⟪logDensityGrad ρ y, (A y).toEuclideanLin (logDensityGrad ρ y)⟫_ℝ * ρ y) →
        (∫ y : EuclideanSpace ℝ ι, entropyProdRate ρ v A y * ρ y = 0 ↔
          ∀ y, (A y).toEuclideanLin (logDensityGrad ρ y) = 0)) := by
  have hσ_int : Integrable (fun y ↦ contractionRate (fun _ ↦ v) 0 y * ρ y) := by
    have hsum : Integrable (fun y ↦
        ∑ i : ι, (fderiv ℝ (fun u ↦ (Real.log (ρ u) * ρ u) • v u) y
          (EuclideanSpace.single i 1)) i) :=
      MeasureTheory.integrable_finsetSum _ fun i _ ↦ hdw_i i
    refine hsum.congr (.of_forall fun y ↦ ?_)
    dsimp only
    rw [← spatialDivergence_def, spatialDivergence_log_mul_smul hρ_diff hρ_pos hv_diff hliouville]
  have hσ_zero : ∫ y : EuclideanSpace ℝ ι, contractionRate (fun _ ↦ v) 0 y * ρ y = 0 :=
    (integral_spatialDivergence_and_contractionRate_eq_zero (w := 0) (differentiable_const 0)
      (fun _ ↦ integrable_zero _ _ _) (fun _ ↦ by simp)).2
      hρ_diff hρ_pos hv_diff hliouville hwi hdw_i
  have hdecomp : (fun y ↦ entropyProdRate ρ v A y * ρ y) = fun y ↦
      (1 / 2 : ℝ) * (⟪logDensityGrad ρ y, (A y).toEuclideanLin (logDensityGrad ρ y)⟫_ℝ * ρ y) -
        contractionRate (fun _ ↦ v) 0 y * ρ y := funext fun y ↦ by
    rw [entropyProdRate_def, contractionRate_apply]; ring
  have hint_eq : ∫ y : EuclideanSpace ℝ ι, entropyProdRate ρ v A y * ρ y =
      (1 / 2 : ℝ) * ∫ y : EuclideanSpace ℝ ι,
        ⟪logDensityGrad ρ y, (A y).toEuclideanLin (logDensityGrad ρ y)⟫_ℝ * ρ y := by
    rw [hdecomp, integral_sub (hint_quad.const_mul (1 / 2 : ℝ)) hσ_int,
      integral_const_mul, hσ_zero, sub_zero]
  have hq_nn : ∀ y, 0 ≤ ⟪logDensityGrad ρ y, (A y).toEuclideanLin (logDensityGrad ρ y)⟫_ℝ * ρ y :=
    fun y ↦ mul_nonneg (posSemidef_toEuclideanLin_nonneg (hA_psd y) _) (hρ_pos y).le
  have hnonneg : 0 ≤ ∫ y : EuclideanSpace ℝ ι, entropyProdRate ρ v A y * ρ y := by
    rw [hint_eq]; exact mul_nonneg (by positivity) (integral_nonneg hq_nn)
  refine ⟨hint_eq, hnonneg, fun hcont ↦ ?_⟩
  rw [hint_eq, mul_eq_zero, or_iff_right (by norm_num),
    integral_eq_zero_iff_of_nonneg hq_nn hint_quad,
    show (0 : EuclideanSpace ℝ ι → ℝ) = fun _ ↦ 0 from rfl,
    Continuous.ae_eq_iff_eq (μ := volume) (hf := hcont) (hg := continuous_const), funext_iff]
  refine ⟨fun h y ↦ ?_, fun h y ↦ ?_⟩
  · have hinner := (mul_eq_zero.mp (h y)).resolve_right (hρ_pos y).ne'
    exact (posSemidef_inner_eq_zero_iff_apply_eq_zero (hA_psd y) _).mp hinner
  · rw [h y, inner_zero_right, zero_mul]

/-- At `t = 0`, `∇ H⁽⁰⁾(0, y) = γ₀ ∇ ln ρ(y)`, so first-order degeneracy `A ∇ H⁽⁰⁾ = 0`
reduces to `A g = 0` and `e(y) = -σ(y)` (`\label{rmk:degeneracy-irrev}`). -/
theorem stationaryDegeneracy_at_zero_iff (st : StandingAssumptions ι)
    (y : EuclideanSpace ℝ ι) :
    gradient (zeroOrderPotential st.γ₀ st.ρ₀ st.ρ (fun τ z ↦ st.flow 0 τ z) 0) y =
        st.γ₀ • logDensityGrad st.ρ y ∧
      (∀ B : Matrix ι ι ℝ,
        B.toEuclideanLin
          (gradient (zeroOrderPotential st.γ₀ st.ρ₀ st.ρ (fun τ z ↦ st.flow 0 τ z) 0) y) = 0 ↔
          B.toEuclideanLin (logDensityGrad st.ρ y) = 0) ∧
      (st.A 0 y).toEuclideanLin (logDensityGrad st.ρ y) = 0 ∧
      entropyProdRate st.ρ (st.v 0) (st.A 0) y = -contractionRate st.v 0 y := by
  have hfun : zeroOrderPotential st.γ₀ st.ρ₀ st.ρ (fun τ z ↦ st.flow 0 τ z) 0 =
      fun z ↦ st.γ₀ * Real.log (st.ρ z) - st.γ₀ * Real.log st.ρ₀ := funext fun z ↦ by
    rw [zeroOrderPotential_apply, st.hflow_id 0 z,
      Real.log_div (st.hρ_pos z).ne' st.hρ₀.ne']; ring
  have hlog_diff : DifferentiableAt ℝ (fun z ↦ Real.log (st.ρ z)) y :=
    (Real.hasDerivAt_log (st.hρ_pos y).ne').differentiableAt.comp y
      (st.hρ_smooth.differentiable (by simp) y)
  have hgrad : gradient (zeroOrderPotential st.γ₀ st.ρ₀ st.ρ (fun τ z ↦ st.flow 0 τ z) 0) y =
      st.γ₀ • logDensityGrad st.ρ y := by
    rw [hfun, gradient, fderiv_sub_const, (hlog_diff.hasFDerivAt.const_mul st.γ₀).fderiv,
      map_smul, logDensityGrad_apply, gradient]
  have hiff : ∀ B : Matrix ι ι ℝ,
      B.toEuclideanLin
        (gradient (zeroOrderPotential st.γ₀ st.ρ₀ st.ρ (fun τ z ↦ st.flow 0 τ z) 0) y) = 0 ↔
        B.toEuclideanLin (logDensityGrad st.ρ y) = 0 := fun B ↦ by
    rw [hgrad, map_smul, smul_eq_zero, or_iff_right st.hγ₀.ne']
  have hdeg0 : (st.A 0 y).toEuclideanLin (logDensityGrad st.ρ y) = 0 :=
    (hiff (st.A 0 y)).mp (st.hA_deg 0 y)
  have he : entropyProdRate st.ρ (st.v 0) (st.A 0) y = -contractionRate st.v 0 y := by
    rw [entropyProdRate_def, hdeg0, inner_zero_right, mul_zero, zero_sub, contractionRate_apply]
  exact ⟨hgrad, hiff, hdeg0, he⟩

end EntropyProduction

/-! ### Tilted contact potential, eigenvalue separation, gauge cancellation, and `eq:mgf` -/

section TiltedPotentialAndSeparation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- In the stationary setting, tilting `quadContactPotential` by `entropyProdRate` coincides with
`statTiltedPotential` (`\label{def:tilted-H}`). -/
theorem tiltedContactPotential_quad_eq (γ₀ ρ₀ : ℝ) (ρ : EuclideanSpace ℝ ι → ℝ)
    (v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (A : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (q t : ℝ) (y φ : EuclideanSpace ℝ ι) :
    tiltedContactPotential
        (quadContactPotential (fun _ z ↦ statZeroOrderPotential γ₀ ρ₀ ρ z)
          (fun _ z ↦ v z) (fun _ z ↦ A z))
        (entropyProdRate ρ v A) q t y φ =
      statTiltedPotential γ₀ ρ₀ ρ v A q y φ := by
  simp only [tiltedContactPotential_apply, quadContactPotential_apply, statTiltedPotential_apply]

/-- Exact eigenvalue separation for the steady ansatz `S_q(t, y) = W_q(y) - μ(q) t`
(`\label{prop:temporal-cancel}`, `\label{eq:steady-ansatz-q}`, `\label{eq:eigenvalue-eq}`,
`\label{eq:mu-limit}`). -/
theorem eigenvalue_separation_iff (γ₀ ρ₀ : ℝ) (ρ : EuclideanSpace ℝ ι → ℝ)
    (v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (A : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (q : ℝ) (W_q : EuclideanSpace ℝ ι → ℝ) (μ : ℝ → ℝ) (t : ℝ) (y : EuclideanSpace ℝ ι)
    (hW : DifferentiableAt ℝ W_q y) :
    let S_q : ℝ → EuclideanSpace ℝ ι → ℝ := fun s z ↦ W_q z - μ q * s
    (deriv (fun s ↦ S_q s y) t +
        statTiltedPotential γ₀ ρ₀ ρ v A q y (gradient (S_q t) y) = 0 ↔
        tiltedHJBOperator γ₀ ρ₀ ρ v A q W_q y = μ q) ∧
      Tendsto (fun s : ℝ ↦ -(s⁻¹ * S_q s y)) atTop (𝓝 (μ q)) := by
  intro S_q
  have hdt : deriv (fun s ↦ S_q s y) t = -μ q := by
    have hd : HasDerivAt (fun s ↦ W_q y - μ q * s) (-μ q) t := by
      simpa using (hasDerivAt_const t (W_q y)).fun_sub ((hasDerivAt_id t).const_mul (μ q))
    exact hd.deriv
  have hgrad : gradient (S_q t) y = gradient W_q y := by
    rw [gradient, gradient, (hW.hasFDerivAt.sub_const (μ q * t)).fderiv, hW.hasFDerivAt.fderiv]
  refine ⟨?_, ?_⟩
  · rw [hdt, hgrad, ← tiltedHJBOperator_apply]
    constructor <;> intro h <;> linarith
  · have hlim : Tendsto (fun s ↦ μ q - s⁻¹ * W_q y) atTop (𝓝 (μ q)) := by
      simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.mul_const (W_q y))
    refine hlim.congr' ?_
    filter_upwards [eventually_ne_atTop (0 : ℝ)] with s hs
    dsimp only [S_q]
    field_simp [hs]
    ring

/-- Uniform boundedness of the non-autonomous coboundary `H⁽⁰⁾(t, y) - H⁽⁰⁾_stat(y)` and exact
cancellation of `q`-independent shifts in `normalizedSCGF` (`\label{rmk:lnrho-coboundary}`,
`\label{rmk:general-div}`). -/
theorem coboundary_gauge_cancellation (st : StandingAssumptions ι)
    {ρ_min ρ_max : ℝ} (hmin_pos : 0 < ρ_min)
    (hmin : ∀ z, ρ_min ≤ st.ρ z) (hmax : ∀ z, st.ρ z ≤ ρ_max) :
    (∀ t y,
      |zeroOrderPotential st.γ₀ st.ρ₀ st.ρ (fun τ z ↦ st.flow 0 τ z) t y -
          statZeroOrderPotential st.γ₀ st.ρ₀ st.ρ y| ≤
        st.γ₀ * Real.log (ρ_max / ρ_min)) ∧
    (∀ (μ : ℝ → ℝ) (c q : ℝ),
      normalizedSCGF (fun r ↦ μ r + c) q = normalizedSCGF μ q) ∧
    (∀ (Z : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (t q : ℝ),
      0 < Z q t → 0 < Z 0 t →
      t⁻¹ * Real.log ((Real.exp (g t) * Z q t) / (Real.exp (g t) * Z 0 t)) =
        t⁻¹ * Real.log (Z q t / Z 0 t)) := by
  have hmax_pos : 0 < ρ_max := hmin_pos.trans_le ((hmin 0).trans (hmax 0))
  refine ⟨fun t y ↦ ?_, fun μ c q ↦ ?_, fun Z g t q _ _ ↦ ?_⟩
  · have hdiff : zeroOrderPotential st.γ₀ st.ρ₀ st.ρ (fun τ z ↦ st.flow 0 τ z) t y -
        statZeroOrderPotential st.γ₀ st.ρ₀ st.ρ y =
        st.γ₀ * Real.log (st.ρ (st.flow 0 t y) / st.ρ y) := by
      rw [zeroOrderPotential_apply, statZeroOrderPotential_apply,
        Real.log_div (st.hρ_pos _).ne' st.hρ₀.ne',
        Real.log_div (st.hρ_pos _).ne' st.hρ₀.ne',
        Real.log_div (st.hρ_pos _).ne' (st.hρ_pos _).ne']
      ring
    have hlow : -(Real.log (ρ_max / ρ_min)) ≤ Real.log (st.ρ (st.flow 0 t y) / st.ρ y) := by
      rw [← Real.log_inv, inv_div]
      refine Real.log_le_log (div_pos hmin_pos hmax_pos) ?_
      exact (div_le_div_of_nonneg_left hmin_pos.le (st.hρ_pos y) (hmax y)).trans
        (div_le_div_of_nonneg_right (hmin _) (st.hρ_pos y).le)
    have hupp : Real.log (st.ρ (st.flow 0 t y) / st.ρ y) ≤ Real.log (ρ_max / ρ_min) := by
      refine Real.log_le_log (div_pos (st.hρ_pos _) (st.hρ_pos _)) ?_
      exact (div_le_div_of_nonneg_right (hmax _) (st.hρ_pos y).le).trans
        (div_le_div_of_nonneg_left hmax_pos.le hmin_pos (hmin y))
    rw [hdiff, abs_mul, abs_of_pos st.hγ₀]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hlow, hupp⟩) st.hγ₀.le
  · simp only [normalizedSCGF_apply]; ring
  · rw [mul_div_mul_left _ _ (Real.exp_pos _).ne']

/-- Multiplicative `O(1)` gauge factors `exp(-C) Z₀ ≤ Z ≤ exp(C) Z₀` vanish in the normalized
SCGF limit as `t → ∞`. -/
theorem tendsto_normalizedSCGF_of_bounded_gauge {Z Z0 : ℝ → ℝ → ℝ} {μ : ℝ → ℝ}
    {C : ℝ} (q : ℝ)
    (hZ0_pos : ∀ᶠ t in atTop, 0 < Z0 q t ∧ 0 < Z0 0 t)
    (hbd_q : ∀ᶠ t in atTop, Real.exp (-C) * Z0 q t ≤ Z q t ∧ Z q t ≤ Real.exp C * Z0 q t)
    (hbd_0 : ∀ᶠ t in atTop, Real.exp (-C) * Z0 0 t ≤ Z 0 t ∧ Z 0 t ≤ Real.exp C * Z0 0 t)
    (hlim : Tendsto (fun t : ℝ ↦ t⁻¹ * Real.log (Z0 q t / Z0 0 t)) atTop
      (𝓝 (normalizedSCGF μ q))) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * Real.log (Z q t / Z 0 t)) atTop (𝓝 (normalizedSCGF μ q)) := by
  have herr : Tendsto (fun t : ℝ ↦
      t⁻¹ * Real.log (Z q t / Z 0 t) - t⁻¹ * Real.log (Z0 q t / Z0 0 t)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using tendsto_inv_atTop_zero.mul_const (2 * |C|))
      (.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), hZ0_pos, hbd_q, hbd_0]
      with t ht ⟨h0q, h00⟩ ⟨hqL, hqU⟩ ⟨h0L, h0U⟩
    have hZq : 0 < Z q t := lt_of_lt_of_le (mul_pos (Real.exp_pos _) h0q) hqL
    have hZ0 : 0 < Z 0 t := lt_of_lt_of_le (mul_pos (Real.exp_pos _) h00) h0L
    have hratioL : Real.exp (-(2 * C)) * (Z0 q t / Z0 0 t) ≤ Z q t / Z 0 t := by
      have hexp : Real.exp (-(2 * C)) = Real.exp (-C) / Real.exp C := by
        rw [← Real.exp_sub]; congr 1; ring
      rw [hexp, div_mul_div_comm]
      exact div_le_div₀ hZq.le hqL hZ0 h0U
    have hratioU : Z q t / Z 0 t ≤ Real.exp (2 * C) * (Z0 q t / Z0 0 t) := by
      have hexp : Real.exp (2 * C) = Real.exp C / Real.exp (-C) := by
        rw [← Real.exp_sub]; congr 1; ring
      rw [hexp, div_mul_div_comm]
      exact div_le_div₀ (by positivity) hqU (mul_pos (Real.exp_pos _) h00) h0L
    have hlogL : -(2 * C) ≤ Real.log (Z q t / Z 0 t) - Real.log (Z0 q t / Z0 0 t) := by
      have h1 := Real.log_le_log (mul_pos (Real.exp_pos _) (div_pos h0q h00)) hratioL
      rw [Real.log_mul (Real.exp_pos _).ne' (div_pos h0q h00).ne', Real.log_exp] at h1
      linarith
    have hlogU : Real.log (Z q t / Z 0 t) - Real.log (Z0 q t / Z0 0 t) ≤ 2 * C := by
      have h1 := Real.log_le_log (div_pos hZq hZ0) hratioU
      rw [Real.log_mul (Real.exp_pos _).ne' (div_pos h0q h00).ne', Real.log_exp] at h1
      linarith
    have habs : |Real.log (Z q t / Z 0 t) - Real.log (Z0 q t / Z0 0 t)| ≤ 2 * |C| := by
      rw [abs_le]
      exact ⟨by linarith [le_abs_self C], by linarith [le_abs_self C]⟩
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr ht)]
    exact mul_le_mul_of_nonneg_left habs (inv_pos.mpr ht).le
  simpa using herr.add hlim

private def witness2Vec (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![a, b]

@[simp]
private lemma witness2Vec_zero (a b : ℝ) : witness2Vec a b 0 = a := rfl

@[simp]
private lemma witness2Vec_one (a b : ℝ) : witness2Vec a b 1 = b := rfl

private abbrev proj2 (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i

private def v2CLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin 2 ↦ match i with | 0 => 0 | 1 => -proj2 1)

private lemma witness2Vec_contDiff {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f g : P → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p ↦ witness2Vec (f p) (g p)) := by
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
  fin_cases i <;> assumption

private lemma witness2Vec_v_eq (z : EuclideanSpace ℝ (Fin 2)) :
    witness2Vec 1 (-z 1) = witness2Vec 1 0 + v2CLM z := by
  ext i; fin_cases i <;> simp [witness2Vec, v2CLM, proj2]

private lemma stationaryRank1_H0_grad (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    gradient (zeroOrderPotential 1 1 (fun z ↦ Real.exp (z 0))
      (fun τ z ↦ witness2Vec (z 0 + (0 - τ)) (Real.exp (-(0 - τ)) * z 1)) t) y =
      EuclideanSpace.single 0 1 := by
  have hfun : zeroOrderPotential 1 1 (fun z ↦ Real.exp (z 0))
      (fun τ z ↦ witness2Vec (z 0 + (0 - τ)) (Real.exp (-(0 - τ)) * z 1)) t =
      fun z ↦ z 0 - t := funext fun z ↦ by simp [zeroOrderPotential_apply]; ring
  rw [hfun]
  refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr ?_)
  refine ((proj2 0).hasFDerivAt.sub_const t).congr_fderiv ?_
  ext u; simp [proj2, EuclideanSpace.inner_single_left]

/-- Genuine non-degenerate stationary `StandingAssumptions (Fin 2)` witness with rank-`1`
fluctuation tensor (`v(y) = (1, -y₁)`, `ρ(y) = exp(y₀)`, `A(y) = diag(0, exp(-2 y₀))`),
exhibiting `σ = 1`, `A g = 0`, and `e = -1`. -/
def mgfRank1Witness : StandingAssumptions (Fin 2) where
  γ₀ := 1
  hγ₀ := one_pos
  ρ₀ := 1
  hρ₀ := one_pos
  v _ y := witness2Vec 1 (-y 1)
  hv_smooth := witness2Vec_contDiff contDiff_const ((proj2 1).contDiff.comp contDiff_snd).neg
  flow s t y := witness2Vec (y 0 + (s - t)) (Real.exp (-(s - t)) * y 1)
  hflow_id t y := by ext i; fin_cases i <;> simp [witness2Vec]
  hflow_comp r s t y := by
    ext i; fin_cases i
    · change witness2Vec _ _ 0 = witness2Vec _ _ 0
      rw [witness2Vec_zero, witness2Vec_zero, witness2Vec_zero]; ring
    · change witness2Vec _ _ 1 = witness2Vec _ _ 1
      rw [witness2Vec_one, witness2Vec_one, witness2Vec_one, ← mul_assoc, ← Real.exp_add]
      congr 2; ring
  hflow_ode s t y := by
    have h0 : HasDerivAt (fun τ : ℝ ↦ y 0 + (τ - t)) 1 s := by
      simpa using (hasDerivAt_const s (y 0)).fun_add ((hasDerivAt_id s).sub_const t)
    have h1 : HasDerivAt (fun τ : ℝ ↦ Real.exp (-(τ - t)) * y 1)
        (-(Real.exp (-(s - t)) * y 1)) s := by
      have hd : HasDerivAt (fun τ : ℝ ↦ -(τ - t)) (-1) s :=
        ((hasDerivAt_id s).sub_const t).neg
      simpa [mul_comm] using (hd.exp.mul_const (y 1)).congr_deriv (by ring)
    have hpair : HasDerivAt (fun τ : ℝ ↦ ![(y 0 + (τ - t)), Real.exp (-(τ - t)) * y 1])
        ![1, -(Real.exp (-(s - t)) * y 1)] s := by
      rw [hasDerivAt_pi]; intro i; fin_cases i <;> assumption
    exact ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
      s hpair).congr_deriv rfl
  hflow_smooth := witness2Vec_contDiff
    (((proj2 0).contDiff.comp (contDiff_snd.comp contDiff_snd)).add
      (contDiff_fst.sub (contDiff_fst.comp contDiff_snd)))
    (((contDiff_fst.sub (contDiff_fst.comp contDiff_snd)).neg.exp).mul
      ((proj2 1).contDiff.comp (contDiff_snd.comp contDiff_snd)))
  ρ y := Real.exp (y 0)
  hρ_smooth := (proj2 0).contDiff.exp
  hρ_pos y := Real.exp_pos _
  hliouville _ y := by
    have hρd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (z 0))
        (Real.exp (y 0) • proj2 0) y := by
      simpa [smul_eq_mul, mul_comm] using (proj2 0).hasFDerivAt.exp
    have hvd : HasFDerivAt (fun z ↦ witness2Vec 1 (-z 1)) v2CLM y := by
      rw [show (fun z ↦ witness2Vec 1 (-z 1)) = fun z ↦ witness2Vec 1 0 + v2CLM z from
        funext witness2Vec_v_eq]
      exact ((hasFDerivAt_const (witness2Vec 1 0) y).fun_add v2CLM.hasFDerivAt).congr_fderiv
        (by simp)
    rw [spatialDivergence_def, Fin.sum_univ_two, (hρd.fun_smul hvd).fderiv]
    simp [v2CLM, proj2]
  A _ y := Matrix.diagonal ![0, Real.exp (-2 * y 0)]
  hA_smooth i j := by
    fin_cases i <;> fin_cases j <;> simp only [Matrix.diagonal_apply]
    · exact contDiff_const
    · exact contDiff_const
    · exact contDiff_const
    · exact ((contDiff_const.mul ((proj2 0).contDiff.comp contDiff_snd)).exp)
  hA_psd _ y := Matrix.PosSemidef.diagonal fun i ↦ by
    fin_cases i
    · exact le_rfl
    · exact (Real.exp_pos _).le
  rankA := 1
  hA_rank _ y := by
    rw [Matrix.rank_diagonal]
    have hcard : Fintype.card {i : Fin 2 // ![0, Real.exp (-2 * y 0)] i ≠ 0} =
        Fintype.card Unit := Fintype.card_congr
      { toFun := fun _ ↦ ()
        invFun := fun _ ↦ ⟨1, (Real.exp_pos _).ne'⟩
        left_inv := fun ⟨i, hi⟩ ↦ by
          fin_cases i
          · exact absurd rfl hi
          · rfl
        right_inv := fun _ ↦ rfl }
    simpa using hcard
  hA_deg t y := by
    rw [stationaryRank1_H0_grad t y]
    ext i; fin_cases i <;> simp [Matrix.toLpLin_apply]
  hA_transport t y := by
    let H₀ := zeroOrderPotential 1 1 (fun z ↦ Real.exp (z 0))
      (fun τ z ↦ witness2Vec (z 0 + (0 - τ)) (Real.exp (-(0 - τ)) * z 1))
    have hP : levelSetProjector H₀ t y = Matrix.diagonal ![0, 1] := by
      rw [levelSetProjector_def, stationaryRank1_H0_grad t y, PiLp.norm_single, norm_one]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have hvd : HasFDerivAt (fun z ↦ witness2Vec 1 (-z 1)) v2CLM y := by
      rw [show (fun z ↦ witness2Vec 1 (-z 1)) = fun z ↦ witness2Vec 1 0 + v2CLM z from
        funext witness2Vec_v_eq]
      exact ((hasFDerivAt_const (witness2Vec 1 0) y).fun_add v2CLM.hasFDerivAt).congr_fderiv
        (by simp)
    have hM : driftJacobian (fun _ z ↦ witness2Vec 1 (-z 1)) t y = Matrix.diagonal ![0, -1] := by
      ext i j; rw [driftJacobian_apply, hvd.fderiv]
      fin_cases i <;> fin_cases j <;> simp [v2CLM, proj2]
    have hMD : matrixMaterialDeriv (fun _ z ↦ witness2Vec 1 (-z 1))
        (fun _ z ↦ Matrix.diagonal ![0, Real.exp (-2 * z 0)]) t y =
        Matrix.diagonal ![0, -2 * Real.exp (-2 * y 0)] := by
      ext i j; rw [matrixMaterialDeriv_apply, materialDeriv_apply]
      fin_cases i <;> fin_cases j <;> simp only [Matrix.diagonal_apply, ↓reduceIte]
      · simp
      · simp
      · simp
      · change deriv (fun _ : ℝ ↦ Real.exp (-2 * y 0)) t +
            ⟪witness2Vec 1 (-y 1),
              gradient (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-2 * z 0)) y⟫_ℝ =
            -2 * Real.exp (-2 * y 0)
        have hdt : deriv (fun _ : ℝ ↦ Real.exp (-2 * y 0)) t = 0 := deriv_const t _
        have hfd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-2 * z 0))
            ((-2 * Real.exp (-2 * y 0)) • proj2 0) y := by
          refine (((proj2 0).hasFDerivAt.const_mul (-2 : ℝ)).exp).congr_fderiv ?_
          ext u; simp [smul_eq_mul]; ring
        have hgr : gradient (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-2 * z 0)) y =
            (-2 * Real.exp (-2 * y 0)) • EuclideanSpace.single 0 1 := by
          refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr (hfd.congr_fderiv ?_))
          ext u; simp [proj2, EuclideanSpace.inner_single_left]
        rw [hdt, hgr, zero_add, inner_smul_right, EuclideanSpace.inner_single_right,
          witness2Vec_zero]
        simp
    dsimp only; rw [hMD, reducedJacobian_def, rotationalCompensator_def, hP, hM]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    ring

private lemma eq_mgf_counterexample_rev :
    let st := mgfRank1Witness
    (∀ y, (st.A 0 y).toEuclideanLin (logDensityGrad st.ρ y) = 0) ∧
      (∀ t y, contractionRate st.v t y = 1) ∧
      (∀ y, entropyProdRate st.ρ (st.v 0) (st.A 0) y = -1) ∧
      (∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (γ : Ω → ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ), 0 < t → ∀ q : ℝ, q ≠ 0 →
        t⁻¹ * Real.log (∫ ω, Real.exp (q * ∫ s in (0 : ℝ)..t,
          entropyProdRate st.ρ (st.v 0) (st.A 0) (γ ω s)) ∂P) = -q ∧
        t⁻¹ * Real.log (∫ ω, Real.exp (q * ∫ s in (0 : ℝ)..t,
          contractionRate st.v s (γ ω s)) ∂P) = q ∧ -q ≠ q) := by
  intro st
  have hσ : ∀ t y, contractionRate st.v t y = 1 := fun t y ↦ by
    have hvd : HasFDerivAt (st.v t) v2CLM y := by
      rw [show st.v t = fun z ↦ witness2Vec 1 0 + v2CLM z from funext witness2Vec_v_eq]
      exact ((hasFDerivAt_const (witness2Vec 1 0) y).fun_add v2CLM.hasFDerivAt).congr_fderiv
        (by simp)
    rw [contractionRate_apply, spatialDivergence_def, Fin.sum_univ_two, hvd.fderiv]
    simp [v2CLM, proj2]
  have he : ∀ y, entropyProdRate st.ρ (st.v 0) (st.A 0) y = -1 := fun y ↦ by
    rw [(stationaryDegeneracy_at_zero_iff st y).2.2.2, hσ 0 y]
  refine ⟨fun y ↦ (stationaryDegeneracy_at_zero_iff st y).2.2.1, hσ, he,
    fun Ω _ P _ γ t ht q hq ↦ ?_⟩
  have he_int : ∀ ω, ∫ s in (0 : ℝ)..t, entropyProdRate st.ρ (st.v 0) (st.A 0) (γ ω s) =
      -t := fun ω ↦ by simp_rw [he]; simp
  have hσ_int : ∀ ω, ∫ s in (0 : ℝ)..t, contractionRate st.v s (γ ω s) = t := fun ω ↦ by
    simp_rw [hσ]; simp
  simp_rw [he_int, hσ_int, integral_const, probReal_univ, one_smul, Real.log_exp]
  refine ⟨?_, ?_, fun h ↦ hq (by linarith)⟩
  · field_simp [ht.ne']
  · field_simp [ht.ne']

private lemma eq_mgf_counterexample_irrev :
    let ρ₁ : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ Real.exp (-(y 0) ^ 2 / 2)
    let v₁ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let A₁ : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let μ₁ : Measure (EuclideanSpace ℝ (Fin 1)) :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac (-e₀) + (1 / 2 : ℝ≥0∞) • Measure.dirac e₀
    let μG : Measure (EuclideanSpace ℝ (Fin 1)) :=
      (ProbabilityTheory.gaussianReal 0 1).map (fun x : ℝ ↦ EuclideanSpace.single (0 : Fin 1) x)
    IsProbabilityMeasure μ₁ ∧ IsProbabilityMeasure μG ∧
      (∀ y, 0 < ρ₁ y) ∧
      (∀ y, spatialDivergence (fun z ↦ ρ₁ z • v₁ z) y = 0) ∧
      (∀ y, y ≠ 0 → (A₁ y).toEuclideanLin (logDensityGrad ρ₁ y) ≠ 0) ∧
      (∀ y, contractionRate (fun _ ↦ v₁) 0 y = 0) ∧
      (∀ y, entropyProdRate ρ₁ v₁ A₁ y = (1 / 2 : ℝ) * (y 0) ^ 2) ∧
      (∀ t : ℝ, 0 < t → ∀ q : ℝ, 0 < q →
        t⁻¹ * Real.log (∫ y, Real.exp (q * ∫ _ in (0 : ℝ)..t,
          contractionRate (fun _ ↦ v₁) 0 y) ∂μ₁) = 0 ∧
        t⁻¹ * Real.log (∫ y, Real.exp (q * ∫ _ in (0 : ℝ)..t,
          entropyProdRate ρ₁ v₁ A₁ y) ∂μ₁) = q / 2 ∧ 0 < q / 2 ∧
        0 < ((t⁻¹ : ℝ) : EReal) * ENNReal.log (∫⁻ y, ENNReal.ofReal (Real.exp
          (q * ∫ _ in (0 : ℝ)..t, entropyProdRate ρ₁ v₁ A₁ y)) ∂μG)) := by
  let ρ₁ : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ Real.exp (-(y 0) ^ 2 / 2)
  let v₁ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let A₁ : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let μ₁ : Measure (EuclideanSpace ℝ (Fin 1)) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac (-e₀) + (1 / 2 : ℝ≥0∞) • Measure.dirac e₀
  let μG : Measure (EuclideanSpace ℝ (Fin 1)) :=
    (ProbabilityTheory.gaussianReal 0 1).map (fun x : ℝ ↦ EuclideanSpace.single (0 : Fin 1) x)
  have hP1 : IsProbabilityMeasure μ₁ := ⟨by simp [μ₁, one_div, ENNReal.inv_two_add_inv_two]⟩
  have hsingle_cont : Continuous (fun x : ℝ ↦ EuclideanSpace.single (0 : Fin 1) x) := by
    have heq : (fun x : ℝ ↦ EuclideanSpace.single (0 : Fin 1) x) =
        fun x : ℝ ↦ x • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      ext x i; simp [PiLp.single_apply]
    rw [heq]; exact continuous_id.smul continuous_const
  have hPG : IsProbabilityMeasure μG :=
    (Measure.isProbabilityMeasure_map_iff hsingle_cont.measurable.aemeasurable).2 inferInstance
  have hlog : ∀ y, logDensityGrad ρ₁ y = -y := fun y ↦ by
    have hf : (fun z : EuclideanSpace ℝ (Fin 1) ↦ Real.log (ρ₁ z)) =
        fun z ↦ -(1 / 2 : ℝ) * (z 0) ^ 2 := funext fun z ↦ by
      simp only [ρ₁, Real.log_exp]; ring
    rw [logDensityGrad_apply, hf]
    refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr ?_)
    have hfd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ -(1 / 2 : ℝ) * (z 0) ^ 2)
        ((-y 0) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0)) y := by
      have hsq := (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).hasFDerivAt (x := y)).pow
        2).const_mul (-(1 / 2 : ℝ))
      refine hsq.congr_fderiv ?_
      ext u; simp [smul_eq_mul]; ring
    refine hfd.congr_fderiv ?_
    ext u; simp [PiLp.inner_apply]; ring
  have hdiv0 : ∀ y, spatialDivergence v₁ y = 0 := fun y ↦ by simp [spatialDivergence_def, v₁]
  have hσ0 : ∀ y, contractionRate (fun _ ↦ v₁) 0 y = 0 := fun y ↦ by
    simp [contractionRate_apply, hdiv0 y]
  have he1 : ∀ y, entropyProdRate ρ₁ v₁ A₁ y = (1 / 2 : ℝ) * (y 0) ^ 2 := fun y ↦ by
    rw [entropyProdRate_def, hdiv0 y, neg_zero, sub_zero, hlog y]
    simp only [A₁, Matrix.toLpLin_one, LinearMap.id_apply, inner_neg_left, inner_neg_right,
      neg_neg, real_inner_self_eq_norm_sq, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one,
      Real.norm_eq_abs, sq_abs]
  refine ⟨hP1, hPG, fun y ↦ Real.exp_pos _, fun y ↦ by simp [spatialDivergence_def],
    fun y hy ↦ ?_, hσ0, he1, fun t ht q hq ↦ ?_⟩
  · rw [hlog y]; simp only [Matrix.toLpLin_one, LinearMap.id_apply, neg_ne_zero]; exact hy
  · have hσ_zero : t⁻¹ * Real.log (∫ y, Real.exp (q * ∫ _ in (0 : ℝ)..t,
        contractionRate (fun _ ↦ v₁) 0 y) ∂μ₁) = 0 := by
      simp_rw [hσ0]; simp
    have he_val : t⁻¹ * Real.log (∫ y, Real.exp (q * ∫ _ in (0 : ℝ)..t,
        entropyProdRate ρ₁ v₁ A₁ y) ∂μ₁) = q / 2 := by
      have hint_eq : (fun y ↦ Real.exp (q * ∫ _ in (0 : ℝ)..t, entropyProdRate ρ₁ v₁ A₁ y)) =
          fun y ↦ Real.exp (q * t * ((1 / 2 : ℝ) * (y 0) ^ 2)) := funext fun y ↦ by
        simp_rw [he1]; rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring_nf
      rw [hint_eq, integral_add_measure
          ((integrable_dirac' (by fun_prop) (by simp)).smul_measure (by norm_num))
          ((integrable_dirac' (by fun_prop) (by simp)).smul_measure (by norm_num)),
        integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
      have he0_neg : (-e₀) 0 = -1 := by simp [e₀]
      have he0_pos : e₀ 0 = 1 := by simp [e₀]
      rw [he0_neg, he0_pos]
      norm_num [ENNReal.toReal_div, ENNReal.toReal_ofNat]
      rw [show (1 / 2 : ℝ) * Real.exp (q * t * (1 / 2)) +
          (1 / 2 : ℝ) * Real.exp (q * t * (1 / 2)) = Real.exp (q * t * (1 / 2)) by ring,
        Real.log_exp]
      field_simp [ht.ne']
    have hG_pos : 0 < ((t⁻¹ : ℝ) : EReal) * ENNReal.log (∫⁻ y, ENNReal.ofReal (Real.exp
        (q * ∫ _ in (0 : ℝ)..t, entropyProdRate ρ₁ v₁ A₁ y)) ∂μG) := by
      have hint_eq : (fun y ↦ ENNReal.ofReal (Real.exp (q * ∫ _ in (0 : ℝ)..t,
          entropyProdRate ρ₁ v₁ A₁ y))) =
          fun y ↦ ENNReal.ofReal (Real.exp (q * t * ((1 / 2 : ℝ) * (y 0) ^ 2))) :=
        funext fun y ↦ by
          simp_rw [he1]; rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring_nf
      rw [hint_eq]
      let S : Set (EuclideanSpace ℝ (Fin 1)) := {y | 1 < y 0}
      have hS_meas : MeasurableSet S :=
        measurableSet_lt measurable_const
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).continuous.measurable
      have hS_pos : 0 < μG S := by
        rw [Measure.map_apply hsingle_cont.measurable hS_meas]
        have hpre : (fun x : ℝ ↦ EuclideanSpace.single (0 : Fin 1) x) ⁻¹' S = Set.Ioi 1 := by
          ext x; simp [S]
        rw [hpre, ProbabilityTheory.gaussianReal_apply 0 one_ne_zero,
          MeasureTheory.setLIntegral_pos_iff (ProbabilityTheory.measurable_gaussianPDF 0 1)]
        have hsupp : Function.support (ProbabilityTheory.gaussianPDF 0 1) = Set.univ := by
          ext x; simp
        rw [hsupp, Set.univ_inter]
        exact isOpen_Ioi.measure_pos volume ⟨2, by norm_num⟩
      have hgt : 1 < ∫⁻ y, ENNReal.ofReal (Real.exp (q * t * ((1 / 2 : ℝ) * (y 0) ^ 2)))
          ∂μG := by
        have hge1 : ∀ y : EuclideanSpace ℝ (Fin 1),
            1 ≤ ENNReal.ofReal (Real.exp (q * t * ((1 / 2 : ℝ) * (y 0) ^ 2))) :=
          fun y ↦ ENNReal.one_le_ofReal.mpr (Real.one_le_exp
            (mul_nonneg (mul_nonneg hq.le ht.le) (mul_nonneg (by norm_num) (sq_nonneg (y 0)))))
        have hgeS : ∀ y : EuclideanSpace ℝ (Fin 1), y ∈ S → ENNReal.ofReal (Real.exp (q * t / 2)) ≤
            ENNReal.ofReal (Real.exp (q * t * ((1 / 2 : ℝ) * (y 0) ^ 2))) := fun y hy ↦ by
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
          have hy1 : 1 ≤ (y 0) ^ 2 := by nlinarith [show (1 : ℝ) < y 0 from hy]
          nlinarith [mul_pos hq ht]
        have hsplit := MeasureTheory.lintegral_add_compl
          (fun y : EuclideanSpace ℝ (Fin 1) ↦
            ENNReal.ofReal (Real.exp (q * t * ((1 / 2 : ℝ) * (y 0) ^ 2))))
          hS_meas (μ := μG)
        have h1 : ENNReal.ofReal (Real.exp (q * t / 2)) * μG S ≤
            ∫⁻ y in S, ENNReal.ofReal (Real.exp (q * t * ((1 / 2 : ℝ) * (y 0) ^ 2))) ∂μG := by
          simpa using setLIntegral_mono' hS_meas hgeS
        have h2 : μG Sᶜ ≤
            ∫⁻ y in Sᶜ, ENNReal.ofReal (Real.exp (q * t * ((1 / 2 : ℝ) * (y 0) ^ 2))) ∂μG := by
          simpa using setLIntegral_mono' hS_meas.compl fun (y : EuclideanSpace ℝ (Fin 1)) _ ↦ hge1 y
        have hsum_le : μG S + μG Sᶜ <
            ENNReal.ofReal (Real.exp (q * t / 2)) * μG S + μG Sᶜ := by
          have hlt1 : (1 : ℝ≥0∞) < ENNReal.ofReal (Real.exp (q * t / 2)) :=
            ENNReal.one_lt_ofReal.mpr (Real.one_lt_exp_iff.mpr (by positivity))
          have hstrict : μG S < ENNReal.ofReal (Real.exp (q * t / 2)) * μG S := by
            simpa [one_mul, mul_comm (μG S) _] using
              ENNReal.mul_lt_mul_right hS_pos.ne' (measure_ne_top μG S) hlt1
          exact ENNReal.add_lt_add_right (measure_ne_top μG Sᶜ) hstrict
        have htot : μG S + μG Sᶜ = 1 := by
          rw [measure_add_measure_compl hS_meas, hPG.measure_univ]
        rw [htot] at hsum_le
        exact hsum_le.trans_le ((add_le_add h1 h2).trans_eq hsplit)
      exact EReal.mul_pos (EReal.coe_pos.mpr (inv_pos.mpr ht))
        (ENNReal.zero_lt_log_iff.mpr hgt)
    exact ⟨hσ_zero, he_val, half_pos hq, hG_pos⟩

/-- Counterexamples to display `\label{eq:mgf}` in both regimes:
(a) the reversible (`Ag = 0`) witness `mgfRank1Witness` satisfies `σ = 1` and `e = -1`,
so the `e`-SCGF equals `-q` while the `σ`-SCGF equals `+q` (`-q ≠ q` for `q ≠ 0`);
(b) the irreversible (`Ag ≠ 0`) system `(v = 0, A = 1, ρ(y) = exp(-y₀²/2))` on `ℝ¹` satisfies
`∇·(ρ v) = 0` and `σ = 0`, while `e(y) = (1/2) y₀² > 0` for `y ≠ 0`, so the `σ`-MGF vanishes
identically whereas the `e`-MGF is strictly positive for `q > 0`. -/
theorem eq_mgf_counterexample :
    (let st := mgfRank1Witness
    (∀ y, (st.A 0 y).toEuclideanLin (logDensityGrad st.ρ y) = 0) ∧
      (∀ t y, contractionRate st.v t y = 1) ∧
      (∀ y, entropyProdRate st.ρ (st.v 0) (st.A 0) y = -1) ∧
      (∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (γ : Ω → ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ), 0 < t → ∀ q : ℝ, q ≠ 0 →
        t⁻¹ * Real.log (∫ ω, Real.exp (q * ∫ s in (0 : ℝ)..t,
          entropyProdRate st.ρ (st.v 0) (st.A 0) (γ ω s)) ∂P) = -q ∧
        t⁻¹ * Real.log (∫ ω, Real.exp (q * ∫ s in (0 : ℝ)..t,
          contractionRate st.v s (γ ω s)) ∂P) = q ∧ -q ≠ q)) ∧
    (let ρ₁ : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ Real.exp (-(y 0) ^ 2 / 2)
    let v₁ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let A₁ : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let μ₁ : Measure (EuclideanSpace ℝ (Fin 1)) :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac (-e₀) + (1 / 2 : ℝ≥0∞) • Measure.dirac e₀
    let μG : Measure (EuclideanSpace ℝ (Fin 1)) :=
      (ProbabilityTheory.gaussianReal 0 1).map (fun x : ℝ ↦ EuclideanSpace.single (0 : Fin 1) x)
    IsProbabilityMeasure μ₁ ∧ IsProbabilityMeasure μG ∧
      (∀ y, 0 < ρ₁ y) ∧
      (∀ y, spatialDivergence (fun z ↦ ρ₁ z • v₁ z) y = 0) ∧
      (∀ y, y ≠ 0 → (A₁ y).toEuclideanLin (logDensityGrad ρ₁ y) ≠ 0) ∧
      (∀ y, contractionRate (fun _ ↦ v₁) 0 y = 0) ∧
      (∀ y, entropyProdRate ρ₁ v₁ A₁ y = (1 / 2 : ℝ) * (y 0) ^ 2) ∧
      (∀ t : ℝ, 0 < t → ∀ q : ℝ, 0 < q →
        t⁻¹ * Real.log (∫ y, Real.exp (q * ∫ _ in (0 : ℝ)..t,
          contractionRate (fun _ ↦ v₁) 0 y) ∂μ₁) = 0 ∧
        t⁻¹ * Real.log (∫ y, Real.exp (q * ∫ _ in (0 : ℝ)..t,
          entropyProdRate ρ₁ v₁ A₁ y) ∂μ₁) = q / 2 ∧ 0 < q / 2 ∧
        0 < ((t⁻¹ : ℝ) : EReal) * ENNReal.log (∫⁻ y, ENNReal.ofReal (Real.exp
          (q * ∫ _ in (0 : ℝ)..t, entropyProdRate ρ₁ v₁ A₁ y)) ∂μG))) :=
  ⟨eq_mgf_counterexample_rev, eq_mgf_counterexample_irrev⟩

end TiltedPotentialAndSeparation

end Papers.arxiv_2609_19679
end
