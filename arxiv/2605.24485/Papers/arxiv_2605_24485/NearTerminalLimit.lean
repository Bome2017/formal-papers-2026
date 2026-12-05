/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qin Li, Sixu Li, Eitan Tadmor, Emmanuel
   Trélat, "Optimal drift optimizer for non-convex optimization", arXiv:2605.24485,
   https://arxiv.org/abs/2605.24485v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_24485.NearTerminalConv

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.PDE.HeatKernel.Derivatives
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation

/-!
# Near-Terminal Asymptotic Regime (`Proposition \ref{terminal_limit}`)

Formalization of Section 3.1 (`Proposition \ref{terminal_limit}`) from Qin Li, Sixu Li,
Eitan Tadmor, and Emmanuel Trélat, *Optimal drift optimizer for non-convex optimization*
(`arXiv:2605.24485`).

## Main declarations

Inside `namespace Papers.arxiv_2605_24485`:

* `contDiff_gibbsDensity`, `integrable_fderiv_gibbsDensity`,
  `integrable_fderiv_fderiv_gibbsDensity`: `C^2` regularity and `L^1` integrability of the
  terminal Gibbs density `π_λ` and its first two Fréchet derivatives.
* `tendsto_hLambda_locally_uniform`, `tendsto_hLambdaClosed_locally_uniform`,
  `tendsto_fderiv_hLambda_locally_uniform`, `tendsto_fderiv_fderiv_hLambda_locally_uniform`:
  locally uniform `C^2` convergence `h_λ(t, ·) = G_{T-t} * π_λ → π_λ` as `t ↑ T`.
* `tendsto_valueFun_locally_uniform`, `tendsto_valueFunClosed_locally_uniform`,
  `tendsto_optimalDrift_locally_uniform`, `tendsto_barycenter_locally_uniform`:
  locally uniform convergence of `V_λ`, `u_λ^*`, and `a_λ` as `t ↑ T`
  (`Prop \ref{terminal_limit}`).

## Source correspondence

Read against `LLTT_optimal_optimizer.tex` (`arXiv:2605.24485`):
* Proposition `\ref{terminal_limit}` (`lines 772–801`):
  `tendsto_valueFun_locally_uniform`, `tendsto_valueFunClosed_locally_uniform`,
  `tendsto_optimalDrift_locally_uniform`, `tendsto_barycenter_locally_uniform`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_24485

open Filter InnerProductSpace Laplacian MeasureTheory Metric Real Set Topology
open scoped Convolution ENNReal InnerProductSpace Matrix NNReal ProbabilityTheory
open scoped RealInnerProductSpace

/-! ### 2. `C^2` Regularity, Integrability, and Locally Uniform Convergence of `h_λ(t, ·)` -/

section HeatConvergence

variable {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}

/-- The terminal Gibbs density `π_λ` is `C^2` on `ℝ^d` under `BasicAssumptions f`. -/
theorem contDiff_gibbsDensity (hf : BasicAssumptions f) (T β lam : ℝ) :
    ContDiff ℝ 2 (gibbsDensity f T β lam) := by
  have hfun : gibbsDensity f T β lam = fun z ↦
      Real.exp (-invTemp T β lam * f z) / partitionFunc f T β lam :=
    funext (gibbsDensity_def f T β lam)
  rw [hfun]
  exact ((Real.contDiff_exp.of_le le_top).comp (contDiff_const.mul hf.contDiff)).div_const _

/-- Fréchet derivative formula `D π_λ(z) = (-α π_λ(z)) • Df(z)`. -/
theorem fderiv_gibbsDensity_eq (hf : BasicAssumptions f) (T β lam : ℝ) :
    fderiv ℝ (gibbsDensity f T β lam) =
      fun z ↦ (-invTemp T β lam * gibbsDensity f T β lam z) • fderiv ℝ f z := by
  ext z v
  have hfun : gibbsDensity f T β lam =
      (Real.exp ∘ fun w ↦ -invTemp T β lam * f w) * fun _ ↦ (partitionFunc f T β lam)⁻¹ :=
    funext fun w ↦ by simp [gibbsDensity_def, div_eq_mul_inv]
  have hf_diff : HasFDerivAt f (fderiv ℝ f z) z :=
    (hf.contDiff.differentiable (by norm_num) z).hasFDerivAt
  have hexp := (Real.hasDerivAt_exp (-invTemp T β lam * f z)).comp_hasFDerivAt z
    (hf_diff.const_mul (-invTemp T β lam))
  rw [hfun]
  change (fderiv ℝ (fun y ↦ (Real.exp ∘ fun w ↦ -invTemp T β lam * f w) y *
    (partitionFunc f T β lam)⁻¹) z) v = _
  rw [(hexp.mul_const (partitionFunc f T β lam)⁻¹).fderiv]
  simp only [Pi.mul_apply, Function.comp_apply, smul_apply, smul_eq_mul]
  ring

/-- Gradient formula `∇π_λ(x) = (-α π_λ(x)) • ∇f(x)`. -/
private lemma gradient_gibbsDensity_apply (hf : BasicAssumptions f)
    (T β lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gradient (gibbsDensity f T β lam) x =
      (-invTemp T β lam * gibbsDensity f T β lam x) • gradient f x := by
  refine (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).injective ?_
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, inner_gradient_left, inner_smul_left,
    conj_trivial, fderiv_gibbsDensity_eq hf, smul_apply, smul_eq_mul]

/-- Convolution representation `h_λ(t, ·) = K_{β(T - t)} ⋆ π_λ`. -/
theorem hLambda_eq_convolution (f : EuclideanSpace ℝ (Fin d) → ℝ) (T β lam t : ℝ) :
    hLambda f T β lam t = TauCeti.heatKernel (β * (T - t)) ⋆ gibbsDensity f T β lam :=
  funext fun z ↦ by
    rw [hLambda_def]
    congr 1

/-- Global uniform bound `‖π_λ(y)‖ ≤ exp(-α minVal f) / Z_λ`. -/
theorem gibbsDensity_norm_le (hf : BasicAssumptions f) {T β lam : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam) (y : EuclideanSpace ℝ (Fin d)) :
    ‖gibbsDensity f T β lam y‖ ≤
      Real.exp (-invTemp T β lam * minVal f) / partitionFunc f T β lam := by
  rw [Real.norm_of_nonneg (gibbsDensity_pos hf hT hβ hlam y).le]
  exact gibbsDensity_le hf hT hβ hlam y

/-- Extending locally uniform convergence on `𝓝[<] T` to `𝓝[≤] T` when the terminal value
matches. -/
private lemma tendstoUniformlyOn_closed_of_Iio
    {F F₀ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {T : ℝ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hlt : TendstoUniformlyOn F g (𝓝[<] T) K)
    (heq_lt : ∀ {t : ℝ}, t < T → ∀ x ∈ K, F₀ t x = F t x)
    (heq_T : ∀ x ∈ K, F₀ T x = g x) :
    TendstoUniformlyOn F₀ g (𝓝[≤] T) K := by
  have hlt' := Metric.tendstoUniformlyOn_iff.1 hlt
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hU := eventually_nhdsWithin_iff.1 (hlt' ε hε)
  rw [eventually_nhdsWithin_iff]
  filter_upwards [hU] with t htU (ht_le : t ≤ T) x hx
  rcases lt_or_eq_of_le ht_le with ht_lt | rfl
  · rw [heq_lt ht_lt x hx]
    exact htU ht_lt x hx
  · rw [heq_T x hx, dist_self]
    exact hε

/-- The first Fréchet derivative `fderiv ℝ π_λ` is Lebesgue integrable on `ℝ^d`. -/
theorem integrable_fderiv_gibbsDensity (hf : BasicAssumptions f) {T β lam : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam) :
    Integrable (fderiv ℝ (gibbsDensity f T β lam)) := by
  have hα : 0 < invTemp T β lam := invTemp_pos hT hβ hlam
  have hcont : Continuous (fderiv ℝ (gibbsDensity f T β lam)) :=
    ((contDiff_gibbsDensity hf T β lam).fderiv_right (m := 1) (by norm_num)).continuous
  refine ((hf.integrable_fderiv_mul_exp hα).const_mul
    (invTemp T β lam / partitionFunc f T β lam)).mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun y ↦ ?_)
  rw [fderiv_gibbsDensity_eq hf, norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hα,
    abs_of_pos (gibbsDensity_pos hf hT hβ hlam y), gibbsDensity_def]
  have heq : invTemp T β lam * (Real.exp (-invTemp T β lam * f y) / partitionFunc f T β lam) *
      ‖fderiv ℝ f y‖ =
      invTemp T β lam / partitionFunc f T β lam *
        (‖fderiv ℝ f y‖ * Real.exp (-invTemp T β lam * f y)) := by ring
  exact heq.le

/-- The second Fréchet derivative `fderiv ℝ (fderiv ℝ π_λ)` is Lebesgue integrable on `ℝ^d`. -/
theorem integrable_fderiv_fderiv_gibbsDensity (hf : BasicAssumptions f) {T β lam : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam) :
    Integrable (fderiv ℝ (fderiv ℝ (gibbsDensity f T β lam))) := by
  have hα : 0 < invTemp T β lam := invTemp_pos hT hβ hlam
  have hcd := contDiff_gibbsDensity hf T β lam
  have h1_cd : ContDiff ℝ 1 (fderiv ℝ (gibbsDensity f T β lam)) :=
    hcd.fderiv_right (m := 1) le_rfl
  have hcont : Continuous (fderiv ℝ (fderiv ℝ (gibbsDensity f T β lam))) :=
    (h1_cd.fderiv_right (m := 0) le_rfl).continuous
  have hdom : Integrable fun y ↦
      (invTemp T β lam ^ 2 / partitionFunc f T β lam) *
          (‖fderiv ℝ f y‖ ^ 2 * Real.exp (-invTemp T β lam * f y)) +
        (invTemp T β lam / partitionFunc f T β lam) *
          (‖fderiv ℝ (fderiv ℝ f) y‖ * Real.exp (-invTemp T β lam * f y)) :=
    ((integrable_sq_fderiv_mul_exp hf hα).const_mul _).add
      ((hf.integrable_hess_mul_exp (invTemp T β lam) hα).const_mul _)
  refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  have hπ_cd1 : ContDiff ℝ 1 (gibbsDensity f T β lam) := hcd.of_le (by norm_num)
  have hf_cd1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.contDiff.fderiv_right (m := 1) le_rfl
  have hfd2 : fderiv ℝ (fderiv ℝ (gibbsDensity f T β lam)) y =
      (-invTemp T β lam * gibbsDensity f T β lam y) • fderiv ℝ (fderiv ℝ f) y +
        ((-invTemp T β lam) • fderiv ℝ (gibbsDensity f T β lam) y).smulRight (fderiv ℝ f y) := by
    conv_lhs => rw [fderiv_gibbsDensity_eq hf]
    exact (((hπ_cd1.differentiable one_ne_zero y).hasFDerivAt.const_mul
      (-invTemp T β lam)).smul (hf_cd1.differentiable one_ne_zero y).hasFDerivAt).fderiv
  rw [hfd2, add_comm]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · have hsmul_r :
        ‖((-invTemp T β lam) • fderiv ℝ (gibbsDensity f T β lam) y).smulRight (fderiv ℝ f y)‖ ≤
        ‖(-invTemp T β lam) • fderiv ℝ (gibbsDensity f T β lam) y‖ * ‖fderiv ℝ f y‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
      rw [ContinuousLinearMap.smulRight_apply, norm_smul]
      calc ‖(-invTemp T β lam • fderiv ℝ (gibbsDensity f T β lam) y) w‖ * ‖fderiv ℝ f y‖
          ≤ (‖-invTemp T β lam • fderiv ℝ (gibbsDensity f T β lam) y‖ * ‖w‖) *
              ‖fderiv ℝ f y‖ := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ w
        _ = ‖-invTemp T β lam • fderiv ℝ (gibbsDensity f T β lam) y‖ * ‖fderiv ℝ f y‖ * ‖w‖ := by
            ring
    refine hsmul_r.trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hα, fderiv_gibbsDensity_eq hf, norm_smul,
      Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hα,
      abs_of_pos (gibbsDensity_pos hf hT hβ hlam y), gibbsDensity_def]
    have heq : invTemp T β lam * (invTemp T β lam *
        (Real.exp (-invTemp T β lam * f y) / partitionFunc f T β lam) * ‖fderiv ℝ f y‖) *
        ‖fderiv ℝ f y‖ =
        invTemp T β lam ^ 2 / partitionFunc f T β lam *
          (‖fderiv ℝ f y‖ ^ 2 * Real.exp (-invTemp T β lam * f y)) := by ring
    exact heq.le
  · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hα,
      abs_of_pos (gibbsDensity_pos hf hT hβ hlam y), gibbsDensity_def]
    have heq : invTemp T β lam * (Real.exp (-invTemp T β lam * f y) / partitionFunc f T β lam) *
        ‖fderiv ℝ (fderiv ℝ f) y‖ =
        invTemp T β lam / partitionFunc f T β lam *
          (‖fderiv ℝ (fderiv ℝ f) y‖ * Real.exp (-invTemp T β lam * f y)) := by ring
    exact heq.le

/-- Locally uniform convergence `h_λ(t, ·) → π_λ` as `t ↑ T`. -/
theorem tendsto_hLambda_locally_uniform (hf : BasicAssumptions f) {T β lam : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam)
    (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsCompact K) :
    TendstoUniformlyOn (fun t x ↦ hLambda f T β lam t x) (gibbsDensity f T β lam) (𝓝[<] T) K := by
  have hconv := tendstoUniformlyOn_heatKernel_convolution_of_integrable
    (contDiff_gibbsDensity hf T β lam).continuous (integrable_gibbsDensity hf hT hβ hlam) K hK
  refine (tendstoUniformlyOn_comp_filter hconv (tendsto_mul_sub_nhdsGT_zero hβ)).congr
    (eventually_mem_nhdsWithin.mono fun t _ x _ ↦ ?_)
  rw [hLambda_eq_convolution]

/-- Locally uniform convergence `hLambdaClosed f T β lam t → π_λ` as `t → T` from `(-∞, T]`. -/
theorem tendsto_hLambdaClosed_locally_uniform (hf : BasicAssumptions f) {T β lam : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam)
    (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsCompact K) :
    TendstoUniformlyOn (fun t x ↦ hLambdaClosed f T β lam t x)
      (gibbsDensity f T β lam) (𝓝[≤] T) K :=
  tendstoUniformlyOn_closed_of_Iio (tendsto_hLambda_locally_uniform hf hT hβ hlam K hK)
    (fun ht x _ ↦ hLambdaClosed_eq_of_lt f ht x) (fun x _ ↦ hLambdaClosed_T f T β lam x)

/-- Locally uniform convergence `Df h_λ(t, ·) → D π_λ` as `t ↑ T`. -/
theorem tendsto_fderiv_hLambda_locally_uniform (hf : BasicAssumptions f) {T β lam : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam)
    (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsCompact K) :
    TendstoUniformlyOn (fun t x ↦ fderiv ℝ (hLambda f T β lam t) x)
      (fderiv ℝ (gibbsDensity f T β lam)) (𝓝[<] T) K := by
  have hcd1 : ContDiff ℝ 1 (gibbsDensity f T β lam) :=
    (contDiff_gibbsDensity hf T β lam).of_le (by norm_num)
  have hconv := tendstoUniformlyOn_heatKernel_convolution_of_integrable
    ((contDiff_gibbsDensity hf T β lam).fderiv_right (m := 1) le_rfl).continuous
    (integrable_fderiv_gibbsDensity hf hT hβ hlam) K hK
  refine (tendstoUniformlyOn_comp_filter hconv (tendsto_mul_sub_nhdsGT_zero hβ)).congr
    (eventually_mem_nhdsWithin.mono fun t (ht_lt : t < T) x _ ↦ ?_)
  rw [hLambda_eq_convolution]
  exact (fderiv_heatKernel_convolution_eq hcd1 (gibbsDensity_norm_le hf hT hβ hlam)
    (integrable_gibbsDensity hf hT hβ hlam) (integrable_fderiv_gibbsDensity hf hT hβ hlam)
    (mul_pos hβ (sub_pos.2 ht_lt)) x).symm

/-- Locally uniform convergence `D² h_λ(t, ·) → D² π_λ` as `t ↑ T`. -/
theorem tendsto_fderiv_fderiv_hLambda_locally_uniform (hf : BasicAssumptions f) {T β lam : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam)
    (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsCompact K) :
    TendstoUniformlyOn (fun t x ↦ fderiv ℝ (fderiv ℝ (hLambda f T β lam t)) x)
      (fderiv ℝ (fderiv ℝ (gibbsDensity f T β lam))) (𝓝[<] T) K := by
  have hcd2 := contDiff_gibbsDensity hf T β lam
  have h1_cd : ContDiff ℝ 1 (fderiv ℝ (gibbsDensity f T β lam)) :=
    hcd2.fderiv_right (m := 1) le_rfl
  have hconv := tendstoUniformlyOn_heatKernel_convolution_of_integrable
    (h1_cd.fderiv_right (m := 0) le_rfl).continuous
    (integrable_fderiv_fderiv_gibbsDensity hf hT hβ hlam) K hK
  have hB : 0 ≤ Real.exp (-invTemp T β lam * minVal f) / partitionFunc f T β lam :=
    div_nonneg (Real.exp_pos _).le (partitionFunc_pos hf hT hβ hlam).le
  refine (tendstoUniformlyOn_comp_filter hconv (tendsto_mul_sub_nhdsGT_zero hβ)).congr
    (eventually_mem_nhdsWithin.mono fun t (ht_lt : t < T) x _ ↦ ?_)
  rw [hLambda_eq_convolution]
  exact (fderiv_fderiv_heatKernel_convolution_eq hcd2 hB (gibbsDensity_norm_le hf hT hβ hlam)
    (integrable_fderiv_gibbsDensity hf hT hβ hlam)
    (integrable_fderiv_fderiv_gibbsDensity hf hT hβ hlam) (mul_pos hβ (sub_pos.2 ht_lt)) x).symm

end HeatConvergence

/-! ### 3. Near-Terminal Limit (`Proposition \ref{terminal_limit}`) -/

section TerminalLimit

variable {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Positive lower bound on `π_λ` on a nonempty compact set `K` together with eventual lower
bound `h_λ ≥ m / 2` and reciprocal Lipschitz bound as `t ↑ T`. -/
theorem exists_min_gibbsDensity_on (hf : BasicAssumptions f) {T β lam : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hKne : K.Nonempty) :
    ∃ m > 0, (∀ x ∈ K, m ≤ gibbsDensity f T β lam x) ∧
      ∀ {ε : ℝ}, 0 < ε → ∀ᶠ t in 𝓝[<] T, ∀ x ∈ K,
        m / 2 ≤ hLambda f T β lam t x ∧
          |hLambda f T β lam t x - gibbsDensity f T β lam x| < ε ∧
          |(gibbsDensity f T β lam x)⁻¹ - (hLambda f T β lam t x)⁻¹| ≤
            (4 / m ^ 2) * |hLambda f T β lam t x - gibbsDensity f T β lam x| := by
  obtain ⟨x_min, _, hx_min⟩ :=
    hK.exists_isMinOn hKne (contDiff_gibbsDensity hf T β lam).continuous.continuousOn
  refine ⟨gibbsDensity f T β lam x_min, gibbsDensity_pos hf hT hβ hlam x_min,
    fun x hx ↦ hx_min hx, fun {ε} hε ↦ ?_⟩
  set m : ℝ := gibbsDensity f T β lam x_min
  have hm : 0 < m := gibbsDensity_pos hf hT hβ hlam x_min
  have hh_m := Metric.tendstoUniformlyOn_iff.1
    (tendsto_hLambda_locally_uniform hf hT hβ hlam K hK)
  set δ : ℝ := min (m / 2) ε
  have hδ : 0 < δ := lt_min (by positivity) hε
  filter_upwards [hh_m δ hδ] with t ht x hx
  have htx := ht x hx
  rw [Real.dist_eq] at htx
  have hdiff : |hLambda f T β lam t x - gibbsDensity f T β lam x| < δ := by rwa [abs_sub_comm]
  have hh_ge : m / 2 ≤ hLambda f T β lam t x := by
    have h1 : gibbsDensity f T β lam x - hLambda f T β lam t x ≤ δ := (le_abs_self _).trans htx.le
    linarith [show m ≤ gibbsDensity f T β lam x from hx_min hx, min_le_left (m / 2) ε]
  have hπ_ge : m / 2 ≤ gibbsDensity f T β lam x := by
    linarith [show m ≤ gibbsDensity f T β lam x from hx_min hx]
  have hh_pos : 0 < hLambda f T β lam t x := by linarith
  have hπ_pos : 0 < gibbsDensity f T β lam x := by linarith
  refine ⟨hh_ge, hdiff.trans_le (min_le_right (m / 2) ε), ?_⟩
  have hsub_inv : (gibbsDensity f T β lam x)⁻¹ - (hLambda f T β lam t x)⁻¹ =
      (hLambda f T β lam t x - gibbsDensity f T β lam x) /
        (gibbsDensity f T β lam x * hLambda f T β lam t x) := by
    field_simp [hπ_pos.ne', hh_pos.ne']
  rw [hsub_inv, abs_div, abs_mul, abs_of_pos hπ_pos, abs_of_pos hh_pos, div_eq_mul_inv, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have hmul_ge : m ^ 2 / 4 ≤ gibbsDensity f T β lam x * hLambda f T β lam t x := by nlinarith
  rw [show 4 / m ^ 2 = (m ^ 2 / 4)⁻¹ by ring]
  exact (inv_le_inv₀ (by positivity : (0 : ℝ) < gibbsDensity f T β lam x * hLambda f T β lam t x)
    (by positivity : (0 : ℝ) < m ^ 2 / 4)).2 hmul_ge

/-- Directional evaluation `Df h_λ(t, ·) v → D π_λ v` locally uniformly on `K`. -/
theorem tendstoUniformlyOn_fderiv_eval (hf : BasicAssumptions f) {T β lam : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam)
    (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsCompact K) (v : EuclideanSpace ℝ (Fin d)) :
    TendstoUniformlyOn (fun t x ↦ fderiv ℝ (hLambda f T β lam t) x v)
      (fun x ↦ fderiv ℝ (gibbsDensity f T β lam) x v) (𝓝[<] T) K := by
  have hDh_m := Metric.tendstoUniformlyOn_iff.1
    (tendsto_fderiv_hLambda_locally_uniform hf hT hβ hlam K hK)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_cases hv : v = 0
  · subst hv; exact Eventually.of_forall fun _ _ _ ↦ by simpa
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
    filter_upwards [hDh_m (ε / ‖v‖) (by positivity)] with t ht x hx
    have htx := ht x hx
    rw [Real.dist_eq]
    rw [dist_eq_norm] at htx
    calc |fderiv ℝ (gibbsDensity f T β lam) x v - fderiv ℝ (hLambda f T β lam t) x v|
        = ‖(fderiv ℝ (gibbsDensity f T β lam) x - fderiv ℝ (hLambda f T β lam t) x) v‖ := by
            rw [sub_apply, Real.norm_eq_abs]
      _ ≤ ‖fderiv ℝ (gibbsDensity f T β lam) x - fderiv ℝ (hLambda f T β lam t) x‖ * ‖v‖ :=
          (fderiv ℝ (gibbsDensity f T β lam) x - fderiv ℝ (hLambda f T β lam t) x).le_opNorm v
      _ < (ε / ‖v‖) * ‖v‖ := by gcongr
      _ = ε := div_mul_cancel₀ ε hv_pos.ne'

/-- **Proposition 3.1(1) (`Proposition \ref{terminal_limit}`).**
As `t ↑ T`, the value function `V_λ(t, ·)` converges to `f` locally uniformly on `ℝ^d`. -/
theorem tendsto_valueFun_locally_uniform (hf : BasicAssumptions f) {T β lam : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam)
    (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsCompact K) :
    TendstoUniformlyOn (fun t x ↦ valueFun f T β lam t x) f (𝓝[<] T) K := by
  by_cases hKne : K.Nonempty
  · obtain ⟨m, hm, hm_bound, hev⟩ := exists_min_gibbsDensity_on hf hT hβ hlam hK hKne
    set C : ℝ := 2 * lam * β / T
    have hC : 0 < C := by positivity
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hev (by positivity : 0 < (m / 2) * (ε / C))] with t ht x hx
    obtain ⟨hh_ge, hdiff_lt, _⟩ := ht x hx
    have hπ_ge : m / 2 ≤ gibbsDensity f T β lam x := by linarith [hm_bound x hx]
    have hlog_lip : |Real.log (hLambda f T β lam t x) - Real.log (gibbsDensity f T β lam x)| ≤
        (m / 2)⁻¹ * |hLambda f T β lam t x - gibbsDensity f T β lam x| := by
      have hlip := Convex.norm_image_sub_le_of_norm_deriv_le
        (f := Real.log) (s := Ici (m / 2)) (C := (m / 2)⁻¹)
        (fun w (hw : m / 2 ≤ w) ↦ Real.differentiableAt_log (by linarith))
        (fun w (hw : m / 2 ≤ w) ↦ by
          rw [Real.deriv_log, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (by linarith))]
          exact (inv_le_inv₀ (by linarith) (by linarith : (0 : ℝ) < m / 2)).2 hw)
        (convex_Ici (m / 2)) hπ_ge hh_ge
      simpa only [Real.norm_eq_abs, abs_sub_comm] using hlip
    have hf_eq : f x =
        -(2 * lam * β / T) * Real.log (gibbsDensity f T β lam x) -
          (2 * lam * β / T) * Real.log (partitionFunc f T β lam) := by
      rw [gibbsDensity_def, Real.log_div (Real.exp_pos _).ne'
        (partitionFunc_pos hf hT hβ hlam).ne', Real.log_exp, invTemp_def]
      field_simp [hT.ne', hβ.ne', hlam.ne']; ring
    rw [Real.dist_eq, hf_eq, valueFun_def, phiLambda_def]
    have hsub_eq :
        (-(2 * lam * β / T) * Real.log (gibbsDensity f T β lam x) -
          (2 * lam * β / T) * Real.log (partitionFunc f T β lam)) -
        ((lam / T) * (-2 * β * Real.log (hLambda f T β lam t x)) -
          (2 * lam * β / T) * Real.log (partitionFunc f T β lam)) =
        C * (Real.log (hLambda f T β lam t x) - Real.log (gibbsDensity f T β lam x)) := by
      dsimp only [C]; ring
    rw [hsub_eq, abs_mul, abs_of_pos hC]
    calc C * |Real.log (hLambda f T β lam t x) - Real.log (gibbsDensity f T β lam x)|
        ≤ C * ((m / 2)⁻¹ * |hLambda f T β lam t x - gibbsDensity f T β lam x|) :=
          mul_le_mul_of_nonneg_left hlog_lip hC.le
      _ < C * ((m / 2)⁻¹ * ((m / 2) * (ε / C))) := by gcongr
      _ = ε := by field_simp [hC.ne', hm.ne']
  · rw [not_nonempty_iff_eq_empty] at hKne; subst hKne; exact tendstoUniformlyOn_empty

/-- Closed-horizon extension of Proposition 3.1(1): `valueFunClosed f T β lam t → f` locally
uniformly as `t → T` from `(-∞, T]`. -/
theorem tendsto_valueFunClosed_locally_uniform (hf : BasicAssumptions f) {T β lam : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam)
    (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsCompact K) :
    TendstoUniformlyOn (fun t x ↦ valueFunClosed f T β lam t x) f (𝓝[≤] T) K :=
  tendstoUniformlyOn_closed_of_Iio (tendsto_valueFun_locally_uniform hf hT hβ hlam K hK)
    (fun ht x _ ↦ valueFunClosed_eq_of_lt f ht x) (fun x _ ↦ valueFunClosed_T f T β lam x)

/-- **Proposition 3.1(2) (`Proposition \ref{terminal_limit}`).**
As `t ↑ T`, the optimal Markov feedback `u_λ^*(t, ·)` converges to `-(T / λ) ∇f` locally
uniformly on `ℝ^d`. -/
theorem tendsto_optimalDrift_locally_uniform (hf : BasicAssumptions f) {T β lam : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam)
    (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsCompact K) :
    TendstoUniformlyOn (fun t x ↦ optimalDrift f T β lam t x)
      (fun x ↦ -(T / lam) • gradient f x) (𝓝[<] T) K := by
  by_cases hKne : K.Nonempty
  · obtain ⟨m, hm, hm_bound, hev⟩ := exists_min_gibbsDensity_on hf hT hβ hlam hK hKne
    have hgrad_π_cont : Continuous (gradient (gibbsDensity f T β lam)) :=
      ((contDiff_gibbsDensity hf T β lam).gradient_right (m := 1) (by norm_num)).continuous
    obtain ⟨x_max, _, hx_max⟩ := hK.exists_isMaxOn hKne hgrad_π_cont.norm.continuousOn
    set M_g : ℝ := ‖gradient (gibbsDensity f T β lam) x_max‖
    have hMg_nonneg : 0 ≤ M_g := norm_nonneg _
    have hDf_lim := Metric.tendstoUniformlyOn_iff.1
      (tendsto_fderiv_hLambda_locally_uniform hf hT hβ hlam K hK)
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    set δ₁ : ℝ := ε * m ^ 2 / (16 * β * (M_g + 1))
    set δ₂ : ℝ := ε * m / (8 * β)
    have hδ₁ : 0 < δ₁ := by positivity
    have hδ₂ : 0 < δ₂ := by positivity
    filter_upwards [self_mem_nhdsWithin, hev hδ₁, hDf_lim δ₂ hδ₂] with t (ht_lt : t < T)
      hth htDf x hx
    obtain ⟨hh_ge, hdiff_h, hinv_diff⟩ := hth x hx
    have hh_pos : 0 < hLambda f T β lam t x := by linarith
    have hπ_pos : 0 < gibbsDensity f T β lam x := by linarith [hm_bound x hx]
    have hh_diff : DifferentiableAt ℝ (hLambda f T β lam t) x := by
      rw [hLambda_eq_convolution]
      exact (TauCeti.contDiff_heatKernel_convolution (mul_pos hβ (sub_pos.2 ht_lt))
        (ae_of_all _ (gibbsDensity_norm_le hf hT hβ hlam))).differentiable (by simp) x
    have hu_eq : optimalDrift f T β lam t x =
        (2 * β * (hLambda f T β lam t x)⁻¹) • gradient (hLambda f T β lam t) x := by
      rw [optimalDrift_def]
      change (2 * β) • gradient (Real.log ∘ hLambda f T β lam t) x = _
      rw [((Real.hasDerivAt_log hh_pos.ne').comp_hasGradientAt hh_diff.hasGradientAt).gradient,
        smul_smul]
    have hlim_eq : -(T / lam) • gradient f x =
        (2 * β * (gibbsDensity f T β lam x)⁻¹) • gradient (gibbsDensity f T β lam) x := by
      rw [gradient_gibbsDensity_apply hf, smul_smul]
      congr 1
      rw [← two_mul_beta_mul_invTemp (T := T) hβ.ne' hlam.ne']
      field_simp [hπ_pos.ne']
    have hgrad_diff :
        ‖gradient (hLambda f T β lam t) x - gradient (gibbsDensity f T β lam) x‖ < δ₂ := by
      have hlin : gradient (hLambda f T β lam t) x - gradient (gibbsDensity f T β lam) x =
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
            (fderiv ℝ (hLambda f T β lam t) x - fderiv ℝ (gibbsDensity f T β lam) x) := by
        simp [gradient]
      rw [hlin, LinearIsometryEquiv.norm_map, ← dist_eq_norm, dist_comm]
      exact htDf x hx
    rw [dist_eq_norm, hlim_eq, hu_eq]
    have hsplit :
        (2 * β * (gibbsDensity f T β lam x)⁻¹) • gradient (gibbsDensity f T β lam) x -
          (2 * β * (hLambda f T β lam t x)⁻¹) • gradient (hLambda f T β lam t) x =
        (2 * β * ((gibbsDensity f T β lam x)⁻¹ - (hLambda f T β lam t x)⁻¹)) •
            gradient (gibbsDensity f T β lam) x +
          (2 * β * (hLambda f T β lam t x)⁻¹) •
            (gradient (gibbsDensity f T β lam) x - gradient (hLambda f T β lam t) x) := by module
    rw [hsplit]
    have hterm1 : ‖(2 * β * ((gibbsDensity f T β lam x)⁻¹ - (hLambda f T β lam t x)⁻¹)) •
        gradient (gibbsDensity f T β lam) x‖ < ε / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * β)]
      calc 2 * β * |(gibbsDensity f T β lam x)⁻¹ - (hLambda f T β lam t x)⁻¹| *
            ‖gradient (gibbsDensity f T β lam) x‖
          ≤ 2 * β * ((4 / m ^ 2) * |hLambda f T β lam t x - gibbsDensity f T β lam x|) * M_g := by
            gcongr; exact hx_max hx
        _ ≤ 2 * β * ((4 / m ^ 2) * δ₁) * M_g := by gcongr
        _ < ε / 2 := by
            have hsimp : 2 * β * (4 / m ^ 2 * δ₁) * M_g = ε * M_g / (2 * (M_g + 1)) := by
              dsimp only [δ₁]; field_simp [hβ.ne', hm.ne']; ring
            rw [hsimp, div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
            nlinarith
    have hterm2 : ‖(2 * β * (hLambda f T β lam t x)⁻¹) •
        (gradient (gibbsDensity f T β lam) x - gradient (hLambda f T β lam t) x)‖ < ε / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * β),
        abs_of_pos (inv_pos.2 hh_pos), norm_sub_rev]
      have hinv_le : (hLambda f T β lam t x)⁻¹ ≤ 2 / m := by
        rw [inv_le_comm₀ hh_pos (by positivity), inv_div]; linarith
      calc 2 * β * (hLambda f T β lam t x)⁻¹ *
            ‖gradient (hLambda f T β lam t) x - gradient (gibbsDensity f T β lam) x‖
          ≤ 2 * β * (2 / m) *
              ‖gradient (hLambda f T β lam t) x - gradient (gibbsDensity f T β lam) x‖ := by
            gcongr
        _ < 2 * β * (2 / m) * δ₂ := by gcongr
        _ = ε / 2 := by dsimp only [δ₂]; field_simp [hβ.ne', hm.ne']; ring
    exact (norm_add_le _ _).trans_lt (by linarith)
  · rw [not_nonempty_iff_eq_empty] at hKne; subst hKne; exact tendstoUniformlyOn_empty

/-- **Proposition 3.1(3) (`Proposition \ref{terminal_limit}`).**
As `t ↑ T`, the barycenter map `a_λ(t, ·)` converges to the identity `id` locally uniformly on
`ℝ^d`. -/
theorem tendsto_barycenter_locally_uniform (hf : BasicAssumptions f) {T β lam : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam)
    (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsCompact K) :
    TendstoUniformlyOn (fun t x ↦ barycenter f T β lam t x) id (𝓝[<] T) K := by
  by_cases hKne : K.Nonempty
  · have hgrad_cont : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ -(T / lam) • gradient f x :=
      ((hf.contDiff.gradient_right (m := 1) (by norm_num)).continuous).const_smul (-(T / lam))
    obtain ⟨x_max, _, hx_max⟩ := hK.exists_isMaxOn hKne hgrad_cont.norm.continuousOn
    set M_u : ℝ := ‖-(T / lam) • gradient f x_max‖
    have hMu_nonneg : 0 ≤ M_u := norm_nonneg _
    have hu_lim := Metric.tendstoUniformlyOn_iff.1
      (tendsto_optimalDrift_locally_uniform hf hT hβ hlam K hK)
    have hsub_tendsto : Tendsto (fun t : ℝ ↦ T - t) (𝓝[<] T) (𝓝 0) := by
      have hcont : Continuous fun t : ℝ ↦ T - t := continuous_const.sub continuous_id
      simpa using (hcont.tendsto T).mono_left nhdsWithin_le_nhds
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [self_mem_nhdsWithin, hu_lim 1 zero_lt_one,
      hsub_tendsto.eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < ε / (M_u + 1)))]
      with t (ht_lt : t < T) htu ht_close x hx
    rw [Real.dist_eq, sub_zero, abs_of_pos (sub_pos.2 ht_lt)] at ht_close
    simp only [dist_eq_norm] at htu ⊢
    have hu_bound : ‖optimalDrift f T β lam t x‖ ≤ M_u + 1 := by
      have h1 : ‖optimalDrift f T β lam t x‖ ≤
          ‖optimalDrift f T β lam t x - (-(T / lam) • gradient f x)‖ +
            ‖-(T / lam) • gradient f x‖ := by
        simpa [sub_add_cancel] using
          norm_add_le (optimalDrift f T β lam t x - (-(T / lam) • gradient f x))
            (-(T / lam) • gradient f x)
      have h2 : ‖-(T / lam) • gradient f x - optimalDrift f T β lam t x‖ < 1 := htu x hx
      rw [norm_sub_rev] at h2
      linarith [show ‖-(T / lam) • gradient f x‖ ≤ M_u from hx_max hx]
    have hba : id x - barycenter f T β lam t x = -(T - t) • optimalDrift f T β lam t x := by
      have hdrift := optimalDrift_eq_barycentric hf hT hβ hlam ht_lt x
      have hmul := congrArg ((T - t) • ·) hdrift
      have hsub_ne : T - t ≠ 0 := (sub_pos.2 ht_lt).ne'
      rw [smul_neg, smul_smul, mul_one_div_cancel hsub_ne, one_smul] at hmul
      simp only [id_eq]
      have hneg := congrArg Neg.neg hmul
      rw [neg_neg, ← neg_smul] at hneg
      exact hneg.symm
    rw [hba, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (sub_pos.2 ht_lt)]
    calc (T - t) * ‖optimalDrift f T β lam t x‖
        ≤ (T - t) * (M_u + 1) := mul_le_mul_of_nonneg_left hu_bound (sub_pos.2 ht_lt).le
      _ < (ε / (M_u + 1)) * (M_u + 1) := by gcongr
      _ = ε := div_mul_cancel₀ ε (by positivity)
  · rw [not_nonempty_iff_eq_empty] at hKne; subst hKne; exact tendstoUniformlyOn_empty

end TerminalLimit


end Papers.arxiv_2605_24485

end
