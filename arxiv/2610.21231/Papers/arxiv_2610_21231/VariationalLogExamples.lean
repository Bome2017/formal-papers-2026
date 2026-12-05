module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamidreza Abin, Amin Gohari, "On the
   Subadditivity of Mutual f-Information", arXiv:2610.21231 (v1),
   https://arxiv.org/abs/2610.21231. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_21231.VariationalExamples

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Variational Examples 3 and 4: Logarithmic Transforms (`ex:convex:rt`, `neither:conv:1`)

Formalization of Examples 3 and 4 and their Appendix proofs from *On the Subadditivity of Mutual
$f$-Information*
(`arXiv:2610.21231v1`), proved completely under standard Lean axioms.

## Main declarations

* **Example 3**: `ex3G`, `ex3M`, `ex3Gamma`, `ex3Ell`, `ex3F`,
  `integralInvTransform_ex3U`, `tendsto_ex3G_atTop`, `ex3M_pos_lt_one`,
  `ex3Ell_mem_tClassGammaNeg`, `ex3F_spec`, `isDivergenceSubadditive_ex3` — convex
  inverse-hyperbolic-tangent transform $G(x) = \frac{1}{2}\log\frac{1 + x}{1 - x}$ on $[0, 1)$
  (generalized from $u(t) = 1 - t^2/\nu^2$ on $[0, \nu)$) with $f_\epsilon$ having
  $\mathsf{D_m}(f_\epsilon) = m_\epsilon < 1$.
* **Example 4**: `ex4U`, `ex4G`, `integralInvTransform_ex4U`,
  `tendsto_ex4G_atTop`, `ex4G_neither_convex_nor_concave`, `ex4_inv_two_mul_formula`,
  `isDivergenceSubadditive_ex4` — non-convex, non-concave transform
  $G(x) = \frac{1}{4}\log\frac{3(1 + x)}{3 - x}$ from $u(t) = 4 - (t - 1)^2$ on $[0, 3)$, where
  $(2 m_\epsilon - G^{-1}(2 G(m_\epsilon))) / m_\epsilon^2 = 2(m_\epsilon - 1)/(m_\epsilon^2 + 3)
  < 0$, yielding divergence-subadditivity of $(G, f_\epsilon)$ via the non-monotone-$u$ criterion.

## Source correspondence

* `For_ITW2_cleanedup.tex` (`arXiv:2610.21231v1`):
  `\label{ex:convex:rt}`,
  `\label{neither:conv:1:p}`.
-/

public section

universe u

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2610_21231

/-! ### Example 3: Convex Inverse-Hyperbolic-Tangent Transform ($\label{ex:convex:rt}$) -/

section Example3

/-- Transform $G(x) = \frac{\nu}{2} \log\left(\frac{\nu + x}{\nu - x}\right)$ in Example 3. -/
noncomputable def ex3G (ν x : ℝ) : ℝ :=
  (ν / 2) * Real.log ((ν + x) / (ν - x))

/-- Function-level definitional unfolding of `ex3G`. -/
theorem ex3G_def (ν : ℝ) : ex3G ν = fun x ↦ (ν / 2) * Real.log ((ν + x) / (ν - x)) := by rfl

/-- Pointwise evaluation of `ex3G`. -/
@[simp] theorem ex3G_apply (ν x : ℝ) :
    ex3G ν x = (ν / 2) * Real.log ((ν + x) / (ν - x)) := by rfl

/-- Parameter
$m_\epsilon = \sqrt{\frac{(1 + \epsilon)(1 - 25\epsilon)}{75\epsilon^2 + 44\epsilon + 1}}$
in Example 3. -/
noncomputable def ex3M (ε : ℝ) : ℝ :=
  Real.sqrt (((1 + ε) * (1 - 25 * ε)) / (75 * ε ^ 2 + 44 * ε + 1))

/-- Function-level definitional unfolding of `ex3M`. -/
theorem ex3M_def (ε : ℝ) :
    ex3M ε = Real.sqrt (((1 + ε) * (1 - 25 * ε)) / (75 * ε ^ 2 + 44 * ε + 1)) := by rfl

/-- Pointwise evaluation of `ex3M`. -/
@[simp] theorem ex3M_apply (ε : ℝ) :
    ex3M ε = Real.sqrt (((1 + ε) * (1 - 25 * ε)) / (75 * ε ^ 2 + 44 * ε + 1)) := by rfl

/-- Parameter $\gamma = \frac{2 m_\epsilon}{m_\epsilon^2 + 1}$ in Example 3. -/
noncomputable def ex3Gamma (ε : ℝ) : ℝ :=
  2 * ex3M ε / (ex3M ε ^ 2 + 1)

/-- Function-level definitional unfolding of `ex3Gamma`. -/
theorem ex3Gamma_def (ε : ℝ) : ex3Gamma ε = 2 * ex3M ε / (ex3M ε ^ 2 + 1) := by rfl

/-- Pointwise evaluation of `ex3Gamma`. -/
@[simp] theorem ex3Gamma_apply (ε : ℝ) : ex3Gamma ε = 2 * ex3M ε / (ex3M ε ^ 2 + 1) := by rfl

/-- Concave function
$\ell_\epsilon(x) = \frac{m_\epsilon \sqrt{x}}{4(1 + \epsilon)}(1 + 5\epsilon\cos(\log x))$
in Example 3. -/
noncomputable def ex3Ell (ε x : ℝ) : ℝ :=
  ex3M ε * Real.sqrt x / (4 * (1 + ε)) * (1 + 5 * ε * Real.cos (Real.log x))

/-- Function-level definitional unfolding of `ex3Ell`. -/
theorem ex3Ell_def (ε : ℝ) :
    ex3Ell ε = fun x ↦
      ex3M ε * Real.sqrt x / (4 * (1 + ε)) * (1 + 5 * ε * Real.cos (Real.log x)) := by rfl

/-- Pointwise evaluation of `ex3Ell`. -/
@[simp] theorem ex3Ell_apply (ε x : ℝ) :
    ex3Ell ε x =
      ex3M ε * Real.sqrt x / (4 * (1 + ε)) * (1 + 5 * ε * Real.cos (Real.log x)) := by rfl

/-- Convex divergence generator
$f_\epsilon(x) = m_\epsilon\left(1 - \frac{\sqrt{x}(1 + \epsilon\cos(\log x))}{1 + \epsilon}\right)$
in Example 3. -/
noncomputable def ex3F (ε x : ℝ) : ℝ :=
  ex3M ε * (1 - Real.sqrt x * (1 + ε * Real.cos (Real.log x)) / (1 + ε))

/-- Function-level definitional unfolding of `ex3F`. -/
theorem ex3F_def (ε : ℝ) :
    ex3F ε = fun x ↦
      ex3M ε * (1 - Real.sqrt x * (1 + ε * Real.cos (Real.log x)) / (1 + ε)) := by rfl

/-- Pointwise evaluation of `ex3F`. -/
@[simp] theorem ex3F_apply (ε x : ℝ) :
    ex3F ε x =
      ex3M ε * (1 - Real.sqrt x * (1 + ε * Real.cos (Real.log x)) / (1 + ε)) := by rfl

/-- Evaluation `integralInvTransform (fun t ↦ 1 - t ^ 2 / ν ^ 2) x = ex3G ν x` for `ν > 0`
and `x ∈ [0, ν)`. -/
theorem integralInvTransform_ex3U {ν : ℝ} (hν : 0 < ν) {x : ℝ} (hx : x ∈ Set.Ico 0 ν) :
    integralInvTransform (fun t ↦ 1 - t ^ 2 / ν ^ 2) x = ex3G ν x := by
  rw [integralInvTransform_apply]
  have hd : ∀ t ∈ Set.uIcc 0 x, HasDerivAt (ex3G ν) (1 - t ^ 2 / ν ^ 2)⁻¹ t := by
    intro t ht
    rw [Set.uIcc_of_le hx.1] at ht
    have hpt : 0 < ν + t := by linarith [ht.1]
    have hmt : 0 < ν - t := by linarith [ht.2, hx.2]
    have hu_ne : 1 - t ^ 2 / ν ^ 2 ≠ 0 := by
      have hsq : ν ^ 2 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2, hx.2]
      rw [show (1 : ℝ) - t ^ 2 / ν ^ 2 = (ν ^ 2 - t ^ 2) / ν ^ 2 by field_simp [hν.ne']]
      exact div_ne_zero hsq (pow_ne_zero 2 hν.ne')
    have hdiv : HasDerivAt (fun s : ℝ ↦ (ν + s) / (ν - s)) (2 * ν / (ν - t) ^ 2) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ ν + s) 1 t := by simpa using (hasDerivAt_id t).const_add ν
      have h2 : HasDerivAt (fun s : ℝ ↦ ν - s) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub ν
      refine (h1.div h2 hmt.ne').congr_deriv ?_
      field_simp [hmt.ne']; ring
    have hlog := (hdiv.log (div_pos hpt hmt).ne').const_mul (ν / 2)
    refine hlog.congr_deriv ?_
    rw [show (1 : ℝ) - t ^ 2 / ν ^ 2 = ((ν + t) * (ν - t)) / ν ^ 2 by field_simp; ring]
    field_simp
  have hint : IntervalIntegrable (fun t : ℝ ↦ (1 - t ^ 2 / ν ^ 2)⁻¹) volume 0 x := by
    have hcont : ContinuousOn (fun t : ℝ ↦ (1 - t ^ 2 / ν ^ 2)⁻¹) (Set.Ico 0 ν) :=
      ContinuousOn.inv₀ (continuousOn_const.sub ((continuousOn_id.pow 2).div_const _))
        fun t ht ↦ by
          have hsq : ν ^ 2 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
          rw [show (1 : ℝ) - t ^ 2 / ν ^ 2 = (ν ^ 2 - t ^ 2) / ν ^ 2 by field_simp [hν.ne']]
          exact div_ne_zero hsq (pow_ne_zero 2 hν.ne')
    refine (hcont.mono fun t ht ↦ ?_).intervalIntegrable
    rw [Set.uIcc_of_le hx.1] at ht
    exact ⟨ht.1, ht.2.trans_lt hx.2⟩
  have h0 : ex3G ν 0 = 0 := by simp [ex3G_apply, hν.ne']
  simpa [h0] using intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint

/-- Divergence of `ex3G ν` to `+∞` as `x → ν⁻` for `ν > 0`. -/
theorem tendsto_ex3G_atTop {ν : ℝ} (hν : 0 < ν) : Tendsto (ex3G ν) (𝓝[<] ν) atTop := by
  have hev : ex3G ν =ᶠ[𝓝[<] ν] fun x : ℝ ↦ (ν / 2) * Real.log ((ν + x) * (ν - x)⁻¹) := by
    filter_upwards [self_mem_nhdsWithin] with x _
    simp only [ex3G_apply, div_eq_mul_inv]
  refine Filter.Tendsto.congr' hev.symm ?_
  have hnum : Tendsto (fun x : ℝ ↦ ν + x) (𝓝[<] ν) (𝓝 (2 * ν)) := by
    rw [show (2 * ν : ℝ) = ν + ν by ring]
    exact (continuousAt_const.add continuousAt_id).tendsto.mono_left nhdsWithin_le_nhds
  have hden : Tendsto (fun x : ℝ ↦ ν - x) (𝓝[<] ν) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by rw [← sub_self ν]
          exact (continuousAt_const.sub continuousAt_id).tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun _ hx ↦ sub_pos.mpr hx)
  have hquot : Tendsto (fun x : ℝ ↦ (ν + x) * (ν - x)⁻¹) (𝓝[<] ν) atTop :=
    hnum.pos_mul_atTop (by linarith) (tendsto_inv_nhdsGT_zero.comp hden)
  exact (Real.tendsto_log_atTop.comp hquot).const_mul_atTop (by linarith)

/-- Bounds `0 < ex3M ε < 1` and the algebraic identity
`ex3Gamma ε * ex3M ε = (1 + ε) * (1 - 25 * ε) / (1 + 5 * ε)^2` for `ε ∈ (0, 1 / 25)`. -/
theorem ex3M_pos_lt_one {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 25)) :
    0 < ex3M ε ∧ ex3M ε < 1 ∧
      ex3Gamma ε * ex3M ε = (1 + ε) * (1 - 25 * ε) / (1 + 5 * ε) ^ 2 := by
  have hnum_pos : 0 < (1 + ε) * (1 - 25 * ε) := by nlinarith [hε.1, hε.2]
  have hden_pos : 0 < 75 * ε ^ 2 + 44 * ε + 1 := by nlinarith [hε.1]
  have hrad_pos : 0 < ((1 + ε) * (1 - 25 * ε)) / (75 * ε ^ 2 + 44 * ε + 1) :=
    div_pos hnum_pos hden_pos
  have hrad_lt : ((1 + ε) * (1 - 25 * ε)) / (75 * ε ^ 2 + 44 * ε + 1) < 1 := by
    rw [div_lt_one hden_pos]
    nlinarith [hε.1]
  have hm_pos : 0 < ex3M ε := by rw [ex3M_apply]; exact Real.sqrt_pos.mpr hrad_pos
  have hm_lt : ex3M ε < 1 := by
    rw [ex3M_apply, Real.sqrt_lt' zero_lt_one]
    simpa using hrad_lt
  have hm_sq : ex3M ε ^ 2 = ((1 + ε) * (1 - 25 * ε)) / (75 * ε ^ 2 + 44 * ε + 1) := by
    rw [ex3M_apply]; exact Real.sq_sqrt hrad_pos.le
  refine ⟨hm_pos, hm_lt, ?_⟩
  rw [ex3Gamma_apply, show 2 * ex3M ε / (ex3M ε ^ 2 + 1) * ex3M ε =
    2 * ex3M ε ^ 2 / (ex3M ε ^ 2 + 1) by ring, hm_sq]
  have hε0 : 0 < ε := hε.1
  have hsum : ((1 + ε) * (1 - 25 * ε)) / (75 * ε ^ 2 + 44 * ε + 1) + 1 =
      (50 * ε ^ 2 + 20 * ε + 2) / (75 * ε ^ 2 + 44 * ε + 1) := by
    field_simp; ring
  rw [hsum]
  field_simp; ring

private lemma ex3Ell_mem_tClassGammaNeg_of_le {ε γ : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 25))
    (hγ : γ * ex3M ε ≤ (1 + ε) * (1 - 25 * ε) / (1 + 5 * ε) ^ 2) :
    ex3Ell ε ∈ TClassGammaNeg γ := by
  obtain ⟨hm_pos, _, _⟩ := ex3M_pos_lt_one hε
  have h1ε : 0 < 1 + ε := by linarith [hε.1]
  have h15ε : 0 < 1 + 5 * ε := by linarith [hε.1]
  have h125ε : 0 < 1 - 25 * ε := by linarith [hε.2]
  have h1m5ε : 0 < 1 - 5 * ε := by linarith [hε.2]
  have hEll_eq : ex3Ell ε = fun x : ℝ ↦
      Real.sqrt x * (ex3M ε / (4 * (1 + ε)) +
        (5 * ε * ex3M ε / (4 * (1 + ε))) * Real.cos (Real.log x)) := by
    ext x; rw [ex3Ell_apply]; ring
  refine mem_tClassGammaNeg_iff.mpr ⟨?_, ?_, ?_⟩
  · rw [hEll_eq]; exact contDiffOn_sqrt_mul_cos_log _ _ 2
  · intro x _
    rw [ex3Ell_apply]
    refine mul_nonneg (div_nonneg (mul_nonneg hm_pos.le (Real.sqrt_nonneg x)) (by linarith)) ?_
    nlinarith [Real.neg_one_le_cos (Real.log x), hε.1]
  · intro x hx α hα
    have hd2 : deriv (deriv (ex3Ell ε)) x =
        -(1 / (4 * x * Real.sqrt x)) *
          (ex3M ε / (4 * (1 + ε)) +
            5 * (5 * ε * ex3M ε / (4 * (1 + ε))) * Real.cos (Real.log x)) := by
      have hEqFun : ex3Ell ε = fun t : ℝ ↦ (0 : ℝ) * t + 0 + Real.sqrt t *
          (ex3M ε / (4 * (1 + ε)) +
            (5 * ε * ex3M ε / (4 * (1 + ε))) * Real.cos (Real.log t)) := by
        ext t; rw [hEll_eq]; ring
      rw [hEqFun, secondDeriv_affine_add_sqrt_mul_cos_log 0 0 _ _ hx]
    rw [hd2]
    have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
    have hsq_ne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
    have hLHS : x ^ 2 * (-(1 / (4 * x * Real.sqrt x)) *
          (ex3M ε / (4 * (1 + ε)) +
            5 * (5 * ε * ex3M ε / (4 * (1 + ε))) * Real.cos (Real.log x))) ≤
        -(ex3M ε * Real.sqrt x * (1 - 25 * ε) / (16 * (1 + ε))) := by
      have heq : x ^ 2 * (-(1 / (4 * x * Real.sqrt x)) *
            (ex3M ε / (4 * (1 + ε)) +
              5 * (5 * ε * ex3M ε / (4 * (1 + ε))) * Real.cos (Real.log x))) =
          -(ex3M ε * Real.sqrt x * (1 + 25 * ε * Real.cos (Real.log x)) / (16 * (1 + ε))) := by
        have hx_ne : x ≠ 0 := hx.ne'
        calc x ^ 2 * (-(1 / (4 * x * Real.sqrt x)) *
              (ex3M ε / (4 * (1 + ε)) +
                5 * (5 * ε * ex3M ε / (4 * (1 + ε))) * Real.cos (Real.log x)))
            = -(ex3M ε * (x / Real.sqrt x) *
                (1 + 25 * ε * Real.cos (Real.log x)) / (16 * (1 + ε))) := by
              field_simp [hx_ne, hsq_ne, h1ε.ne']; ring
          _ = -(ex3M ε * ((Real.sqrt x * Real.sqrt x) / Real.sqrt x) *
                (1 + 25 * ε * Real.cos (Real.log x)) / (16 * (1 + ε))) := by rw [hsq]
          _ = -(ex3M ε * Real.sqrt x * (1 + 25 * ε * Real.cos (Real.log x)) /
                (16 * (1 + ε))) := by field_simp [hsq_ne]
      rw [heq]
      have hcos : 1 - 25 * ε ≤ 1 + 25 * ε * Real.cos (Real.log x) := by
        nlinarith [Real.neg_one_le_cos (Real.log x), hε.1]
      exact neg_le_neg (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcos (by positivity)) (by positivity))
    have hRHS_le : ex3Ell ε α * ex3Ell ε (x / α) ≤
        ex3M ε ^ 2 * Real.sqrt x * (1 + 5 * ε) ^ 2 / (16 * (1 + ε) ^ 2) := by
      rw [ex3Ell_apply, ex3Ell_apply]
      have hsqrt_mul : Real.sqrt α * Real.sqrt (x / α) = Real.sqrt x := by
        rw [← Real.sqrt_mul hα.le, mul_div_cancel₀ x hα.ne']
      have h1 : 1 + 5 * ε * Real.cos (Real.log α) ≤ 1 + 5 * ε := by
        nlinarith [Real.cos_le_one (Real.log α), hε.1]
      have h2 : 1 + 5 * ε * Real.cos (Real.log (x / α)) ≤ 1 + 5 * ε := by
        nlinarith [Real.cos_le_one (Real.log (x / α)), hε.1]
      have h2_nn : 0 ≤ 1 + 5 * ε * Real.cos (Real.log (x / α)) := by
        nlinarith [Real.neg_one_le_cos (Real.log (x / α)), hε.1, h1m5ε]
      calc (ex3M ε * Real.sqrt α / (4 * (1 + ε)) * (1 + 5 * ε * Real.cos (Real.log α))) *
            (ex3M ε * Real.sqrt (x / α) / (4 * (1 + ε)) *
              (1 + 5 * ε * Real.cos (Real.log (x / α))))
          = ex3M ε ^ 2 * (Real.sqrt α * Real.sqrt (x / α)) / (16 * (1 + ε) ^ 2) *
              ((1 + 5 * ε * Real.cos (Real.log α)) *
                (1 + 5 * ε * Real.cos (Real.log (x / α)))) := by
            field_simp [h1ε.ne']; ring
        _ ≤ ex3M ε ^ 2 * Real.sqrt x / (16 * (1 + ε) ^ 2) * ((1 + 5 * ε) * (1 + 5 * ε)) := by
            rw [hsqrt_mul]
            exact mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 h2_nn (by linarith)) (by positivity)
        _ = ex3M ε ^ 2 * Real.sqrt x * (1 + 5 * ε) ^ 2 / (16 * (1 + ε) ^ 2) := by ring
    by_cases hγ_nn : 0 ≤ γ
    · have hmul : γ * (ex3Ell ε α * ex3Ell ε (x / α)) ≤
          ex3M ε * Real.sqrt x * (1 - 25 * ε) / (16 * (1 + ε)) := by
        have h1 := mul_le_mul_of_nonneg_left hRHS_le hγ_nn
        have h2 : γ * (ex3M ε ^ 2 * Real.sqrt x * (1 + 5 * ε) ^ 2 / (16 * (1 + ε) ^ 2)) =
            (γ * ex3M ε) * (ex3M ε * Real.sqrt x * (1 + 5 * ε) ^ 2 / (16 * (1 + ε) ^ 2)) := by
          ring
        have h3 := mul_le_mul_of_nonneg_right hγ
          (by positivity : 0 ≤ ex3M ε * Real.sqrt x * (1 + 5 * ε) ^ 2 / (16 * (1 + ε) ^ 2))
        have h4 : ((1 + ε) * (1 - 25 * ε) / (1 + 5 * ε) ^ 2) *
              (ex3M ε * Real.sqrt x * (1 + 5 * ε) ^ 2 / (16 * (1 + ε) ^ 2)) =
            ex3M ε * Real.sqrt x * (1 - 25 * ε) / (16 * (1 + ε)) := by
          have hε0 : 0 < ε := hε.1
          field_simp
        linarith
      linarith
    · have hEll_nn_at : ∀ z : ℝ, 0 ≤ ex3Ell ε z := fun z ↦ by
        rw [ex3Ell_apply]
        refine mul_nonneg
          (div_nonneg (mul_nonneg hm_pos.le (Real.sqrt_nonneg z)) (by linarith)) ?_
        nlinarith [Real.neg_one_le_cos (Real.log z), hε.1, h1m5ε]
      have hEll_nn : 0 ≤ ex3Ell ε α * ex3Ell ε (x / α) :=
        mul_nonneg (hEll_nn_at α) (hEll_nn_at (x / α))
      have hneg_term : γ * ex3Ell ε α * ex3Ell ε (x / α) ≤ 0 := by
        rw [mul_assoc]
        exact mul_nonpos_of_nonpos_of_nonneg (not_le.mp hγ_nn).le hEll_nn
      have hLHS_np : -(ex3M ε * Real.sqrt x * (1 - 25 * ε) / (16 * (1 + ε))) ≤ 0 :=
        neg_nonpos.mpr (by positivity)
      linarith

/-- Membership of `ex3Ell ε` in `TClassGammaNeg (ex3Gamma ε)` for `ε ∈ (0, 1 / 25)`. -/
theorem ex3Ell_mem_tClassGammaNeg {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 25)) :
    ex3Ell ε ∈ TClassGammaNeg (ex3Gamma ε) :=
  ex3Ell_mem_tClassGammaNeg_of_le hε (ex3M_pos_lt_one hε).2.2.le

/-- Specification of `ex3F ε` for `ε ∈ (0, 1 / 25)`: convexity on `[0, ∞)`, normalization
`ex3F ε 1 = 0`, `C^4` smoothness on `(0, ∞)`, `x^2 * (ex3F ε)''(x) = ex3Ell ε x`, and
`fDivMax (ex3F ε) = ENNReal.ofReal (ex3M ε)`. -/
theorem ex3F_spec {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 25)) :
    ConvexOn ℝ (Set.Ici 0) (ex3F ε) ∧ ex3F ε 1 = 0 ∧ ContDiffOn ℝ 4 (ex3F ε) (Set.Ioi 0) ∧
      (∀ x > 0, x ^ 2 * deriv (deriv (ex3F ε)) x = ex3Ell ε x) ∧
      InformationTheory.fDivMax (ex3F ε) = ENNReal.ofReal (ex3M ε) := by
  obtain ⟨hm_pos, _, _⟩ := ex3M_pos_lt_one hε
  have h1ε : 0 < 1 + ε := by linarith [hε.1]
  have h15ε : 0 < 1 - 5 * ε := by linarith [hε.2]
  have hf_eq : ex3F ε = fun x ↦ 0 * x + ex3M ε + Real.sqrt x *
      (-(ex3M ε / (1 + ε)) + (-(ex3M ε * ε / (1 + ε))) * Real.cos (Real.log x)) := by
    ext x
    rw [ex3F_apply]
    field_simp [h1ε.ne']
    ring
  have hcont : Continuous (ex3F ε) := by
    rw [hf_eq]
    exact ((continuous_const.mul continuous_id).add continuous_const).add
      (continuous_sqrt_mul_cos_log _ _)
  have hf_cvx : ConvexOn ℝ (Set.Ici 0) (ex3F ε) := by
    rw [hf_eq]
    refine convexOn_affine_add_sqrt_mul_cos_log 0 (ex3M ε)
      (-(ex3M ε / (1 + ε))) (-(ex3M ε * ε / (1 + ε))) fun x _ ↦ ?_
    have hcos : -1 ≤ Real.cos (Real.log x) := Real.neg_one_le_cos _
    have hinner : 0 ≤ 1 + 5 * ε * Real.cos (Real.log x) := by nlinarith [hε.1, h15ε]
    have heq : -(ex3M ε / (1 + ε)) + 5 * (-(ex3M ε * ε / (1 + ε))) * Real.cos (Real.log x) =
        -(ex3M ε / (1 + ε) * (1 + 5 * ε * Real.cos (Real.log x))) := by ring
    rw [heq, neg_nonpos]
    exact mul_nonneg (div_nonneg hm_pos.le h1ε.le) hinner
  have hf1 : ex3F ε 1 = 0 := by
    rw [ex3F_apply, Real.sqrt_one, Real.log_one, Real.cos_zero]
    field_simp [h1ε.ne']
    ring
  have hf_c4 : ContDiffOn ℝ 4 (ex3F ε) (Set.Ioi 0) := by
    rw [hf_eq]
    exact ((contDiffOn_const.mul contDiffOn_id).add contDiffOn_const).add
      (contDiffOn_sqrt_mul_cos_log _ _ 4)
  have hf_d2 : ∀ x > 0, x ^ 2 * deriv (deriv (ex3F ε)) x = ex3Ell ε x := by
    intro x hx
    rw [hf_eq, secondDeriv_affine_add_sqrt_mul_cos_log _ _ _ _ hx, ex3Ell_apply]
    have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
    have hx_ne : x ≠ 0 := hx.ne'
    have hsq_ne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
    calc x ^ 2 * (-(1 / (4 * x * Real.sqrt x)) *
            (-(ex3M ε / (1 + ε)) + 5 * (-(ex3M ε * ε / (1 + ε))) * Real.cos (Real.log x)))
        = ex3M ε * (x / Real.sqrt x) / (4 * (1 + ε)) * (1 + 5 * ε * Real.cos (Real.log x)) := by
          field_simp [hx_ne, hsq_ne, h1ε.ne']; ring
      _ = ex3M ε * ((Real.sqrt x * Real.sqrt x) / Real.sqrt x) / (4 * (1 + ε)) *
            (1 + 5 * ε * Real.cos (Real.log x)) := by rw [hsq]
      _ = ex3M ε * Real.sqrt x / (4 * (1 + ε)) * (1 + 5 * ε * Real.cos (Real.log x)) := by
          field_simp [hsq_ne]
  have hf_dm : InformationTheory.fDivMax (ex3F ε) = ENNReal.ofReal (ex3M ε) := by
    have hf_ioi : ConvexOn ℝ (Set.Ioi 0) (ex3F ε) :=
      hf_cvx.subset (Set.Ioi_subset_Ici le_rfl) (convex_Ioi 0)
    have hf0 : Tendsto (ex3F ε) (𝓝[>] 0) (𝓝 (ex3M ε)) := by
      have h0 : ex3F ε 0 = ex3M ε := by simp [ex3F_apply]
      rw [← h0]
      exact (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hL : Tendsto (fun t : ℝ ↦ ex3F ε t / t) atTop (𝓝 0) := by
      rw [hf_eq]
      exact tendsto_affine_add_sqrt_mul_cos_log_div 0 (ex3M ε)
        (-(ex3M ε / (1 + ε))) (-(ex3M ε * ε / (1 + ε)))
    simpa using InformationTheory.fDivMax_eq_of_tendsto hf_ioi hf1 hf0 hL
  exact ⟨hf_cvx, hf1, hf_c4, hf_d2, hf_dm⟩

/-- **Example 3**: for $\epsilon \in (0, \frac{1}{25})$, the pair
$\bigl(\frac{1}{2}\log\bigl(\frac{1+x}{1-x}\bigr), f_\epsilon\bigr)$ is
divergence-subadditive. -/
theorem isDivergenceSubadditive_ex3 {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 25)) :
    IsDivergenceSubadditive.{u}
      (fun x ↦ (1 / 2 : ℝ) * Real.log ((1 + x) / (1 - x))) (ex3F ε) := by
  let u : ℝ → ℝ := fun t ↦ 1 - t ^ 2 / 1 ^ 2
  obtain ⟨hm_pos, hm_lt, _⟩ := ex3M_pos_lt_one hε
  obtain ⟨hf_cvx, hf1, hf_c4, hf_d2, hf_dm⟩ := ex3F_spec hε
  have hu_conc : ConcaveOn ℝ (Set.Ico 0 1) u := by
    refine ⟨convex_Ico 0 1, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [u, one_pow, div_one, smul_eq_mul]
    have hb' : b = 1 - a := by linarith
    have hdiff : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
      rw [hb']; ring
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]
  have hu_anti : AntitoneOn u (Set.Ico 0 1) :=
    fun _ hx _ hy _ ↦ by dsimp [u]; simp only [one_pow, div_one]; nlinarith [hx.1, hy.1]
  have hu_pos : ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 < u t :=
    fun t ht ↦ by dsimp [u]; simp only [one_pow, div_one]; nlinarith [ht.1, ht.2]
  have htend : Tendsto (integralInvTransform u) (𝓝[<] 1) atTop := by
    have hev : integralInvTransform u =ᶠ[𝓝[<] 1] ex3G 1 := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
      exact integralInvTransform_ex3U zero_lt_one ⟨hx.1.le, hx.2⟩
    exact (tendsto_ex3G_atTop zero_lt_one).congr' hev.symm
  have hDm_pos : 0 < InformationTheory.fDivMax (ex3F ε) := by
    rw [hf_dm]; exact ENNReal.ofReal_pos.mpr hm_pos
  have hDm_lt : InformationTheory.fDivMax (ex3F ε) < ENNReal.ofReal 1 := by
    rw [hf_dm]; exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hm_lt
  have hγ_pos : 0 < ex3Gamma ε := by
    rw [ex3Gamma_apply]; exact div_pos (by linarith) (by positivity)
  have hg_mem : (fun x ↦ x ^ 2 * deriv (deriv (ex3F ε)) x) ∈ TClassGammaNeg (ex3Gamma ε) := by
    refine tClassGammaNeg_congr (ex3Ell_mem_tClassGammaNeg hε) fun x hx ↦ ?_
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · simp [ex3Ell_apply]
    · exact (hf_d2 x hx_pos).symm
  have hγ_ge :
      let G := integralInvTransform u
      let m := (InformationTheory.fDivMax (ex3F ε)).toReal
      let GInv := Function.invFunOn G (Set.Ico 0 1)
      (2 * m - GInv (2 * G m)) / m ^ 2 ≤ ex3Gamma ε := by
    intro G m GInv
    have hm_val : m = ex3M ε := by dsimp only [m]; rw [hf_dm, ENNReal.toReal_ofReal hm_pos.le]
    let w : ℝ := 2 * m / (m ^ 2 + 1)
    have hw_mem : w ∈ Set.Ico (0 : ℝ) 1 := by
      dsimp only [w]
      rw [hm_val]
      refine ⟨div_nonneg (by linarith) (by positivity), (div_lt_one (by positivity)).mpr ?_⟩
      nlinarith [sq_pos_of_pos (sub_pos.mpr hm_lt)]
    have hm_mem : m ∈ Set.Ico (0 : ℝ) 1 := ⟨hm_val ▸ hm_pos.le, hm_val ▸ hm_lt⟩
    have hGw : G w = 2 * G m := by
      dsimp only [G, u]
      rw [integralInvTransform_ex3U zero_lt_one hw_mem,
        integralInvTransform_ex3U zero_lt_one hm_mem, ex3G_apply, ex3G_apply]
      have hm1 : 0 < 1 - m := sub_pos.mpr hm_mem.2
      have hm2 : 0 < m ^ 2 + 1 := by positivity
      have h1w : 1 + w = (1 + m) ^ 2 / (m ^ 2 + 1) := by
        dsimp only [w]; field_simp [hm2.ne']; ring
      have hmw : 1 - w = (1 - m) ^ 2 / (m ^ 2 + 1) := by
        dsimp only [w]; field_simp [hm2.ne']; ring
      have hquot : (1 + w) / (1 - w) = ((1 + m) / (1 - m)) ^ 2 := by
        rw [h1w, hmw]; field_simp [hm2.ne', hm1.ne']
      rw [hquot, Real.log_pow]
      ring
    have hsm : StrictMonoOn G (Set.Ico 0 1) := by
      intro a ha b hb hab
      dsimp only [G, u]
      rw [integralInvTransform_ex3U zero_lt_one ha, integralInvTransform_ex3U zero_lt_one hb,
        ex3G_apply, ex3G_apply]
      refine mul_lt_mul_of_pos_left
        (Real.log_lt_log (div_pos (by linarith [ha.1]) (by linarith [ha.2])) ?_) (by norm_num)
      rw [div_lt_div_iff₀ (by linarith [ha.2]) (by linarith [hb.2])]
      nlinarith
    have hGInv : GInv (2 * G m) = w := by
      rw [← hGw]
      exact hsm.injOn.bijOn_image.invOn_invFunOn.1 hw_mem
    rw [hGInv]
    dsimp only [w]
    rw [hm_val, ex3Gamma_apply]
    have hm2 : ex3M ε ^ 2 + 1 ≠ 0 := by positivity
    refine le_of_eq ?_
    field_simp [hm_pos.ne', hm2]
    ring
  have hsub := (isDivergenceSubadditive_convex_of_TClassNeg_Ico zero_lt_one hu_conc hu_anti hu_pos
    htend hf_cvx hf1 hf_c4 hDm_pos hDm_lt hγ_pos hg_mem hγ_ge).2
  refine isDivergenceSubadditive_congr_fDivDomain hDm_pos ?_ hsub
  intro x hx
  have hx_ico : x ∈ Set.Ico (0 : ℝ) 1 := by
    rw [mem_fDivDomain_iff, hf_dm, ENNReal.ofReal_lt_ofReal_iff hm_pos] at hx
    exact ⟨hx.1, hx.2.trans hm_lt⟩
  have hev := integralInvTransform_ex3U zero_lt_one hx_ico
  dsimp only [u] at hev ⊢
  rw [hev, ex3G_apply]

end Example3

/-! ### Example 4: Non-Convex, Non-Concave Transform ($\label{neither:conv:1}$) -/

section Example4

/-- Weight $u(x) = 4 - (x - 1)^2$ on $[0, 3)$ in Example 4. -/
def ex4U (x : ℝ) : ℝ :=
  4 - (x - 1) ^ 2

/-- Function-level definitional unfolding of `ex4U`. -/
theorem ex4U_def : ex4U = fun x ↦ 4 - (x - 1) ^ 2 := by rfl

/-- Pointwise evaluation of `ex4U`. -/
@[simp] theorem ex4U_apply (x : ℝ) : ex4U x = 4 - (x - 1) ^ 2 := by rfl

/-- Transform $G(x) = \frac{1}{4}\log\left(\frac{3(1 + x)}{3 - x}\right)$ in Example 4. -/
noncomputable def ex4G (x : ℝ) : ℝ :=
  (1 / 4) * Real.log (3 * (1 + x) / (3 - x))

/-- Function-level definitional unfolding of `ex4G`. -/
theorem ex4G_def : ex4G = fun x ↦ (1 / 4) * Real.log (3 * (1 + x) / (3 - x)) := by rfl

/-- Pointwise evaluation of `ex4G`. -/
@[simp] theorem ex4G_apply (x : ℝ) : ex4G x = (1 / 4) * Real.log (3 * (1 + x) / (3 - x)) := by rfl

/-- Evaluation `integralInvTransform ex4U x = ex4G x` for `x ∈ [0, 3)`. -/
theorem integralInvTransform_ex4U {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 3) :
    integralInvTransform ex4U x = ex4G x := by
  rw [integralInvTransform_apply]
  have hd : ∀ t ∈ Set.uIcc 0 x, HasDerivAt ex4G (ex4U t)⁻¹ t := by
    intro t ht
    rw [Set.uIcc_of_le hx.1] at ht
    have hpt : 0 < 1 + t := by linarith [ht.1]
    have hmt : 0 < 3 - t := by linarith [ht.2, hx.2]
    have hu_fac : ex4U t = (1 + t) * (3 - t) := by rw [ex4U_apply]; ring
    have hdiv : HasDerivAt (fun s : ℝ ↦ 3 * (1 + s) / (3 - s)) (12 / (3 - t) ^ 2) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ 3 * (1 + s)) 3 t := by
        simpa using ((hasDerivAt_id t).const_add 1).const_mul 3
      have h2 : HasDerivAt (fun s : ℝ ↦ 3 - s) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub 3
      refine (h1.div h2 hmt.ne').congr_deriv ?_
      field_simp [hmt.ne']; ring
    have hlog := (hdiv.log (div_pos (by linarith) hmt).ne').const_mul (1 / 4 : ℝ)
    refine hlog.congr_deriv ?_
    rw [hu_fac]
    field_simp [hpt.ne', hmt.ne']
    ring
  have hint : IntervalIntegrable (fun t : ℝ ↦ (ex4U t)⁻¹) volume 0 x := by
    have hcont : ContinuousOn (fun t : ℝ ↦ (ex4U t)⁻¹) (Set.Ico 0 3) :=
      ContinuousOn.inv₀ (continuousOn_const.sub ((continuousOn_id.sub continuousOn_const).pow 2))
        fun t ht ↦ by rw [ex4U_apply]; nlinarith [ht.1, ht.2]
    refine (hcont.mono fun t ht ↦ ?_).intervalIntegrable
    rw [Set.uIcc_of_le hx.1] at ht
    exact ⟨ht.1, ht.2.trans_lt hx.2⟩
  have h0 : ex4G 0 = 0 := by simp [ex4G_apply]
  simpa [h0] using intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint

/-- Divergence of `ex4G` to `+∞` as `x → 3⁻`. -/
theorem tendsto_ex4G_atTop : Tendsto ex4G (𝓝[<] 3) atTop := by
  have hev : ex4G =ᶠ[𝓝[<] 3] fun x : ℝ ↦ (1 / 4 : ℝ) * Real.log ((3 * (1 + x)) * (3 - x)⁻¹) := by
    filter_upwards [self_mem_nhdsWithin] with x _
    simp only [ex4G_apply, div_eq_mul_inv]
  refine Filter.Tendsto.congr' hev.symm ?_
  have hnum : Tendsto (fun x : ℝ ↦ 3 * (1 + x)) (𝓝[<] 3) (𝓝 12) :=
    (((continuousAt_const.add continuousAt_id).const_mul 3).tendsto.mono_left
      nhdsWithin_le_nhds).trans_eq (by norm_num)
  have hden : Tendsto (fun x : ℝ ↦ 3 - x) (𝓝[<] 3) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((continuousAt_const.sub continuousAt_id).tendsto.mono_left
        nhdsWithin_le_nhds).trans_eq (by norm_num))
      (eventually_nhdsWithin_of_forall fun _ hx ↦ sub_pos.mpr hx)
  have hquot : Tendsto (fun x : ℝ ↦ (3 * (1 + x)) * (3 - x)⁻¹) (𝓝[<] 3) atTop :=
    hnum.pos_mul_atTop (by norm_num) (tendsto_inv_nhdsGT_zero.comp hden)
  exact (Real.tendsto_log_atTop.comp hquot).const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 4)

/-- `ex4G` is neither convex nor concave on `[0, 3)`. -/
theorem ex4G_neither_convex_nor_concave :
    ¬ ConvexOn ℝ (Set.Ico (0 : ℝ) 3) ex4G ∧ ¬ ConcaveOn ℝ (Set.Ico (0 : ℝ) 3) ex4G := by
  constructor
  · intro hcvx
    have hcomb := hcvx.2 (by norm_num : (0 : ℝ) ∈ Set.Ico 0 3) (by norm_num : (1 : ℝ) ∈ Set.Ico 0 3)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul, ex4G_apply] at hcomb
    rw [show (1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * 1 = 1 / 2 by norm_num,
      show 3 * (1 + (0 : ℝ)) / (3 - 0) = 1 by norm_num,
      show 3 * (1 + (1 : ℝ)) / (3 - 1) = 3 by norm_num,
      show 3 * (1 + (1 / 2 : ℝ)) / (3 - 1 / 2) = 9 / 5 by norm_num,
      Real.log_one] at hcomb
    have hlog : Real.log 3 < 2 * Real.log (9 / 5) := by
      rw [← Real.log_rpow (by norm_num : (0 : ℝ) < 9 / 5) 2]
      exact Real.log_lt_log (by norm_num) (by norm_num)
    linarith
  · intro hconc
    have hcomb := hconc.2 (by norm_num : (1 : ℝ) ∈ Set.Ico 0 3)
      (by norm_num : (2 : ℝ) ∈ Set.Ico 0 3)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul, ex4G_apply] at hcomb
    rw [show (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * 2 = 3 / 2 by norm_num,
      show 3 * (1 + (1 : ℝ)) / (3 - 1) = 3 by norm_num,
      show 3 * (1 + (2 : ℝ)) / (3 - 2) = 9 by norm_num,
      show 3 * (1 + (3 / 2 : ℝ)) / (3 - 3 / 2) = 5 by norm_num] at hcomb
    have hlog : 2 * Real.log 5 < Real.log 3 + Real.log 9 := by
      rw [← Real.log_mul (by norm_num) (by norm_num),
        ← Real.log_rpow (by norm_num : (0 : ℝ) < 5) 2]
      exact Real.log_lt_log (by norm_num) (by norm_num)
    linarith

private lemma ex4G_strictMonoOn : StrictMonoOn ex4G (Set.Ico (0 : ℝ) 3) := by
  intro a ha b hb hab
  simp only [ex4G_apply]
  refine mul_lt_mul_of_pos_left
    (Real.log_lt_log (div_pos (by linarith [ha.1]) (by linarith [ha.2])) ?_) (by norm_num)
  rw [div_lt_div_iff₀ (by linarith [ha.2]) (by linarith [hb.2])]
  nlinarith

/-- Explicit formula for `G⁻¹(2 G(x))` and `(2 x - G⁻¹(2 G(x))) / x^2` on `[0, 3)` in
Example 4. -/
theorem ex4_inv_two_mul_formula {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 3) :
    let GInv := Function.invFunOn ex4G (Set.Ico 0 3)
    GInv (2 * ex4G x) = 2 * x * (3 + x) / (x ^ 2 + 3) ∧
      (0 < x → (2 * x - GInv (2 * ex4G x)) / x ^ 2 = 2 * (x - 1) / (x ^ 2 + 3)) := by
  intro GInv
  let y : ℝ := 2 * x * (3 + x) / (x ^ 2 + 3)
  have hx2_pos : 0 < x ^ 2 + 3 := by positivity
  have hy_mem : y ∈ Set.Ico (0 : ℝ) 3 := by
    refine ⟨div_nonneg (by nlinarith [hx.1]) hx2_pos.le, (div_lt_iff₀ hx2_pos).mpr ?_⟩
    nlinarith [sq_pos_of_pos (sub_pos.mpr hx.2)]
  have hGy : ex4G y = 2 * ex4G x := by
    simp only [ex4G_apply]
    have hx3 : 0 < 3 - x := sub_pos.mpr hx.2
    have h1y : 3 * (1 + y) = 9 * (1 + x) ^ 2 / (x ^ 2 + 3) := by
      dsimp only [y]; field_simp [hx2_pos.ne']; ring
    have h3y : 3 - y = (3 - x) ^ 2 / (x ^ 2 + 3) := by
      dsimp only [y]; field_simp [hx2_pos.ne']; ring
    have hquot : 3 * (1 + y) / (3 - y) = (3 * (1 + x) / (3 - x)) ^ 2 := by
      rw [h1y, h3y]; field_simp [hx2_pos.ne', hx3.ne']; ring
    rw [hquot, Real.log_pow]
    ring
  have hinv : GInv (2 * ex4G x) = y := by
    rw [← hGy]
    exact ex4G_strictMonoOn.injOn.bijOn_image.invOn_invFunOn.1 hy_mem
  refine ⟨hinv, fun hx_pos ↦ ?_⟩
  rw [hinv]
  dsimp only [y]
  field_simp [hx_pos.ne', hx2_pos.ne']
  ring

/-- **Example 4**: for $\epsilon \in (0, \frac{1}{25})$, the pair
$\bigl(\frac{1}{4}\log\bigl(\frac{3(1 + x)}{3 - x}\bigr), f_\epsilon\bigr)$ is
divergence-subadditive, despite $G$ being neither convex nor concave on $[0, 3)$. -/
theorem isDivergenceSubadditive_ex4 {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 25)) :
    IsDivergenceSubadditive.{u} ex4G (ex3F ε) := by
  obtain ⟨hm_pos, hm_lt, _⟩ := ex3M_pos_lt_one hε
  obtain ⟨hf_cvx, hf1, hf_c4, hf_d2, hf_dm⟩ := ex3F_spec hε
  have hu_conc : ConcaveOn ℝ (Set.Ioo 0 3) ex4U := by
    refine ⟨convex_Ioo 0 3, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [ex4U_apply, smul_eq_mul]
    have hb' : b = 1 - a := by linarith
    have hdiff : a * (x - 1) ^ 2 + b * (y - 1) ^ 2 - (a * x + b * y - 1) ^ 2 =
        a * b * (x - y) ^ 2 := by
      rw [hb']; ring
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]
  have hu_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 3, 0 < ex4U t :=
    fun t ht ↦ by rw [ex4U_apply]; nlinarith [ht.1, ht.2]
  have hu_int : ∀ x ∈ Set.Ico (0 : ℝ) 3, IntervalIntegrable (fun t ↦ (ex4U t)⁻¹) volume 0 x := by
    intro x hx
    have hcont : ContinuousOn (fun t : ℝ ↦ (ex4U t)⁻¹) (Set.Ico 0 3) :=
      ContinuousOn.inv₀ (continuousOn_const.sub ((continuousOn_id.sub continuousOn_const).pow 2))
        fun t ht ↦ by rw [ex4U_apply]; nlinarith [ht.1, ht.2]
    refine (hcont.mono fun t ht ↦ ?_).intervalIntegrable
    rw [Set.uIcc_of_le hx.1] at ht
    exact ⟨ht.1, ht.2.trans_lt hx.2⟩
  have htend : Tendsto (integralInvTransform ex4U) (𝓝[<] 3) atTop := by
    have hev : integralInvTransform ex4U =ᶠ[𝓝[<] 3] ex4G := by
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 3)] with x hx
      exact integralInvTransform_ex4U ⟨hx.1.le, hx.2⟩
    exact tendsto_ex4G_atTop.congr' hev.symm
  have hDm_pos : 0 < InformationTheory.fDivMax (ex3F ε) := by
    rw [hf_dm]; exact ENNReal.ofReal_pos.mpr hm_pos
  have hDm_lt : InformationTheory.fDivMax (ex3F ε) < ENNReal.ofReal 3 := by
    rw [hf_dm]; exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by linarith)
  let γ : ℝ := (1 + ε) * (1 - 25 * ε) / (ex3M ε * (1 + 5 * ε) ^ 2)
  have h1ε : 0 < 1 + ε := by linarith [hε.1]
  have h15ε : 0 < 1 + 5 * ε := by linarith [hε.1]
  have h125ε : 0 < 1 - 25 * ε := by linarith [hε.2]
  have hγ_pos : 0 < γ := by positivity
  have hγ_mem : (fun x ↦ x ^ 2 * deriv (deriv (ex3F ε)) x) ∈ TClassGammaNeg γ := by
    have hEll : ex3Ell ε ∈ TClassGammaNeg γ := by
      refine ex3Ell_mem_tClassGammaNeg_of_le hε (le_of_eq ?_)
      dsimp only [γ]
      rw [div_mul_eq_mul_div, mul_comm (ex3M ε), mul_div_mul_right _ _ hm_pos.ne']
    refine tClassGammaNeg_congr hEll fun x hx ↦ ?_
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · simp [ex3Ell_apply]
    · exact (hf_d2 x hx_pos).symm
  have hγ_ge :
      let G := integralInvTransform ex4U
      let m := (InformationTheory.fDivMax (ex3F ε)).toReal
      let GInv := Function.invFunOn G (Set.Ico 0 3)
      (2 * m - GInv (2 * G m)) / m ^ 2 ≤ γ := by
    intro G m GInv
    have hm_val : m = ex3M ε := by dsimp only [m]; rw [hf_dm, ENNReal.toReal_ofReal hm_pos.le]
    have hm_mem : m ∈ Set.Ico (0 : ℝ) 3 := ⟨hm_val ▸ hm_pos.le, hm_val ▸ by linarith⟩
    let y : ℝ := 2 * m * (3 + m) / (m ^ 2 + 3)
    have hm2_pos : 0 < m ^ 2 + 3 := by positivity
    have hy_mem : y ∈ Set.Ico (0 : ℝ) 3 := by
      refine ⟨div_nonneg (by nlinarith [hm_mem.1]) hm2_pos.le, (div_lt_iff₀ hm2_pos).mpr ?_⟩
      nlinarith [sq_pos_of_pos (sub_pos.mpr hm_mem.2)]
    have hGm_eq : G m = ex4G m := integralInvTransform_ex4U hm_mem
    have hGy_eq : G y = ex4G y := integralInvTransform_ex4U hy_mem
    have hGy : ex4G y = 2 * ex4G m := by
      have hm_lt3 : 0 < 3 - m := sub_pos.mpr hm_mem.2
      simp only [ex4G_apply]
      have h1y : 3 * (1 + y) = 9 * (1 + m) ^ 2 / (m ^ 2 + 3) := by
        dsimp only [y]; field_simp [hm2_pos.ne']; ring
      have h3y : 3 - y = (3 - m) ^ 2 / (m ^ 2 + 3) := by
        dsimp only [y]; field_simp [hm2_pos.ne']; ring
      have hquot : 3 * (1 + y) / (3 - y) = (3 * (1 + m) / (3 - m)) ^ 2 := by
        rw [h1y, h3y]; field_simp [hm2_pos.ne', hm_lt3.ne']; ring
      rw [hquot, Real.log_pow]
      ring
    have hsm : StrictMonoOn G (Set.Ico 0 3) := by
      intro a ha b hb hab
      dsimp only [G]
      rw [integralInvTransform_ex4U ha, integralInvTransform_ex4U hb]
      exact ex4G_strictMonoOn ha hb hab
    have hGInv : GInv (2 * G m) = y := by
      rw [hGm_eq, ← hGy, ← hGy_eq]
      exact hsm.injOn.bijOn_image.invOn_invFunOn.1 hy_mem
    have hval : (2 * m - GInv (2 * G m)) / m ^ 2 = 2 * (m - 1) / (m ^ 2 + 3) := by
      rw [hGInv]
      dsimp only [y]
      have hm_pos' : 0 < m := hm_val ▸ hm_pos
      field_simp [hm_pos'.ne', hm2_pos.ne']
      ring
    rw [hval, hm_val]
    have hneg : 2 * (ex3M ε - 1) / (ex3M ε ^ 2 + 3) < 0 :=
      div_neg_of_neg_of_pos (by linarith) (by positivity)
    linarith
  have hsub := isDivergenceSubadditive_of_TClassNeg_Ico (by norm_num : (0 : ℝ) < 3) hu_conc hu_pos
    hu_int htend hf_cvx hf1 (hf_c4.of_le (by norm_num)) hDm_pos hDm_lt hγ_pos hγ_mem hγ_ge
  refine isDivergenceSubadditive_congr_fDivDomain hDm_pos ?_ hsub
  intro x hx
  have hx_ico : x ∈ Set.Ico (0 : ℝ) 3 := by
    rw [mem_fDivDomain_iff, hf_dm, ENNReal.ofReal_lt_ofReal_iff hm_pos] at hx
    exact ⟨hx.1, by linarith [hx.2, hm_lt]⟩
  exact integralInvTransform_ex4U hx_ico

end Example4

end Papers.arxiv_2610_21231
