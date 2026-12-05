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

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2610_21231.VariationalCriteria

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Variational Example 2 and Oscillatory Calculus Helpers (`ex:con:hh`)

Formalization of Example 2 from *On the
Subadditivity of Mutual $f$-Information* (`arXiv:2610.21231v1`), together with shared
divergence-subadditivity congruence, $\mathcal{T}_\gamma / \mathcal{T}_\gamma^-$ congruence,
and oscillatory calculus lemmas reused by Examples 3 and 4 (`VariationalLogExamples`), proved
completely under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_21231.ex2ATilde`, `ex2Theta`, `ex2Gamma`, `ex2Ell`, `ex2F`: parameters and
  generators for Example 2.
* `Papers.arxiv_2610_21231.ex2_p_eq_one_empty`: witness showing $(\frac{1}{5}, \Theta_1] =
  \emptyset$ at $p = 1$.
* `Papers.arxiv_2610_21231.ex2_atilde_eq_five_witness`, `ex2Theta_eq_paper`: witness at
  $p_0 = 1 / \log_2 3$ showing $\widetilde{a}_{p_0} = 5$ hits the removable singularity of the
  raw expression while `ex2Theta p₀ = 5 / 17` continuously extends it.
* `Papers.arxiv_2610_21231.ex2Ell_mem_tClassGamma`,
  `Papers.arxiv_2610_21231.ex2Ell_neither_concave_nor_convex`,
  `Papers.arxiv_2610_21231.ex2F_fDivMax_eq`,
  `Papers.arxiv_2610_21231.isDivergenceSubadditive_ex2`: full verification of Example 2.

## Source correspondence

* `For_ITW2_cleanedup.tex` (`arXiv:2610.21231v1`):
  `\label{ex:con:hh}`, `\label{ex:con:hh:p}`.

## Formalization Notes

* In Example 2, the text states $0 < p \le 1$, but at $p = 1$ we have
  $\widetilde{a}_1 = 0$, $\Theta_1 = \frac{1}{5}$, and $(\frac{1}{5}, \Theta_1] = \emptyset$
  (`ex2_p_eq_one_empty`), and at $p = 1 / \log_2 3 \in (0, 1)$ we have $\widetilde{a}_p = 5$
  where the raw fraction $(-12 - \widetilde{a}_p + \sqrt{24\widetilde{a}_p + 169}) /
  (5 - \widetilde{a}_p)$ has a removable $0/0$ singularity (`ex2_atilde_eq_five_witness`).
-/

public section

universe u

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2610_21231

section SharedHelpers

/-- Transport `IsDivergenceSubadditive` across transforms agreeing on `fDivDomain f`. -/
theorem isDivergenceSubadditive_congr_fDivDomain {G₁ G₂ f : ℝ → ℝ}
    (hPos : 0 < InformationTheory.fDivMax f) (hEq : Set.EqOn G₁ G₂ (fDivDomain f))
    (h1 : IsDivergenceSubadditive.{u} G₁ f) : IsDivergenceSubadditive.{u} G₂ f := by
  have hAdm1 := h1.isAdmissiblePair
  have h0_mem : (0 : ℝ) ∈ fDivDomain f := zero_mem_fDivDomain_of_pos hPos
  have hAdm2 : IsAdmissiblePair G₂ f := by
    refine (isAdmissiblePair_iff G₂ f).mpr ⟨hAdm1.convexOn, hAdm1.map_one, ?_, ?_, ?_⟩
    · rw [← hEq h0_mem, hAdm1.map_zero]
    · exact hAdm1.monotoneOn.congr hEq
    · intro x hx
      rw [← hEq hx]
      exact hAdm1.nonneg hx
  refine (isDivergenceSubadditive_iff G₂ f).mpr ⟨hAdm2, ?_⟩
  intro α β _ _ _ _ _ _ qY rY qZ rZ hqY hqZ
  have hqYZ : ∀ p : α × β, (rY.prod rZ) p = 0 → (qY.prod qZ) p = 0 := by
    rintro ⟨y, z⟩ hp
    simp only [PMF.prod_apply, mul_eq_zero] at hp ⊢
    exact hp.elim (fun hy ↦ Or.inl (hqY y hy)) (fun hz ↦ Or.inr (hqZ z hz))
  have hmY := toReal_fDiv_PMF_mem_fDivDomain hAdm1.convexOn hAdm1.map_one hPos hqY
  have hmZ := toReal_fDiv_PMF_mem_fDivDomain hAdm1.convexOn hAdm1.map_one hPos hqZ
  have hmYZ := toReal_fDiv_PMF_mem_fDivDomain hAdm1.convexOn hAdm1.map_one hPos hqYZ
  have hle := h1.le qY rY qZ rZ hqY hqZ
  simp only [variationalGFDiv_def] at hle ⊢
  rwa [hEq hmYZ, hEq hmY, hEq hmZ] at hle

/-- Congruence of `TClassGamma γ` under equality on `[0, ∞)`. -/
theorem tClassGamma_congr {γ : ℝ} {g₁ g₂ : ℝ → ℝ}
    (hg1 : g₁ ∈ TClassGamma γ) (hEq : Set.EqOn g₁ g₂ (Set.Ici 0)) :
    g₂ ∈ TClassGamma γ := by
  rw [mem_tClassGamma_iff] at hg1 ⊢
  refine ⟨hg1.1.congr (fun _ hx ↦ (hEq (Set.Ioi_subset_Ici le_rfl hx)).symm),
    fun x hx ↦ ?_, fun x hx α hα ↦ ?_⟩
  · rw [← hEq hx]
    exact hg1.2.1 x hx
  · have hev : g₁ =ᶠ[𝓝 x] g₂ :=
      Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx) fun _ ht ↦
        hEq (Set.Ioi_subset_Ici le_rfl ht)
    rw [← hev.deriv.deriv_eq, ← hEq hα.le, ← hEq (div_pos hx hα).le]
    exact hg1.2.2 x hx α hα

/-- Congruence of `TClassGammaNeg γ` under equality on `[0, ∞)`. -/
theorem tClassGammaNeg_congr {γ : ℝ} {g₁ g₂ : ℝ → ℝ}
    (hg1 : g₁ ∈ TClassGammaNeg γ) (hEq : Set.EqOn g₁ g₂ (Set.Ici 0)) :
    g₂ ∈ TClassGammaNeg γ := by
  rw [mem_tClassGammaNeg_iff] at hg1 ⊢
  refine ⟨hg1.1.congr (fun _ hx ↦ (hEq (Set.Ioi_subset_Ici le_rfl hx)).symm),
    fun x hx ↦ ?_, fun x hx α hα ↦ ?_⟩
  · rw [← hEq hx]
    exact hg1.2.1 x hx
  · have hev : g₁ =ᶠ[𝓝 x] g₂ :=
      Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx) fun _ ht ↦
        hEq (Set.Ioi_subset_Ici le_rfl ht)
    rw [← hev.deriv.deriv_eq, ← hEq hα.le, ← hEq (div_pos hx hα).le]
    exact hg1.2.2 x hx α hα

/-- Continuity on `ℝ` of `x ↦ √x * (a + b * cos (log x))`. -/
theorem continuous_sqrt_mul_cos_log (a b : ℝ) :
    Continuous (fun x : ℝ ↦ Real.sqrt x * (a + b * Real.cos (Real.log x))) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · rw [ContinuousAt, Real.sqrt_zero, zero_mul]
    have hbd : ∀ t : ℝ, ‖Real.sqrt t * (a + b * Real.cos (Real.log t))‖ ≤
        Real.sqrt t * (|a| + |b|) := by
      intro t
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg t)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg t)
      have hcos : |b * Real.cos (Real.log t)| ≤ |b| := by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg b) (Real.abs_cos_le_one _)
      exact (abs_add_le a _).trans (add_le_add le_rfl hcos)
    have htend : Tendsto (fun t : ℝ ↦ Real.sqrt t * (|a| + |b|)) (𝓝 0) (𝓝 0) := by
      simpa using (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.mul_const (|a| + |b|)
    exact squeeze_zero_norm hbd htend
  · exact Real.continuous_sqrt.continuousAt.mul
      (continuousAt_const.add (continuousAt_const.mul
        (Real.continuous_cos.continuousAt.comp (Real.continuousAt_log hx))))

/-- Smoothness on `(0, ∞)` of `x ↦ √x * (a + b * cos (log x))`. -/
theorem contDiffOn_sqrt_mul_cos_log (a b : ℝ) (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (fun x : ℝ ↦ Real.sqrt x * (a + b * Real.cos (Real.log x))) (Set.Ioi 0) := by
  have hsqrt : ContDiffOn ℝ n Real.sqrt (Set.Ioi 0) := by
    have hpow : ContDiffOn ℝ n (fun x : ℝ ↦ x ^ ((1 : ℝ) / 2)) (Set.Ioi 0) :=
      fun _ hx ↦ (Real.contDiffAt_rpow_const_of_ne (Set.mem_Ioi.mp hx).ne').contDiffWithinAt
    exact hpow.congr fun x _ ↦ Real.sqrt_eq_rpow x
  have hlog : ContDiffOn ℝ n Real.log (Set.Ioi 0) :=
    fun _ hx ↦ (Real.contDiffAt_log.mpr (Set.mem_Ioi.mp hx).ne').contDiffWithinAt
  exact hsqrt.mul
    (contDiffOn_const.add (contDiffOn_const.mul (Real.contDiff_cos.comp_contDiffOn hlog)))

private lemma hasDerivAt_sqrt_mul_cos_log (a b : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ Real.sqrt t * (a + b * Real.cos (Real.log t)))
      ((1 / (2 * Real.sqrt x)) *
        (a + b * Real.cos (Real.log x) + (-2 * b) * Real.sin (Real.log x))) x := by
  have hs : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x := Real.hasDerivAt_sqrt hx.ne'
  have hl : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx.ne'
  have hc : HasDerivAt (fun t : ℝ ↦ a + b * Real.cos (Real.log t))
      (b * (-Real.sin (Real.log x) * x⁻¹)) x := by
    simpa using (((Real.hasDerivAt_cos (Real.log x)).comp x hl).const_mul b).const_add a
  refine (hs.mul hc).congr_deriv ?_
  have hsq : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have hsq_sq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  field_simp [hx.ne', hsq]
  rw [hsq_sq]
  ring

private lemma hasDerivAt_half_inv_sqrt_mul_trig (a b c : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt
      (fun t : ℝ ↦
        (1 / (2 * Real.sqrt t)) * (a + b * Real.cos (Real.log t) + c * Real.sin (Real.log t)))
      (-(1 / (4 * x * Real.sqrt x)) *
        (a + (b - 2 * c) * Real.cos (Real.log x) + (c + 2 * b) * Real.sin (Real.log x))) x := by
  have heq :
      (fun t : ℝ ↦
        (1 / (2 * Real.sqrt t)) * (a + b * Real.cos (Real.log t) + c * Real.sin (Real.log t)))
      =ᶠ[𝓝 x]
      fun t : ℝ ↦ ((1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ))) *
        (a + b * Real.cos (Real.log t) + c * Real.sin (Real.log t)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
    have htr : (t : ℝ) > 0 := ht
    rw [one_div, mul_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg htr.le]
    ring
  have hpow : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ)))
      ((1 / 2 : ℝ) * (-(1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ) - 1))) x :=
    (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul (1 / 2 : ℝ)
  have hl : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx.ne'
  have hcos : HasDerivAt (fun t : ℝ ↦ b * Real.cos (Real.log t))
      (b * (-Real.sin (Real.log x) * x⁻¹)) x :=
    ((Real.hasDerivAt_cos (Real.log x)).comp x hl).const_mul b
  have hsin : HasDerivAt (fun t : ℝ ↦ c * Real.sin (Real.log t))
      (c * (Real.cos (Real.log x) * x⁻¹)) x :=
    ((Real.hasDerivAt_sin (Real.log x)).comp x hl).const_mul c
  refine ((hpow.mul ((hcos.const_add a).add hsin)).congr_of_eventuallyEq heq).congr_deriv ?_
  have hxm1 : x ^ (-(1 / 2 : ℝ) - 1) = (x * Real.sqrt x)⁻¹ := by
    rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num, Real.rpow_neg hx.le,
      Real.sqrt_eq_rpow, ← Real.rpow_one_add' hx.le (by norm_num : (1 : ℝ) + 1 / 2 ≠ 0)]
    norm_num
  have hxhalf : x ^ (-(1 / 2 : ℝ)) = (Real.sqrt x)⁻¹ := by
    rw [Real.rpow_neg hx.le, Real.sqrt_eq_rpow]
  rw [hxm1, hxhalf]
  have hsq : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  dsimp only [Pi.add_apply]
  field_simp [hx.ne', hsq]
  ring

/-- Second derivative of `t ↦ c₀ * t + c₁ + √t * (a + b * cos (log t))` at any `x > 0`. -/
theorem secondDeriv_affine_add_sqrt_mul_cos_log (c₀ c₁ a b : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (deriv (fun t : ℝ ↦ c₀ * t + c₁ + Real.sqrt t * (a + b * Real.cos (Real.log t)))) x =
      -(1 / (4 * x * Real.sqrt x)) * (a + 5 * b * Real.cos (Real.log x)) := by
  have hev :
      deriv (fun t : ℝ ↦ c₀ * t + c₁ + Real.sqrt t * (a + b * Real.cos (Real.log t))) =ᶠ[𝓝 x]
      fun t : ℝ ↦ c₀ + (1 / (2 * Real.sqrt t)) *
        (a + b * Real.cos (Real.log t) + (-2 * b) * Real.sin (Real.log t)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
    have hc : HasDerivAt (fun s : ℝ ↦ c₀ * s + c₁) c₀ t := by
      simpa using ((hasDerivAt_id t).const_mul c₀).add_const c₁
    exact (hc.add (hasDerivAt_sqrt_mul_cos_log a b ht)).deriv
  rw [hev.deriv_eq, ((hasDerivAt_half_inv_sqrt_mul_trig a b (-2 * b) hx).const_add c₀).deriv]
  ring

/-- Convexity on `[0, ∞)` of `t ↦ c₀ * t + c₁ + √t * (a + b * cos (log t))` whenever
`a + 5 * b * cos (log x) ≤ 0` for all `x > 0`. -/
theorem convexOn_affine_add_sqrt_mul_cos_log (c₀ c₁ a b : ℝ)
    (hnonpos : ∀ x > 0, a + 5 * b * Real.cos (Real.log x) ≤ 0) :
    ConvexOn ℝ (Set.Ici 0)
      (fun x : ℝ ↦ c₀ * x + c₁ + Real.sqrt x * (a + b * Real.cos (Real.log x))) := by
  have hcont : Continuous
      (fun x : ℝ ↦ c₀ * x + c₁ + Real.sqrt x * (a + b * Real.cos (Real.log x))) :=
    ((continuous_const.mul continuous_id).add continuous_const).add
      (continuous_sqrt_mul_cos_log a b)
  let f' : ℝ → ℝ := fun x ↦ c₀ + (1 / (2 * Real.sqrt x)) *
    (a + b * Real.cos (Real.log x) + (-2 * b) * Real.sin (Real.log x))
  let f'' : ℝ → ℝ := fun x ↦
    -(1 / (4 * x * Real.sqrt x)) * (a + 5 * b * Real.cos (Real.log x))
  refine convexOn_of_hasDerivWithinAt2_nonneg (f' := f') (f'' := f'')
    (convex_Ici 0) hcont.continuousOn ?_ ?_ ?_
  · rw [interior_Ici]
    intro x hx
    have hc : HasDerivAt (fun s : ℝ ↦ c₀ * s + c₁) c₀ x := by
      simpa using ((hasDerivAt_id x).const_mul c₀).add_const c₁
    exact (hc.add (hasDerivAt_sqrt_mul_cos_log a b hx)).hasDerivWithinAt
  · rw [interior_Ici]
    intro x hx
    have hd := (hasDerivAt_half_inv_sqrt_mul_trig a b (-2 * b) hx).const_add c₀
    refine (hd.congr_deriv ?_).hasDerivWithinAt
    dsimp only [f'']
    ring
  · rw [interior_Ici]
    intro x hx
    have hx' : 0 < x := hx
    dsimp only [f'']
    exact mul_nonneg_of_nonpos_of_nonpos
      (neg_nonpos.mpr (by positivity)) (hnonpos x hx')

/-- Asymptotic limit `(c₀ * t + c₁ + √t * (a + b * cos (log t))) / t → c₀` as `t → ∞`. -/
theorem tendsto_affine_add_sqrt_mul_cos_log_div (c₀ c₁ a b : ℝ) :
    Tendsto
      (fun t : ℝ ↦ (c₀ * t + c₁ + Real.sqrt t * (a + b * Real.cos (Real.log t))) / t)
      atTop (𝓝 c₀) := by
  have heq :
      (fun t : ℝ ↦ (c₀ * t + c₁ + Real.sqrt t * (a + b * Real.cos (Real.log t))) / t)
      =ᶠ[atTop]
      fun t : ℝ ↦ c₀ + c₁ * t⁻¹ + (a + b * Real.cos (Real.log t)) * t ^ (-(1 / 2 : ℝ)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hsr : Real.sqrt t / t = t ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow]
      nth_rw 2 [← Real.rpow_one t]
      rw [← Real.rpow_sub ht]
      norm_num
    calc (c₀ * t + c₁ + Real.sqrt t * (a + b * Real.cos (Real.log t))) / t
        = c₀ + c₁ * t⁻¹ + (a + b * Real.cos (Real.log t)) * (Real.sqrt t / t) := by
          field_simp [ht.ne']
      _ = c₀ + c₁ * t⁻¹ + (a + b * Real.cos (Real.log t)) * t ^ (-(1 / 2 : ℝ)) := by rw [hsr]
  refine Filter.Tendsto.congr' heq.symm ?_
  have hinv : Tendsto (fun t : ℝ ↦ c₁ * t⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul c₁
  have hrp : Tendsto (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)
  have hbd : Tendsto (fun t : ℝ ↦ (|a| + |b|) * t ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
    simpa using hrp.const_mul (|a| + |b|)
  have htrig :
      Tendsto (fun t : ℝ ↦ (a + b * Real.cos (Real.log t)) * t ^ (-(1 / 2 : ℝ)))
        atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hbd
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht.le (-(1 / 2 : ℝ)))]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg ht.le (-(1 / 2 : ℝ)))
    calc |a + b * Real.cos (Real.log t)|
        ≤ |a| + |b * Real.cos (Real.log t)| := abs_add_le _ _
      _ = |a| + |b| * |Real.cos (Real.log t)| := by rw [abs_mul]
      _ ≤ |a| + |b| * 1 := by gcongr; exact Real.abs_cos_le_one _
      _ = |a| + |b| := by rw [mul_one]
  simpa using (tendsto_const_nhds.add hinv).add htrig

/-- Nonnegativity of `g''(x)` at `x > 0` for a `C^2` convex function `g` on `(0, ∞)`. -/
theorem deriv2_nonneg_of_convexOn {g : ℝ → ℝ} (hg : ConvexOn ℝ (Set.Ioi 0) g)
    (hg_c2 : ContDiffOn ℝ 2 g (Set.Ioi 0)) {x : ℝ} (hx : 0 < x) :
    0 ≤ deriv (deriv g) x := by
  have hmono : MonotoneOn (deriv g) (Set.Ioi 0) := by
    intro a ha b hb hab
    have hda : DifferentiableAt ℝ g a :=
      (hg_c2.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioi.mem_nhds ha)
    have hdb : DifferentiableAt ℝ g b :=
      (hg_c2.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioi.mem_nhds hb)
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact (hg.deriv_le_slope ha hb hlt hda).trans (hg.slope_le_deriv ha hb hlt hdb)
  have hd2 : HasDerivAt (deriv g) (deriv (deriv g) x) x :=
    (((hg_c2.deriv_of_isOpen isOpen_Ioi (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableOn
      (by norm_num)).differentiableAt (isOpen_Ioi.mem_nhds hx)).hasDerivAt
  refine ge_of_tendsto hd2.tendsto_slope_zero_right ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh0 : 0 < h := hh
  rw [smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr hh0.le)
    (sub_nonneg.mpr (hmono hx (add_pos hx hh0) (by linarith)))

/-- Nonpositivity of `g''(x)` at `x > 0` for a `C^2` concave function `g` on `(0, ∞)`. -/
theorem deriv2_nonpos_of_concaveOn {g : ℝ → ℝ} (hg : ConcaveOn ℝ (Set.Ioi 0) g)
    (hg_c2 : ContDiffOn ℝ 2 g (Set.Ioi 0)) {x : ℝ} (hx : 0 < x) :
    deriv (deriv g) x ≤ 0 := by
  have hnn := deriv2_nonneg_of_convexOn hg.neg hg_c2.neg hx
  have hev : deriv (fun t ↦ -g t) = -deriv g := by
    ext t; exact deriv.neg
  change 0 ≤ deriv (deriv (-g)) x at hnn
  have hev2 : deriv (deriv (-g)) x = -deriv (deriv g) x := by
    change deriv (deriv (fun t ↦ -g t)) x = -deriv (deriv g) x
    rw [hev]
    exact deriv.neg
  linarith

end SharedHelpers

/-! ### Example 2: Concave Power Transform $G(x) = x^p$ ($\label{ex:con:hh}$) -/

section Example2

/-- Parameter $\widetilde{a}_p = 5(2^{1/p} - 2)$ in Example 2. -/
noncomputable def ex2ATilde (p : ℝ) : ℝ :=
  5 * ((2 : ℝ) ^ (1 / p) - 2)

/-- Function-level definitional unfolding of `ex2ATilde`. -/
theorem ex2ATilde_def (p : ℝ) : ex2ATilde p = 5 * ((2 : ℝ) ^ (1 / p) - 2) := by rfl

/-- Pointwise evaluation of `ex2ATilde`. -/
@[simp] theorem ex2ATilde_apply (p : ℝ) : ex2ATilde p = 5 * ((2 : ℝ) ^ (1 / p) - 2) := by rfl

/-- Upper threshold $\Theta_p$ in Example 2, written in rationalized form
`(5 + a~_p) / (12 + a~_p + sqrt(24 * a~_p + 169))` so the removable `0/0` singularity at
`a~_p = 5` is resolved continuously. -/
noncomputable def ex2Theta (p : ℝ) : ℝ :=
  (5 + ex2ATilde p) / (12 + ex2ATilde p + Real.sqrt (24 * ex2ATilde p + 169))

/-- Function-level definitional unfolding of `ex2Theta`. -/
theorem ex2Theta_def (p : ℝ) :
    ex2Theta p =
      (5 + ex2ATilde p) / (12 + ex2ATilde p + Real.sqrt (24 * ex2ATilde p + 169)) := by rfl

/-- Pointwise evaluation of `ex2Theta`. -/
@[simp] theorem ex2Theta_apply (p : ℝ) :
    ex2Theta p =
      (5 + ex2ATilde p) / (12 + ex2ATilde p + Real.sqrt (24 * ex2ATilde p + 169)) := by rfl

/-- Parameter $\gamma = \widetilde{a}_p / (20 + 4\epsilon)$ in Example 2. -/
noncomputable def ex2Gamma (p ε : ℝ) : ℝ :=
  ex2ATilde p / (20 + 4 * ε)

/-- Function-level definitional unfolding of `ex2Gamma`. -/
theorem ex2Gamma_def (p ε : ℝ) : ex2Gamma p ε = ex2ATilde p / (20 + 4 * ε) := by rfl

/-- Pointwise evaluation of `ex2Gamma`. -/
@[simp] theorem ex2Gamma_apply (p ε : ℝ) : ex2Gamma p ε = ex2ATilde p / (20 + 4 * ε) := by rfl

/-- Non-concave, non-convex function $\ell_\epsilon(x) = \sqrt{x}(1 + \epsilon \cos(\log x))$
in Example 2. -/
noncomputable def ex2Ell (ε x : ℝ) : ℝ :=
  Real.sqrt x * (1 + ε * Real.cos (Real.log x))

/-- Function-level definitional unfolding of `ex2Ell`. -/
theorem ex2Ell_def (ε : ℝ) :
    ex2Ell ε = fun x ↦ Real.sqrt x * (1 + ε * Real.cos (Real.log x)) := by rfl

/-- Pointwise evaluation of `ex2Ell`. -/
@[simp] theorem ex2Ell_apply (ε x : ℝ) :
    ex2Ell ε x = Real.sqrt x * (1 + ε * Real.cos (Real.log x)) := by rfl

/-- Convex divergence generator
$f_\epsilon(x) = (2 + \frac{2}{5}\epsilon)(\sqrt{x} - 1)^2 +
\frac{4}{5}\epsilon\sqrt{x}(1 - \cos(\log x))$ in Example 2. -/
noncomputable def ex2F (ε x : ℝ) : ℝ :=
  (2 + 2 / 5 * ε) * (Real.sqrt x - 1) ^ 2 + 4 / 5 * ε * Real.sqrt x * (1 - Real.cos (Real.log x))

/-- Function-level definitional unfolding of `ex2F`. -/
theorem ex2F_def (ε : ℝ) :
    ex2F ε = fun x ↦
      (2 + 2 / 5 * ε) * (Real.sqrt x - 1) ^ 2 +
        4 / 5 * ε * Real.sqrt x * (1 - Real.cos (Real.log x)) := by rfl

/-- Pointwise evaluation of `ex2F`. -/
@[simp] theorem ex2F_apply (ε x : ℝ) :
    ex2F ε x =
      (2 + 2 / 5 * ε) * (Real.sqrt x - 1) ^ 2 +
        4 / 5 * ε * Real.sqrt x * (1 - Real.cos (Real.log x)) := by rfl

private lemma ex2ATilde_gt_neg_five {p : ℝ} (hp : 0 < p) : -5 < ex2ATilde p := by
  have h1 : (1 : ℝ) < (2 : ℝ) ^ (1 / p) := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (div_pos zero_lt_one hp)
  rw [ex2ATilde_apply]
  linarith

private lemma ex2_radicand_pos {p : ℝ} (hp : 0 < p) : 0 < 24 * ex2ATilde p + 169 := by
  linarith [ex2ATilde_gt_neg_five hp]

private lemma ex2_denom_pos {p : ℝ} (hp : 0 < p) :
    0 < 12 + ex2ATilde p + Real.sqrt (24 * ex2ATilde p + 169) := by
  have ha := ex2ATilde_gt_neg_five hp
  have hs : 0 ≤ Real.sqrt (24 * ex2ATilde p + 169) := Real.sqrt_nonneg _
  linarith

/-- Agreement of `ex2Theta p` with the paper's formula
`(-12 - ex2ATilde p + sqrt(24 * ex2ATilde p + 169)) / (5 - ex2ATilde p)` whenever `p > 0` and
`ex2ATilde p ≠ 5`. -/
theorem ex2Theta_eq_paper {p : ℝ} (hp : 0 < p) (hne : ex2ATilde p ≠ 5) :
    ex2Theta p =
      (-12 - ex2ATilde p + Real.sqrt (24 * ex2ATilde p + 169)) / (5 - ex2ATilde p) := by
  rw [ex2Theta_apply]
  have hrad : 0 ≤ 24 * ex2ATilde p + 169 := (ex2_radicand_pos hp).le
  have hden : 12 + ex2ATilde p + Real.sqrt (24 * ex2ATilde p + 169) ≠ 0 :=
    (ex2_denom_pos hp).ne'
  have h5 : 5 - ex2ATilde p ≠ 0 := sub_ne_zero.mpr hne.symm
  rw [div_eq_div_iff hden h5]
  have hsq : Real.sqrt (24 * ex2ATilde p + 169) ^ 2 = 24 * ex2ATilde p + 169 :=
    Real.sq_sqrt hrad
  nlinarith

/-- Erratum witness at $p = 1$: $\widetilde{a}_1 = 0$, $\Theta_1 = \frac{1}{5}$, and the
permitted parameter interval $(\frac{1}{5}, \Theta_1]$ is empty. -/
theorem ex2_p_eq_one_empty :
    ex2ATilde 1 = 0 ∧ ex2Theta 1 = 1 / 5 ∧ Set.Ioc (1 / 5 : ℝ) (ex2Theta 1) = ∅ := by
  have ha : ex2ATilde 1 = 0 := by norm_num [ex2ATilde_apply]
  have hth : ex2Theta 1 = 1 / 5 := by
    rw [ex2Theta_apply, ha]
    have hs : Real.sqrt (24 * 0 + 169) = 13 := by
      rw [show (24 * 0 + 169 : ℝ) = 13 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hs]
    norm_num
  refine ⟨ha, hth, ?_⟩
  rw [hth]
  exact Set.Ioc_self (1 / 5 : ℝ)

/-- Witness at $p_0 = 1 / \log_2 3 \in (0, 1)$, where $\widetilde{a}_{p_0} = 5$ hits the
removable singularity of the raw paper formula while `ex2Theta p₀ = 5 / 17 ∈ (1 / 5, 1)`. -/
theorem ex2_atilde_eq_five_witness :
    let p₀ : ℝ := 1 / Real.logb 2 3
    p₀ ∈ Set.Ioo (0 : ℝ) 1 ∧ ex2ATilde p₀ = 5 ∧ ex2Theta p₀ = 5 / 17 ∧
      1 / 5 < ex2Theta p₀ ∧ ex2Theta p₀ < 1 := by
  intro p₀
  have hlog_gt : 1 < Real.logb 2 3 := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2) (by norm_num)
  have hp₀_pos : 0 < p₀ := one_div_pos.mpr (zero_lt_one.trans hlog_gt)
  have hp₀_lt : p₀ < 1 := (div_lt_one (zero_lt_one.trans hlog_gt)).mpr hlog_gt
  have h2pow : (2 : ℝ) ^ (1 / p₀) = 3 := by
    rw [show 1 / p₀ = Real.logb 2 3 by dsimp only [p₀]; rw [one_div_one_div]]
    exact Real.rpow_logb zero_lt_two (by norm_num) (by norm_num)
  have ha : ex2ATilde p₀ = 5 := by
    rw [ex2ATilde_apply, h2pow]
    norm_num
  have hth : ex2Theta p₀ = 5 / 17 := by
    rw [ex2Theta_apply, ha]
    have hs : Real.sqrt (24 * 5 + 169) = 17 := by
      rw [show (24 * 5 + 169 : ℝ) = 17 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hs]
    norm_num
  refine ⟨⟨hp₀_pos, hp₀_lt⟩, ha, hth, ?_, ?_⟩ <;> linarith

/-- Positivity of `ex2ATilde p` for `p ∈ (0, 1)`. -/
theorem ex2ATilde_pos_of_mem_Ioo {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) : 0 < ex2ATilde p := by
  have hpow : (2 : ℝ) < (2 : ℝ) ^ (1 / p) := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (one_lt_one_div hp.1 hp.2)
  rw [ex2ATilde_apply]
  linarith

/-- Lower bound `1 / 5 < ex2Theta p` for `p ∈ (0, 1)`. -/
theorem one_fifth_lt_ex2Theta_of_lt_one {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    1 / 5 < ex2Theta p := by
  have ha : 0 < ex2ATilde p := ex2ATilde_pos_of_mem_Ioo hp
  have hden : 0 < 12 + ex2ATilde p + Real.sqrt (24 * ex2ATilde p + 169) := ex2_denom_pos hp.1
  have hsq : Real.sqrt (24 * ex2ATilde p + 169) < 13 + 4 * ex2ATilde p := by
    rw [Real.sqrt_lt' (by linarith)]
    nlinarith
  rw [ex2Theta_apply, lt_div_iff₀ hden]
  linarith

/-- Upper bound `ex2Theta p < 1` for `p > 0`. -/
theorem ex2Theta_lt_one {p : ℝ} (hp : 0 < p) : ex2Theta p < 1 := by
  have hden : 0 < 12 + ex2ATilde p + Real.sqrt (24 * ex2ATilde p + 169) := ex2_denom_pos hp
  have hs : 0 ≤ Real.sqrt (24 * ex2ATilde p + 169) := Real.sqrt_nonneg _
  rw [ex2Theta_apply, div_lt_one hden]
  linarith

/-- Nonemptiness of `(1 / 5, ex2Theta p]` for `p ∈ (0, 1)`. -/
theorem ex2Theta_Ioc_nonempty {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    (Set.Ioc (1 / 5 : ℝ) (ex2Theta p)).Nonempty :=
  ⟨ex2Theta p, one_fifth_lt_ex2Theta_of_lt_one hp, le_rfl⟩

private lemma ex2_gamma_ineq {p ε : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hε : ε ∈ Set.Ioc (1 / 5 : ℝ) (ex2Theta p)) :
    (5 * ε - 1) / (4 * (1 - ε) ^ 2) ≤ ex2Gamma p ε := by
  set a := ex2ATilde p
  set θ := ex2Theta p
  set s := Real.sqrt (24 * a + 169)
  have ha : 0 < a := ex2ATilde_pos_of_mem_Ioo hp
  have hθ_lt : θ < 1 := ex2Theta_lt_one hp.1
  have hε_pos : 0 < ε := by linarith [hε.1]
  have hε_lt : ε < 1 := hε.2.trans_lt hθ_lt
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε_lt
  have h20 : 0 < 20 + 4 * ε := by linarith
  have hden_pos : 0 < 12 + a + s := ex2_denom_pos hp.1
  have hs_sq : s ^ 2 = 24 * a + 169 := Real.sq_sqrt (ex2_radicand_pos hp.1).le
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hlin_θ : (5 - a) * θ + (12 + a) = s := by
    have hθ_def : θ * (12 + a + s) = 5 + a := by
      dsimp only [θ]
      rw [ex2Theta_apply]
      exact div_mul_cancel₀ _ hden_pos.ne'
    have hmul : ((5 - a) * θ + (12 + a)) * (12 + a + s) = s * (12 + a + s) := by
      calc ((5 - a) * θ + (12 + a)) * (12 + a + s)
          = (5 - a) * (θ * (12 + a + s)) + (12 + a) * (12 + a + s) := by ring
        _ = (5 - a) * (5 + a) + (12 + a) * (12 + a + s) := by rw [hθ_def]
        _ = s ^ 2 + (12 + a) * s := by rw [hs_sq]; ring
        _ = s * (12 + a + s) := by ring
    exact mul_right_cancel₀ hden_pos.ne' hmul
  have hQ_θ : (5 - a) * θ ^ 2 + 2 * (12 + a) * θ - (5 + a) = 0 := by
    have hθ_def : θ * (12 + a + s) = 5 + a := by
      dsimp only [θ]
      rw [ex2Theta_apply]
      exact div_mul_cancel₀ _ hden_pos.ne'
    calc (5 - a) * θ ^ 2 + 2 * (12 + a) * θ - (5 + a)
        = θ * (((5 - a) * θ + (12 + a)) + (12 + a)) - (5 + a) := by ring
      _ = θ * (s + (12 + a)) - (5 + a) := by rw [hlin_θ]
      _ = θ * (12 + a + s) - (5 + a) := by ring
      _ = 0 := by rw [hθ_def, sub_self]
  have hfactor : (5 - a) * ε ^ 2 + 2 * (12 + a) * ε - (5 + a) =
      (ε - θ) * ((1 - ε) * (12 + a) + 17 * ε + s) := by
    have h1 : (5 - a) * ε ^ 2 + 2 * (12 + a) * ε - (5 + a) =
        ((5 - a) * ε ^ 2 + 2 * (12 + a) * ε - (5 + a)) -
          ((5 - a) * θ ^ 2 + 2 * (12 + a) * θ - (5 + a)) := by
      rw [hQ_θ, sub_zero]
    rw [h1]
    have h2 : (5 - a) * ε + ((5 - a) * θ + (12 + a)) + (12 + a) =
        (1 - ε) * (12 + a) + 17 * ε + s := by
      rw [hlin_θ]
      ring
    calc ((5 - a) * ε ^ 2 + 2 * (12 + a) * ε - (5 + a)) -
          ((5 - a) * θ ^ 2 + 2 * (12 + a) * θ - (5 + a))
        = (ε - θ) * ((5 - a) * ε + ((5 - a) * θ + (12 + a)) + (12 + a)) := by ring
      _ = (ε - θ) * ((1 - ε) * (12 + a) + 17 * ε + s) := by rw [h2]
  have hpos_fac : 0 < (1 - ε) * (12 + a) + 17 * ε + s := by positivity
  have hQ_le : (5 - a) * ε ^ 2 + 2 * (12 + a) * ε - (5 + a) ≤ 0 := by
    rw [hfactor]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hε.2) hpos_fac.le
  rw [ex2Gamma_apply, div_le_div_iff₀ (mul_pos (by norm_num) (sq_pos_of_pos h1ε)) h20]
  linarith

/-- Membership of `ex2Ell ε` in `TClassGamma (ex2Gamma p ε)` for `p ∈ (0, 1)` and
`ε ∈ (1 / 5, ex2Theta p]`. -/
theorem ex2Ell_mem_tClassGamma {p ε : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hε : ε ∈ Set.Ioc (1 / 5 : ℝ) (ex2Theta p)) :
    ex2Ell ε ∈ TClassGamma (ex2Gamma p ε) := by
  have hε_pos : 0 < ε := by linarith [hε.1]
  have hε_lt : ε < 1 := hε.2.trans_lt (ex2Theta_lt_one hp.1)
  have hγ_le := ex2_gamma_ineq hp hε
  refine mem_tClassGamma_iff.mpr ⟨?_, ?_, ?_⟩
  · simpa [ex2Ell_def] using contDiffOn_sqrt_mul_cos_log 1 ε 2
  · intro x _
    rw [ex2Ell_apply]
    refine mul_nonneg (Real.sqrt_nonneg x) ?_
    nlinarith [Real.neg_one_le_cos (Real.log x)]
  · intro x hx α hα
    have hα_pos : 0 < α := hα
    have hd2 : deriv (deriv (ex2Ell ε)) x =
        -(1 / (4 * x * Real.sqrt x)) * (1 + 5 * ε * Real.cos (Real.log x)) := by
      have hEqFun : ex2Ell ε = fun t : ℝ ↦
          (0 : ℝ) * t + 0 + Real.sqrt t * (1 + ε * Real.cos (Real.log t)) := by
        ext t; rw [ex2Ell_apply]; ring
      rw [hEqFun, secondDeriv_affine_add_sqrt_mul_cos_log 0 0 1 ε hx]
    rw [hd2]
    have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
    have hx_ne : x ≠ 0 := hx.ne'
    have hsq_ne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
    have hLHS : x ^ 2 * (-(1 / (4 * x * Real.sqrt x)) * (1 + 5 * ε * Real.cos (Real.log x))) =
        -(Real.sqrt x / 4) * (1 + 5 * ε * Real.cos (Real.log x)) := by
      calc x ^ 2 * (-(1 / (4 * x * Real.sqrt x)) * (1 + 5 * ε * Real.cos (Real.log x)))
          = -(x / (4 * Real.sqrt x)) * (1 + 5 * ε * Real.cos (Real.log x)) := by
            field_simp [hx_ne, hsq_ne]
        _ = -((Real.sqrt x * Real.sqrt x) / (4 * Real.sqrt x)) *
              (1 + 5 * ε * Real.cos (Real.log x)) := by rw [hsq]
        _ = -(Real.sqrt x / 4) * (1 + 5 * ε * Real.cos (Real.log x)) := by
            field_simp [hsq_ne]
    have hLHS_le : -(Real.sqrt x / 4) * (1 + 5 * ε * Real.cos (Real.log x)) ≤
        Real.sqrt x * ((5 * ε - 1) / 4) := by
      have hfactor_le : -(1 + 5 * ε * Real.cos (Real.log x)) ≤ 5 * ε - 1 := by
        nlinarith [Real.neg_one_le_cos (Real.log x), hε_pos]
      have hmul := mul_le_mul_of_nonneg_left hfactor_le
        (by positivity : 0 ≤ Real.sqrt x / 4)
      linarith
    have hRHS_ge : Real.sqrt x * (1 - ε) ^ 2 ≤ ex2Ell ε α * ex2Ell ε (x / α) := by
      rw [ex2Ell_apply, ex2Ell_apply]
      have hsqrt_mul : Real.sqrt α * Real.sqrt (x / α) = Real.sqrt x := by
        rw [← Real.sqrt_mul hα_pos.le, mul_div_cancel₀ x hα_pos.ne']
      have h1 : 1 - ε ≤ 1 + ε * Real.cos (Real.log α) := by
        nlinarith [Real.neg_one_le_cos (Real.log α)]
      have h2 : 1 - ε ≤ 1 + ε * Real.cos (Real.log (x / α)) := by
        nlinarith [Real.neg_one_le_cos (Real.log (x / α))]
      have h1_nn : 0 ≤ 1 - ε := sub_nonneg.mpr hε_lt.le
      calc Real.sqrt x * (1 - ε) ^ 2
          = (Real.sqrt α * Real.sqrt (x / α)) * ((1 - ε) * (1 - ε)) := by rw [hsqrt_mul, sq]
        _ ≤ (Real.sqrt α * Real.sqrt (x / α)) *
              ((1 + ε * Real.cos (Real.log α)) * (1 + ε * Real.cos (Real.log (x / α)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 h1_nn (by linarith)) (by positivity)
        _ = Real.sqrt α * (1 + ε * Real.cos (Real.log α)) *
              (Real.sqrt (x / α) * (1 + ε * Real.cos (Real.log (x / α)))) := by ring
    have hγ_nn : 0 ≤ ex2Gamma p ε := by
      rw [ex2Gamma_apply]
      exact div_nonneg (ex2ATilde_pos_of_mem_Ioo hp).le (by linarith)
    have hcoef : (5 * ε - 1) / 4 ≤ ex2Gamma p ε * (1 - ε) ^ 2 := by
      have h1ε_sq : 0 < (1 - ε) ^ 2 := sq_pos_of_pos (sub_pos.mpr hε_lt)
      calc (5 * ε - 1) / 4 = ((5 * ε - 1) / (4 * (1 - ε) ^ 2)) * (1 - ε) ^ 2 := by
            field_simp [h1ε_sq.ne']
        _ ≤ ex2Gamma p ε * (1 - ε) ^ 2 := mul_le_mul_of_nonneg_right hγ_le h1ε_sq.le
    refine sub_nonpos.mpr ?_
    calc x ^ 2 * (-(1 / (4 * x * Real.sqrt x)) * (1 + 5 * ε * Real.cos (Real.log x)))
        = -(Real.sqrt x / 4) * (1 + 5 * ε * Real.cos (Real.log x)) := hLHS
      _ ≤ Real.sqrt x * ((5 * ε - 1) / 4) := hLHS_le
      _ ≤ Real.sqrt x * (ex2Gamma p ε * (1 - ε) ^ 2) :=
          mul_le_mul_of_nonneg_left hcoef (Real.sqrt_nonneg x)
      _ = ex2Gamma p ε * (Real.sqrt x * (1 - ε) ^ 2) := by ring
      _ ≤ ex2Gamma p ε * (ex2Ell ε α * ex2Ell ε (x / α)) :=
          mul_le_mul_of_nonneg_left hRHS_ge hγ_nn
      _ = ex2Gamma p ε * ex2Ell ε α * ex2Ell ε (x / α) := by ring

/-- For `ε ∈ (1 / 5, 1)`, `ex2Ell ε` is neither concave nor convex on `(0, ∞)`. -/
theorem ex2Ell_neither_concave_nor_convex {ε : ℝ} (hε : ε ∈ Set.Ioo (1 / 5 : ℝ) 1) :
    ¬ ConcaveOn ℝ (Set.Ioi 0) (ex2Ell ε) ∧ ¬ ConvexOn ℝ (Set.Ioi 0) (ex2Ell ε) := by
  have hc2 : ContDiffOn ℝ 2 (ex2Ell ε) (Set.Ioi 0) := by
    simpa [ex2Ell_def] using contDiffOn_sqrt_mul_cos_log 1 ε 2
  have hd2_eq : ∀ {x : ℝ}, 0 < x → deriv (deriv (ex2Ell ε)) x =
      -(1 / (4 * x * Real.sqrt x)) * (1 + 5 * ε * Real.cos (Real.log x)) := by
    intro x hx
    have hEqFun : ex2Ell ε = fun t : ℝ ↦
        (0 : ℝ) * t + 0 + Real.sqrt t * (1 + ε * Real.cos (Real.log t)) := by
      ext t; rw [ex2Ell_apply]; ring
    rw [hEqFun, secondDeriv_affine_add_sqrt_mul_cos_log 0 0 1 ε hx]
  have hd2_1 : deriv (deriv (ex2Ell ε)) 1 < 0 := by
    rw [hd2_eq zero_lt_one, Real.log_one, Real.cos_zero, Real.sqrt_one]
    linarith [hε.1]
  have hd2_pi : 0 < deriv (deriv (ex2Ell ε)) (Real.exp Real.pi) := by
    rw [hd2_eq (Real.exp_pos Real.pi), Real.log_exp, Real.cos_pi]
    have hpos_den : 0 < 1 / (4 * Real.exp Real.pi * Real.sqrt (Real.exp Real.pi)) := by positivity
    have hneg : 1 + 5 * ε * (-1) < 0 := by linarith [hε.1]
    nlinarith
  refine ⟨fun hconc ↦ ?_, fun hcvx ↦ ?_⟩
  · exact not_le_of_gt hd2_pi (deriv2_nonpos_of_concaveOn hconc hc2 (Real.exp_pos Real.pi))
  · exact not_le_of_gt hd2_1 (deriv2_nonneg_of_convexOn hcvx hc2 zero_lt_one)

private lemma ex2F_eqOn_Ici (ε : ℝ) :
    Set.EqOn (ex2F ε)
      (fun x ↦ (2 + 2 / 5 * ε) * x + (2 + 2 / 5 * ε) +
        Real.sqrt x * (-4 + -(4 / 5) * ε * Real.cos (Real.log x)))
      (Set.Ici 0) := by
  intro x hx
  rw [ex2F_apply]
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx
  calc (2 + 2 / 5 * ε) * (Real.sqrt x - 1) ^ 2 +
        4 / 5 * ε * Real.sqrt x * (1 - Real.cos (Real.log x))
      = (2 + 2 / 5 * ε) * (Real.sqrt x ^ 2 - 2 * Real.sqrt x + 1) +
          4 / 5 * ε * Real.sqrt x - 4 / 5 * ε * Real.sqrt x * Real.cos (Real.log x) := by ring
    _ = (2 + 2 / 5 * ε) * (x - 2 * Real.sqrt x + 1) +
          4 / 5 * ε * Real.sqrt x - 4 / 5 * ε * Real.sqrt x * Real.cos (Real.log x) := by rw [hsq]
    _ = (2 + 2 / 5 * ε) * x + (2 + 2 / 5 * ε) +
          Real.sqrt x * (-4 + -(4 / 5) * ε * Real.cos (Real.log x)) := by ring

/-- Normalization `ex2F ε 1 = 0`. -/
theorem ex2F_one (ε : ℝ) : ex2F ε 1 = 0 := by
  simp [ex2F_apply]

/-- Smoothness `ContDiffOn ℝ 4 (ex2F ε) (Set.Ioi 0)`. -/
theorem ex2F_contDiffOn (ε : ℝ) : ContDiffOn ℝ 4 (ex2F ε) (Set.Ioi 0) := by
  have hlin : ContDiffOn ℝ 4 (fun x : ℝ ↦ (2 + 2 / 5 * ε) * x + (2 + 2 / 5 * ε)) (Set.Ioi 0) :=
    (contDiffOn_const.mul contDiffOn_id).add contDiffOn_const
  exact (hlin.add (contDiffOn_sqrt_mul_cos_log (-4) (-(4 / 5) * ε) 4)).congr
    fun x hx ↦ ex2F_eqOn_Ici ε (Set.Ioi_subset_Ici le_rfl hx)

/-- Second-order ODE identity `x^2 * (ex2F ε)''(x) = ex2Ell ε x` for `x > 0`. -/
theorem ex2F_secondDeriv_eq (ε : ℝ) :
    ∀ x > 0, x ^ 2 * deriv (deriv (ex2F ε)) x = ex2Ell ε x := by
  intro x hx
  have hev : ex2F ε =ᶠ[𝓝 x]
      fun t : ℝ ↦ (2 + 2 / 5 * ε) * t + (2 + 2 / 5 * ε) +
        Real.sqrt t * (-4 + -(4 / 5) * ε * Real.cos (Real.log t)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
    exact ex2F_eqOn_Ici ε (Set.Ioi_subset_Ici le_rfl ht)
  rw [hev.deriv.deriv_eq, secondDeriv_affine_add_sqrt_mul_cos_log _ _ _ _ hx, ex2Ell_apply]
  have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
  have hx_ne : x ≠ 0 := hx.ne'
  have hsq_ne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  calc x ^ 2 * (-(1 / (4 * x * Real.sqrt x)) *
          (-4 + 5 * (-(4 / 5) * ε) * Real.cos (Real.log x)))
      = (x / Real.sqrt x) * (1 + ε * Real.cos (Real.log x)) := by
        field_simp [hx_ne, hsq_ne]; ring
    _ = ((Real.sqrt x * Real.sqrt x) / Real.sqrt x) * (1 + ε * Real.cos (Real.log x)) := by
        rw [hsq]
    _ = Real.sqrt x * (1 + ε * Real.cos (Real.log x)) := by
        field_simp [hsq_ne]

/-- Convexity of `ex2F ε` on `[0, ∞)` whenever `-1 ≤ ε ≤ 1`. -/
theorem ex2F_convexOn {ε : ℝ} (hε0 : -1 ≤ ε) (hε1 : ε ≤ 1) :
    ConvexOn ℝ (Set.Ici 0) (ex2F ε) := by
  refine (convexOn_affine_add_sqrt_mul_cos_log (2 + 2 / 5 * ε) (2 + 2 / 5 * ε)
    (-4) (-(4 / 5) * ε) fun x _ ↦ ?_).congr (fun x hx ↦ (ex2F_eqOn_Ici ε hx).symm)
  have hcos : -1 ≤ Real.cos (Real.log x) := Real.neg_one_le_cos _
  have hcos' : Real.cos (Real.log x) ≤ 1 := Real.cos_le_one _
  rcases le_total 0 ε with hε_nn | hε_np <;> nlinarith

/-- Exact asymptotic range bound $\mathsf{D_m}(f_\epsilon) = 4 + \frac{4}{5}\epsilon$ whenever
`-1 ≤ ε ≤ 1`. -/
theorem ex2F_fDivMax_eq {ε : ℝ} (hε0 : -1 ≤ ε) (hε1 : ε ≤ 1) :
    InformationTheory.fDivMax (ex2F ε) = ENNReal.ofReal (4 + 4 / 5 * ε) := by
  have hf_ioi : ConvexOn ℝ (Set.Ioi 0) (ex2F ε) :=
    (ex2F_convexOn hε0 hε1).subset (Set.Ioi_subset_Ici le_rfl) (convex_Ioi 0)
  have hf_cont : Continuous (ex2F ε) := by
    have hc : Continuous (fun x : ℝ ↦
        (2 + 2 / 5 * ε) * (Real.sqrt x - 1) ^ 2 +
          (4 / 5 * ε * Real.sqrt x -
            Real.sqrt x * (0 + (4 / 5 * ε) * Real.cos (Real.log x)))) :=
      (continuous_const.mul ((Real.continuous_sqrt.sub continuous_const).pow 2)).add
        ((continuous_const.mul Real.continuous_sqrt).sub (continuous_sqrt_mul_cos_log 0 _))
    refine hc.congr fun x ↦ ?_
    rw [ex2F_apply]
    ring
  have hf0 : Tendsto (ex2F ε) (𝓝[>] 0) (𝓝 (2 + 2 / 5 * ε)) := by
    have h0 : ex2F ε 0 = 2 + 2 / 5 * ε := by simp [ex2F_apply]
    rw [← h0]
    exact (hf_cont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hL : Tendsto (fun t : ℝ ↦ ex2F ε t / t) atTop (𝓝 (2 + 2 / 5 * ε)) := by
    have heq : (fun t : ℝ ↦ ex2F ε t / t) =ᶠ[atTop]
        fun t : ℝ ↦ ((2 + 2 / 5 * ε) * t + (2 + 2 / 5 * ε) +
          Real.sqrt t * (-4 + -(4 / 5) * ε * Real.cos (Real.log t))) / t := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [ex2F_eqOn_Ici ε ht]
    exact (tendsto_affine_add_sqrt_mul_cos_log_div (2 + 2 / 5 * ε) (2 + 2 / 5 * ε)
      (-4) (-(4 / 5) * ε)).congr' heq.symm
  rw [InformationTheory.fDivMax_eq_of_tendsto hf_ioi (ex2F_one ε) hf0 hL]
  congr 1
  ring

/-- Evaluation `integralInvTransform (fun t ↦ t ^ (1 - p) / p) x = x ^ p` for `0 < p ≤ 1` and
`x ≥ 0`. -/
theorem integralInvTransform_ex2U {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {x : ℝ} (hx : 0 ≤ x) :
    integralInvTransform (fun t ↦ t ^ (1 - p) / p) x = x ^ p := by
  rw [integralInvTransform_apply]
  have hcon : ∫ t in (0 : ℝ)..x, (t ^ (1 - p) / p)⁻¹ =
      ∫ t in (0 : ℝ)..x, p * t ^ (p - 1) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hx] at ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · rcases eq_or_lt_of_le hp1 with rfl | hp_lt
      · simp
      · rw [Real.zero_rpow (sub_ne_zero.mpr hp_lt.ne'), zero_div, inv_zero,
          Real.zero_rpow (sub_ne_zero.mpr hp_lt.ne), mul_zero]
    · rw [inv_div, Real.rpow_sub ht_pos, Real.rpow_sub ht_pos, Real.rpow_one]
      field_simp [(Real.rpow_pos_of_pos ht_pos p).ne', hp0.ne']
  rw [hcon, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith : (-1 : ℝ) < p - 1))]
  rw [show p - 1 + 1 = p by ring, Real.zero_rpow hp0.ne', sub_zero]
  field_simp [hp0.ne']

/-- **Example 2**: for $p \in (0, 1)$ and $\epsilon \in (1/5, \Theta_p]$,
the pair $(x^p, f_\epsilon)$ is divergence-subadditive. -/
theorem isDivergenceSubadditive_ex2 {p ε : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hε : ε ∈ Set.Ioc (1 / 5 : ℝ) (ex2Theta p)) :
    IsDivergenceSubadditive.{u} (fun x ↦ x ^ p) (ex2F ε) := by
  let u : ℝ → ℝ := fun t ↦ t ^ (1 - p) / p
  have hε0 : 0 < ε := by linarith [hε.1]
  have hε1 : ε < 1 := hε.2.trans_lt (ex2Theta_lt_one hp.1)
  have hu_conc : ConcaveOn ℝ (Set.Ioi 0) u := by
    have hpow := Real.concaveOn_rpow (sub_nonneg.mpr hp.2.le) (by linarith [hp.1] : 1 - p ≤ 1)
    have hsm : ConcaveOn ℝ (Set.Ioi 0) (fun t : ℝ ↦ p⁻¹ • t ^ (1 - p)) :=
      (hpow.subset (Set.Ioi_subset_Ici le_rfl) (convex_Ioi 0)).smul (inv_nonneg.mpr hp.1.le)
    refine hsm.congr fun t _ ↦ ?_
    simp only [smul_eq_mul, u, div_eq_inv_mul]
  have hu_mono : MonotoneOn u (Set.Ioi 0) := by
    intro x hx y hy hxy
    dsimp only [u]
    exact div_le_div_of_nonneg_right
      (Real.rpow_le_rpow hx.le hxy (sub_nonneg.mpr hp.2.le)) hp.1.le
  have hu_pos : ∀ t > 0, 0 < u t := fun t ht ↦ div_pos (Real.rpow_pos_of_pos ht _) hp.1
  have hu_int : ∀ x ≥ 0, IntervalIntegrable (fun t ↦ (u t)⁻¹) volume 0 x := by
    intro x hx
    refine ((intervalIntegral.intervalIntegrable_rpow'
      (by linarith [hp.1] : (-1 : ℝ) < p - 1)).const_mul p).congr fun t ht ↦ ?_
    rw [Set.uIoc_of_le hx] at ht
    have ht_pos : 0 < t := ht.1
    dsimp only [u]
    rw [inv_div, Real.rpow_sub ht_pos, Real.rpow_sub ht_pos, Real.rpow_one]
    field_simp [(Real.rpow_pos_of_pos ht_pos p).ne', hp.1.ne']
  have hDm_eq : InformationTheory.fDivMax (ex2F ε) = ENNReal.ofReal (4 + 4 / 5 * ε) :=
    ex2F_fDivMax_eq (by linarith) hε1.le
  have hm_pos_val : 0 < 4 + 4 / 5 * ε := by linarith
  have hDm_pos : 0 < InformationTheory.fDivMax (ex2F ε) := by
    rw [hDm_eq]; exact ENNReal.ofReal_pos.mpr hm_pos_val
  have hDm_top : InformationTheory.fDivMax (ex2F ε) ≠ ⊤ := by
    rw [hDm_eq]; exact ENNReal.ofReal_ne_top
  have hm_eq : (InformationTheory.fDivMax (ex2F ε)).toReal = 4 + 4 / 5 * ε := by
    rw [hDm_eq, ENNReal.toReal_ofReal hm_pos_val.le]
  have hγ_pos : 0 < ex2Gamma p ε :=
    div_pos (ex2ATilde_pos_of_mem_Ioo hp) (by linarith)
  have hg_mem : (fun x ↦ x ^ 2 * deriv (deriv (ex2F ε)) x) ∈ TClassGamma (ex2Gamma p ε) := by
    refine tClassGamma_congr (ex2Ell_mem_tClassGamma hp hε) fun x hx ↦ ?_
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · simp [ex2Ell_apply]
    · exact (ex2F_secondDeriv_eq ε x hx_pos).symm
  have hγ_le :
      let G := integralInvTransform u
      let m := (InformationTheory.fDivMax (ex2F ε)).toReal
      let GInv := Function.invFunOn G (Set.Ici 0)
      ex2Gamma p ε ≤ (GInv (2 * G m) - 2 * m) / m ^ 2 := by
    intro G m GInv
    have hm_val : m = 4 + 4 / 5 * ε := hm_eq
    have hm_nn : 0 ≤ m := by rw [hm_val]; exact hm_pos_val.le
    let w : ℝ := (2 : ℝ) ^ (1 / p) * m
    have hw_nn : 0 ≤ w := mul_nonneg (Real.rpow_nonneg zero_le_two _) hm_nn
    have hGw : G w = 2 * G m := by
      dsimp only [G, u, w]
      rw [integralInvTransform_ex2U hp.1 hp.2.le hw_nn,
        integralInvTransform_ex2U hp.1 hp.2.le hm_nn,
        Real.mul_rpow (Real.rpow_nonneg zero_le_two _) hm_nn,
        ← Real.rpow_mul zero_le_two, one_div_mul_cancel hp.1.ne', Real.rpow_one]
    have hsm : StrictMonoOn G (Set.Ici 0) := by
      intro a ha b hb hab
      dsimp only [G, u]
      rw [integralInvTransform_ex2U hp.1 hp.2.le ha, integralInvTransform_ex2U hp.1 hp.2.le hb]
      exact Real.rpow_lt_rpow ha hab hp.1
    have hGInv : GInv (2 * G m) = w := by
      rw [← hGw]
      exact hsm.injOn.bijOn_image.invOn_invFunOn.1 hw_nn
    rw [hGInv]
    dsimp only [w]
    rw [hm_val, ex2Gamma_apply, ex2ATilde_apply]
    have h4 : 4 + 4 / 5 * ε ≠ 0 := hm_pos_val.ne'
    have h20 : 20 + 4 * ε ≠ 0 := by linarith
    refine le_of_eq ?_
    field_simp [h4, h20]
    ring
  have hsub := (isDivergenceSubadditive_concave_of_TClass hu_conc hu_mono hu_pos hu_int
    (ex2F_convexOn (by linarith) hε1.le) (ex2F_one ε) (ex2F_contDiffOn ε) hDm_pos hDm_top
    hγ_pos hg_mem hγ_le).2
  refine isDivergenceSubadditive_congr_fDivDomain hDm_pos ?_ hsub
  intro x hx
  exact integralInvTransform_ex2U hp.1 hp.2.le (mem_fDivDomain_iff.mp hx).1

end Example2

end Papers.arxiv_2610_21231
