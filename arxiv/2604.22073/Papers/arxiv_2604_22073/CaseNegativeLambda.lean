module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helge Kristian Jenssen, "Cumulative Euler
   flows", arXiv:2604.22073v1, https://arxiv.org/abs/2604.22073v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_22073.AffineSetup
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Radial Affine Flows with Negative Separation Constant ($\lambda < 0$)

Formalization of Section 9.2 (`\label{lambda_neg}`, lines 1483–1697) of Helge Kristian Jenssen,
*Cumulative Euler flows* (`arXiv:2604.22073v1`), covering Case (B1) ($\lambda < 0$, $a > 0$),
Case (B2) ($\lambda < 0$, $a_0 \le a < 0$) with Remark 9.2, the verified
post-stagnation sign erratum and repair for Case (B2a), impossibility of an exterior vacuum,
and Example 9.2.

## Source correspondence & errata (`Cumulative_Euler_flows.tex`, lines 1483–1697)

- Case (B1): `caseB1Integrand`,
  `caseB1_speed_gt_sqrt_a`, `caseB1_integrable`, `caseB1_alpha_formula`,
  `caseB1a_exists_global_expansion`, `caseB1b_exists_finite_accumulation`.
- Case (B2) (`\label{lambda_neg_a_neg}`, Remark `\label{intgrbl2}`):
  `caseB2Integrand`, `caseB2_remark_intgrbl2`, `caseB2_alpha_formula_pre_stagnation`,
  `caseB2b_alpha_formula`, `erratum_caseB2a_post_stagnation_sign_counterexample`,
  `caseB2a_post_stagnation_formula_repaired`, `caseB2a_exists_stagnation_accumulation`,
  `caseB2b_exists_accumulation`, `caseB_no_exterior_vacuum` (plus erratum counterexample for lines
  1577–1578 where `$-$` fails past stagnation, e.g. $\alpha(2 t_*) = 1$).
- Example 9.2: `example_lam_neg_scale`, `example_lam_neg_oneChar`,
  `example_lam_neg_overtaking`.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_22073

open CompressibleEuler Filter Topology MeasureTheory Set

/-! ### Private calculus helpers -/

section PrivateHelpers

private lemma beta_pos {n : ℕ} (hn : 1 ≤ n) {γ : ℝ} (hγ : 1 < γ) : 0 < (n : ℝ) * (γ - 1) :=
  mul_pos (Nat.cast_pos.mpr (by omega)) (by linarith)
private lemma energy_init_sq {n : ℕ} {γ lam a b : ℝ} (hlam : lam < 0)
    (hE0 : b ^ 2 + aZero n γ lam = a) :
    a + 2 * |lam| / ((n : ℝ) * (γ - 1)) = b ^ 2 := by
  rw [aZero_def] at hE0; rw [abs_of_neg hlam, mul_neg, neg_div]; linarith
private lemma sub_eq_mul_of_hasDerivAt_const {g : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn g (Icc a b)) (hderiv : ∀ x ∈ Ioo a b, HasDerivAt g c x) :
    g b - g a = c * (b - a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ c) hlt hcont hderiv
    field_simp [sub_ne_zero.mpr hlt.ne'] at hξ; linarith
private lemma hasDerivAt_of_tendsto_deriv_punctured {f f' : ℝ → ℝ} {x₀ L r : ℝ}
    (hr : 0 < r) (hcont : ContinuousOn f (Ioo (x₀ - r) (x₀ + r)))
    (hderiv : ∀ x ∈ Ioo (x₀ - r) (x₀ + r), x ≠ x₀ → HasDerivAt f (f' x) x)
    (htend : Tendsto f' (𝓝[≠] x₀) (𝓝 L)) : HasDerivAt f L x₀ := by
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp htend ε hε
  refine ⟨min δ r, lt_min hδ_pos hr, fun x hx_ne hx_dist ↦ ?_⟩
  have hx_lt_δ : |x - x₀| < δ := by
    simpa [Real.dist_eq] using lt_of_lt_of_le hx_dist (min_le_left δ r)
  have hx_lt_r : |x - x₀| < r := by
    simpa [Real.dist_eq] using lt_of_lt_of_le hx_dist (min_le_right δ r)
  rcases lt_or_gt_of_ne (Set.mem_compl_singleton_iff.mp hx_ne) with hlt | hgt
  · have hsub : Icc x x₀ ⊆ Ioo (x₀ - r) (x₀ + r) := fun y ⟨hy1, hy2⟩ ↦
      ⟨by linarith [(abs_lt.mp hx_lt_r).1], by linarith⟩
    obtain ⟨c, ⟨_, hc2⟩, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt (hcont.mono hsub)
      (fun y hy ↦ hderiv y (hsub ⟨hy.1.le, hy.2.le⟩) hy.2.ne)
    rw [← show f' c = slope f x₀ x by rw [hslope, slope_def_field, ← neg_div_neg_eq]; ring_nf]
    exact hδ hc2.ne (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [(abs_lt.mp hx_lt_δ).1])
  · have hsub : Icc x₀ x ⊆ Ioo (x₀ - r) (x₀ + r) := fun y ⟨hy1, hy2⟩ ↦
      ⟨by linarith, by linarith [(abs_lt.mp hx_lt_r).2]⟩
    obtain ⟨c, ⟨hc1, _⟩, hslope⟩ := exists_hasDerivAt_eq_slope f f' hgt (hcont.mono hsub)
      (fun y hy ↦ hderiv y (hsub ⟨hy.1.le, hy.2.le⟩) hy.1.ne')
    rw [← show f' c = slope f x₀ x by rw [hslope, slope_def_field]]
    exact hδ hc1.ne'
      (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [(abs_lt.mp hx_lt_δ).2])
private lemma tendsto_neg_sqrt_affine_atBot {l : Filter ℝ} {α v : ℝ → ℝ} {a c β : ℝ}
    (hc : 0 < c) (hβ : 0 < β) (hα : Tendsto α l (𝓝[>] 0))
    (hv : ∀ᶠ t in l, v t = -Real.sqrt (a + c * (α t) ^ (-β))) : Tendsto v l atBot := by
  rw [Filter.tendsto_atBot]; intro M
  set B : ℝ := max (-M) 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right (-M) 1)
  set K : ℝ := max (B ^ 2 - a) 1
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
  filter_upwards [hv, hα (Ioo_mem_nhdsGT (Real.rpow_pos_of_pos (div_pos hc hK_pos) β⁻¹))]
    with t hvt ⟨hα_pos, hα_lt⟩
  have hpow_lt : (α t) ^ β < c / K := by
    have h1 := Real.rpow_lt_rpow hα_pos.le hα_lt hβ
    rwa [← Real.rpow_mul (div_pos hc hK_pos).le, inv_mul_cancel₀ hβ.ne', Real.rpow_one] at h1
  have hK_le : K ≤ c * (α t) ^ (-β) := by
    rw [Real.rpow_neg hα_pos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hα_pos β)]
    linarith [(lt_div_iff₀ hK_pos).mp hpow_lt]
  rw [hvt]
  linarith [le_max_left (-M) 1,
    Real.sqrt_sq hB_pos.le ▸ Real.sqrt_le_sqrt (by linarith [le_max_left (B ^ 2 - a) 1] :
      B ^ 2 ≤ a + c * (α t) ^ (-β))]
private lemma second_deriv_of_sqrt_energy {n : ℕ} (hn : 1 ≤ n) {γ lam a sgn s : ℝ}
    {f : ℝ → ℝ} (hγ : 1 < γ) (hlam : lam < 0) (hf_pos : 0 < f s) (hsgn : sgn = 1 ∨ sgn = -1)
    (hrad_pos : 0 < a + 2 * |lam| / ((n : ℝ) * (γ - 1)) * (f s) ^ (-(n : ℝ) * (γ - 1)))
    (hfd : HasDerivAt f
      (sgn * Real.sqrt (a + 2 * |lam| / ((n : ℝ) * (γ - 1)) * (f s) ^ (-(n : ℝ) * (γ - 1)))) s)
    (hdev : deriv f =ᶠ[𝓝 s] fun τ ↦
      sgn * Real.sqrt (a + 2 * |lam| / ((n : ℝ) * (γ - 1)) * (f τ) ^ (-(n : ℝ) * (γ - 1)))) :
    HasDerivAt (deriv f) (lam * (f s) ^ (-(n : ℝ) * (γ - 1) - 1)) s := by
  have hβ := beta_pos hn hγ
  set S := Real.sqrt (a + 2 * |lam| / ((n : ℝ) * (γ - 1)) * (f s) ^ (-(n : ℝ) * (γ - 1)))
  have hrad := ((hfd.rpow_const (p := -(n : ℝ) * (γ - 1))
    (Or.inl hf_pos.ne')).const_mul (2 * |lam| / ((n : ℝ) * (γ - 1)))).const_add a
  refine ((hrad.sqrt hrad_pos.ne').const_mul sgn |>.congr_of_eventuallyEq hdev).congr_deriv ?_
  dsimp only [S]
  rw [mul_div_assoc',
    div_eq_iff (mul_ne_zero two_pos.ne' (Real.sqrt_pos.mpr hrad_pos).ne'), abs_of_neg hlam]
  field_simp [hβ.ne']
  rcases hsgn with rfl | rfl <;> ring
private lemma c2_of_hasDerivAt_rpow {n : ℕ} {γ lam t : ℝ} {α : ℝ → ℝ}
    (hα_pos : 0 < α t) (hα_cont : ContinuousAt α t) (hd1 : DifferentiableAt ℝ α t)
    (hd2 : HasDerivAt (deriv α) (lam * (α t) ^ (-(n : ℝ) * (γ - 1) - 1)) t)
    (hdd_ev : deriv (deriv α) =ᶠ[𝓝 t] fun τ ↦ lam * (α τ) ^ (-(n : ℝ) * (γ - 1) - 1)) :
    DifferentiableAt ℝ α t ∧ DifferentiableAt ℝ (deriv α) t ∧
      ContinuousAt (deriv (deriv α)) t ∧ IsAffineScaleODE n γ lam α t :=
  ⟨hd1, hd2.differentiableAt,
    by rw [continuousAt_congr hdd_ev]; exact (hα_cont.rpow_const (Or.inl hα_pos.ne')).const_mul lam,
    by rw [isAffineScaleODE_iff]; exact hd2.deriv⟩
private lemma shift_affine_c2_ode {n : ℕ} {γ lam T₀ c t : ℝ} {H : ℝ → ℝ}
    (hmem : c + t ∈ Ioo (-T₀) T₀) (hH_pos : ∀ u ∈ Ioo (-T₀) T₀, 0 < H u)
    (hH_c2 : ∀ u ∈ Ioo (-T₀) T₀, DifferentiableAt ℝ H u ∧
      HasDerivAt (deriv H) (lam * (H u) ^ (-(n : ℝ) * (γ - 1) - 1)) u) :
    let α : ℝ → ℝ := fun τ ↦ H (c + τ)
    0 < α t ∧ DifferentiableAt ℝ α t ∧ DifferentiableAt ℝ (deriv α) t ∧
      ContinuousAt (deriv (deriv α)) t ∧ IsAffineScaleODE n γ lam α t := by
  intro α
  have hd1 : ∀ τ, c + τ ∈ Ioo (-T₀) T₀ → HasDerivAt α (deriv H (c + τ)) τ := fun τ hm ↦ by
    simpa [α, Function.comp_def] using
      ((hH_c2 (c + τ) hm).1.hasDerivAt).comp τ ((hasDerivAt_id' τ).const_add c)
  have hd2_at : ∀ τ, c + τ ∈ Ioo (-T₀) T₀ →
      HasDerivAt (deriv α) (lam * (α τ) ^ (-(n : ℝ) * (γ - 1) - 1)) τ := fun τ hm ↦ by
    have h0 : HasDerivAt (fun s ↦ deriv H (c + s)) (lam * (α τ) ^ (-(n : ℝ) * (γ - 1) - 1)) τ := by
      simpa [α, Function.comp_def] using
        ((hH_c2 (c + τ) hm).2).comp τ ((hasDerivAt_id' τ).const_add c)
    exact h0.congr_of_eventuallyEq
      (Filter.Eventually.mono
        (Ioo_mem_nhds (show -T₀ - c < τ by linarith [hm.1]) (show τ < T₀ - c by linarith [hm.2]))
        fun s ⟨h1, h2⟩ ↦ (hd1 s ⟨by linarith, by linarith⟩).deriv)
  exact ⟨hH_pos (c + t) hmem, c2_of_hasDerivAt_rpow (hH_pos (c + t) hmem)
    (hd1 t hmem).continuousAt (hd1 t hmem).differentiableAt (hd2_at t hmem)
    (Filter.Eventually.mono
      (Ioo_mem_nhds (show -T₀ - c < t by linarith [hmem.1]) (show t < T₀ - c by linarith [hmem.2]))
      fun τ ⟨h1, h2⟩ ↦ (hd2_at τ ⟨by linarith, by linarith⟩).deriv)⟩
private lemma tendsto_const_add_nhdsLT {c tc T₀ : ℝ} (heq : c + tc = T₀) :
    Tendsto (fun t : ℝ ↦ c + t) (𝓝[<] tc) (𝓝[<] T₀) := by
  have h1 : Tendsto (fun t : ℝ ↦ c + t) (𝓝[<] tc) (𝓝 T₀) := by
    rw [← heq]
    exact ((continuous_const.add continuous_id).tendsto tc).mono_left nhdsWithin_le_nhds
  exact tendsto_nhdsWithin_iff.mpr ⟨h1, eventually_nhdsWithin_of_forall fun t ht ↦ by
    rw [mem_Iio, ← heq]; linarith [mem_Iio.mp ht]⟩

end PrivateHelpers

/-! ### Case (B1): $\lambda < 0$ and $a > 0$ -/

section CaseB1

/-- Integrand in `\label{alpha_formula2}` for Case (B1) ($\lambda < 0$, $a > 0$):
$\xi^{n(\gamma - 1)/2} / \sqrt{\xi^{n(\gamma - 1)} + \alpha_*^{n(\gamma - 1)}}$. -/
def caseB1Integrand (n : ℕ) (γ αStar ξ : ℝ) : ℝ :=
  ξ ^ ((n : ℝ) * (γ - 1) / 2) /
    Real.sqrt (ξ ^ ((n : ℝ) * (γ - 1)) + αStar ^ ((n : ℝ) * (γ - 1)))

theorem caseB1Integrand_def (n : ℕ) (γ αStar ξ : ℝ) :
    caseB1Integrand n γ αStar ξ =
      ξ ^ ((n : ℝ) * (γ - 1) / 2) /
        Real.sqrt (ξ ^ ((n : ℝ) * (γ - 1)) + αStar ^ ((n : ℝ) * (γ - 1))) := by rfl

/-- In Case (B1) ($\lambda < 0$, $a > 0$), `\label{once_intgrtd}` gives $\dot{\alpha}(t)^2 > a$,
so $|\dot{\alpha}(t)| > \sqrt{a}$ and $\dot{\alpha}(t) \ne 0$ (lines 1509–1513). -/
theorem caseB1_speed_gt_sqrt_a {n : ℕ} (hn : 1 ≤ n) {γ lam a t : ℝ} {α : ℝ → ℝ}
    (hγ : 1 < γ) (hlam : lam < 0) (ha : 0 < a) (hα : 0 < α t)
    (hE : affineEnergy n γ lam (α t) (deriv α t) = a) :
    a < (deriv α t) ^ 2 ∧ Real.sqrt a < |deriv α t| ∧ deriv α t ≠ 0 := by
  have hβ := beta_pos hn hγ
  have hterm : 2 * lam / ((n : ℝ) * (γ - 1)) * (α t) ^ (-(n : ℝ) * (γ - 1)) < 0 :=
    mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by linarith) hβ) (Real.rpow_pos_of_pos hα _)
  rw [affineEnergy_def] at hE
  have hsq : a < (deriv α t) ^ 2 := by linarith
  have hsqrt : Real.sqrt a < |deriv α t| :=
    Real.sqrt_sq_eq_abs (deriv α t) ▸ Real.sqrt_lt_sqrt ha.le hsq
  exact ⟨hsq, hsqrt, abs_pos.mp (lt_trans (Real.sqrt_pos.mpr ha) hsqrt)⟩

private lemma caseB1Integrand_continuousOn {n : ℕ} (hn : 1 ≤ n) {γ αStar : ℝ}
    (hγ : 1 < γ) (hαStar : 0 < αStar) : ContinuousOn (caseB1Integrand n γ αStar) (Ici 0) :=
  (Real.continuous_rpow_const (by have := beta_pos hn hγ; linarith)).continuousOn.div
    ((Real.continuous_rpow_const (beta_pos hn hγ).le).add continuous_const).sqrt.continuousOn
    fun _ hξ ↦ (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (Real.rpow_nonneg hξ _)
      (Real.rpow_pos_of_pos hαStar _))).ne'

private lemma caseB1Integrand_pos {n : ℕ} {γ αStar ξ : ℝ} (hαStar : 0 < αStar) (hξ : 0 < ξ) :
    0 < caseB1Integrand n γ αStar ξ :=
  div_pos (Real.rpow_pos_of_pos hξ _)
    (Real.sqrt_pos.mpr (add_pos (Real.rpow_pos_of_pos hξ _) (Real.rpow_pos_of_pos hαStar _)))

private lemma caseB1Integrand_measurable (n : ℕ) (γ αStar : ℝ) :
    Measurable (caseB1Integrand n γ αStar) :=
  (measurable_id.pow_const _).div (((measurable_id.pow_const _).add measurable_const).sqrt)

/-- Integrability of `caseB1Integrand` on $[0, b]$ for any $b \ge 0$. -/
theorem caseB1_integrable {n : ℕ} (hn : 1 ≤ n) {γ αStar b : ℝ}
    (hγ : 1 < γ) (hαStar : 0 < αStar) (hb : 0 ≤ b) :
    IntervalIntegrable (caseB1Integrand n γ αStar) volume 0 b :=
  ((caseB1Integrand_continuousOn hn hγ hαStar).mono
    (by rw [uIcc_of_le hb]; exact fun x hx ↦ hx.1)).intervalIntegrable

private lemma caseB1_energy_sq_eq {n : ℕ} (hn : 1 ≤ n) {γ lam a y : ℝ}
    (hγ : 1 < γ) (hlam : lam < 0) (ha : 0 < a) (hy : 0 < y) :
    a + 2 * |lam| / ((n : ℝ) * (γ - 1)) * y ^ (-(n : ℝ) * (γ - 1)) =
      a * (y ^ ((n : ℝ) * (γ - 1)) + (alphaStar n γ lam a) ^ ((n : ℝ) * (γ - 1))) /
        y ^ ((n : ℝ) * (γ - 1)) := by
  have hβ := beta_pos hn hγ
  rw [alphaStar_rpow_beta hn hγ hlam.ne ha.ne', abs_of_pos ha, neg_mul, Real.rpow_neg hy.le]
  field_simp [hβ.ne', ha.ne', (Real.rpow_pos_of_pos hy _).ne']

private lemma caseB1_sqrt_div_integrand {n : ℕ} (hn : 1 ≤ n) {γ lam a y : ℝ}
    (hγ : 1 < γ) (hlam : lam < 0) (ha : 0 < a) (hy : 0 < y) :
    Real.sqrt a / caseB1Integrand n γ (alphaStar n γ lam a) y =
      Real.sqrt (a + 2 * |lam| / ((n : ℝ) * (γ - 1)) * y ^ (-(n : ℝ) * (γ - 1))) := by
  have hnum_pos : 0 < y ^ ((n : ℝ) * (γ - 1)) + (alphaStar n γ lam a) ^ ((n : ℝ) * (γ - 1)) :=
    add_pos (Real.rpow_pos_of_pos hy _)
      (Real.rpow_pos_of_pos (alphaStar_pos hn hγ hlam.ne ha.ne') _)
  have hy_half : y ^ ((n : ℝ) * (γ - 1) / 2) = Real.sqrt (y ^ ((n : ℝ) * (γ - 1))) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hy.le]; congr 1; ring
  rw [caseB1_energy_sq_eq hn hγ hlam ha hy, caseB1Integrand_def, hy_half,
    Real.sqrt_div (mul_nonneg ha.le hnum_pos.le), Real.sqrt_mul ha.le]
  field_simp [(Real.sqrt_pos.mpr hnum_pos).ne', (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hy _)).ne']

/-- Integral formula `\label{alpha_formula2}` for Case (B1) ($\lambda < 0$, $a > 0$):
$\int_1^{\alpha(t)} \frac{\xi^{n(\gamma-1)/2}}{\sqrt{\xi^{n(\gamma-1)} +
\alpha_*^{n(\gamma-1)}}}\,d\xi = \pm\sqrt{a}\,t$, with $+$ for $\dot{\alpha} > 0$ (Case B1a)
and $-$ for $\dot{\alpha} < 0$ (Case B1b). -/
theorem caseB1_alpha_formula {n : ℕ} (hn : 1 ≤ n) {γ lam a t : ℝ} {α : ℝ → ℝ}
    (hγ : 1 < γ) (hlam : lam < 0) (ha : 0 < a) (ht : 0 ≤ t) (hα0 : α 0 = 1)
    (hα_pos : ∀ τ ∈ Icc 0 t, 0 < α τ) (hα_diff : ∀ τ ∈ Icc 0 t, DifferentiableAt ℝ α τ)
    (hE : ∀ τ ∈ Icc 0 t, affineEnergy n γ lam (α τ) (deriv α τ) = a) :
    ((∀ τ ∈ Icc 0 t, 0 < deriv α τ) →
      ∫ ξ in (1 : ℝ)..α t, caseB1Integrand n γ (alphaStar n γ lam a) ξ = Real.sqrt a * t) ∧
    ((∀ τ ∈ Icc 0 t, deriv α τ < 0) →
      ∫ ξ in (1 : ℝ)..α t, caseB1Integrand n γ (alphaStar n γ lam a) ξ = -Real.sqrt a * t) := by
  set αStar := alphaStar n γ lam a
  have hαStar := alphaStar_pos hn hγ hlam.ne ha.ne'
  have hf_cont := caseB1Integrand_continuousOn hn hγ hαStar
  set g : ℝ → ℝ := fun τ ↦ ∫ ξ in (1 : ℝ)..α τ, caseB1Integrand n γ αStar ξ
  have hprim : ∀ τ ∈ Icc 0 t,
      HasDerivAt g (caseB1Integrand n γ αStar (α τ) * deriv α τ) τ := fun τ hτ ↦
    HasDerivAt.comp τ (intervalIntegral.integral_hasDerivAt_right
      (((caseB1_integrable hn hγ hαStar zero_le_one).symm).trans
        (caseB1_integrable hn hγ hαStar (hα_pos τ hτ).le))
      ((caseB1Integrand_measurable n γ αStar).aestronglyMeasurable.stronglyMeasurableAtFilter)
      (hf_cont.continuousAt (Ici_mem_nhds (hα_pos τ hτ)))) (hα_diff τ hτ).hasDerivAt
  have hsq_eq : ∀ τ ∈ Icc 0 t,
      (deriv α τ) ^ 2 = a + 2 * |lam| / ((n : ℝ) * (γ - 1)) * (α τ) ^ (-(n : ℝ) * (γ - 1)) := by
    intro τ hτ; have h := hE τ hτ; rw [affineEnergy_def] at h
    rw [abs_of_neg hlam, mul_neg, neg_div]; linarith
  have hslope_sign : ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) → (∀ τ ∈ Icc 0 t, 0 < sgn * deriv α τ) →
      ∫ ξ in (1 : ℝ)..α t, caseB1Integrand n γ αStar ξ = sgn * Real.sqrt a * t := by
    intro sgn hsgn hsign
    have hd : ∀ τ ∈ Ioo 0 t, HasDerivAt g (sgn * Real.sqrt a) τ := fun τ hτ ↦ by
      have hτ' : τ ∈ Icc 0 t := ⟨hτ.1.le, hτ.2.le⟩
      have hdiv := caseB1_sqrt_div_integrand hn hγ hlam ha (hα_pos τ hτ')
      rw [← hsq_eq τ hτ', Real.sqrt_sq_eq_abs] at hdiv
      have hf_ne := (caseB1Integrand_pos (n := n) (γ := γ) hαStar (hα_pos τ hτ')).ne'
      have hα' : deriv α τ = sgn * Real.sqrt a / caseB1Integrand n γ αStar (α τ) := by
        rcases hsgn with rfl | rfl
        · rw [abs_of_pos (by simpa using hsign τ hτ')] at hdiv; rw [← hdiv, one_mul]
        · rw [abs_of_neg (by have := hsign τ hτ'; linarith)] at hdiv
          rw [neg_one_mul, neg_div]; linarith
      convert hprim τ hτ' using 1; rw [hα', mul_div_cancel₀ _ hf_ne]
    have hres := sub_eq_mul_of_hasDerivAt_const ht
      (fun τ hτ ↦ (hprim τ hτ).continuousAt.continuousWithinAt) hd
    simp only [g, hα0, intervalIntegral.integral_same, sub_zero] at hres; exact hres
  exact ⟨fun hpos ↦ by simpa using hslope_sign 1 (Or.inl rfl) (fun τ hτ ↦ by simpa using hpos τ hτ),
    fun hneg ↦ by simpa using hslope_sign (-1) (Or.inr rfl) (fun τ hτ ↦ by linarith [hneg τ hτ])⟩

/-- Fundamental $C^2$ scale solution $G_1$ on $(-t_c, \infty)$ for Case (B1), obtained by inverting
$\Phi_1(y) = a^{-1/2} \int_1^y \mathrm{caseB1Integrand}(\xi)\,d\xi$. -/
private lemma caseB1_fundamental_solution {n : ℕ} (hn : 1 ≤ n) {γ lam a : ℝ}
    (hγ : 1 < γ) (hlam : lam < 0) (ha : 0 < a) :
    let αStar := alphaStar n γ lam a
    let tc := (Real.sqrt a)⁻¹ * ∫ ξ in (0 : ℝ)..1, caseB1Integrand n γ αStar ξ
    0 < tc ∧ ∃ G : ℝ → ℝ,
      G 0 = 1 ∧ (∀ s > -tc, 0 < G s) ∧ (∀ s ≥ 0, 1 ≤ G s) ∧ (∀ s > 0, 1 < G s) ∧
      (∀ s > -tc, HasDerivAt G
        (Real.sqrt (a + 2 * |lam| / ((n : ℝ) * (γ - 1)) * (G s) ^ (-(n : ℝ) * (γ - 1)))) s) ∧
      (∀ s > -tc, HasDerivAt (deriv G) (lam * (G s) ^ (-(n : ℝ) * (γ - 1) - 1)) s) ∧
      Tendsto G atTop atTop ∧ Tendsto G (𝓝[>] (-tc)) (𝓝[>] 0) := by
  intro αStar tc
  have hβ := beta_pos hn hγ
  have hαStar := alphaStar_pos hn hγ hlam.ne ha.ne'
  have hsqa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  set f := caseB1Integrand n γ αStar
  have hf_cont : ContinuousOn f (Ici 0) := caseB1Integrand_continuousOn hn hγ hαStar
  have htc_pos : 0 < tc := mul_pos (inv_pos.mpr hsqa)
    (intervalIntegral.integral_pos zero_lt_one (hf_cont.mono fun x hx ↦ hx.1)
      (fun x hx ↦ (caseB1Integrand_pos hαStar hx.1).le)
      ⟨1, ⟨zero_le_one, le_rfl⟩, caseB1Integrand_pos hαStar zero_lt_one⟩)
  set Φ : ℝ → ℝ := fun y ↦ (Real.sqrt a)⁻¹ * ∫ ξ in (1 : ℝ)..y, f ξ
  have hΦ_deriv : ∀ y > 0, HasDerivAt Φ ((Real.sqrt a)⁻¹ * f y) y := fun y hy ↦
    (intervalIntegral.integral_hasDerivAt_right
      (((caseB1_integrable hn hγ hαStar zero_le_one).symm).trans
        (caseB1_integrable hn hγ hαStar hy.le))
      ((caseB1Integrand_measurable n γ αStar).aestronglyMeasurable.stronglyMeasurableAtFilter)
      (hf_cont.continuousAt (Ici_mem_nhds hy))).const_mul (Real.sqrt a)⁻¹
  have hΦ_cont : ContinuousOn Φ (Ici 0) := fun y hy ↦ by
    have hy1 : (0 : ℝ) ≤ max y 1 + 1 := by positivity
    have hsub : ContinuousOn (fun z ↦ ∫ ξ in (1 : ℝ)..z, f ξ) (Icc 0 (max y 1 + 1)) := by
      simpa [uIcc_of_le hy1] using intervalIntegral.continuousOn_primitive_interval'
        (caseB1_integrable hn hγ hαStar hy1)
        (by rw [uIcc_of_le hy1]; exact ⟨zero_le_one, by linarith [le_max_right y 1]⟩)
    exact ((hsub.continuousWithinAt ⟨hy, by linarith [le_max_left y 1]⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.mpr ⟨Iio (max y 1 + 1), isOpen_Iio,
        show y ∈ Iio (max y 1 + 1) by simp only [mem_Iio]; linarith [le_max_left y 1],
        fun z ⟨hz1, hz2⟩ ↦ ⟨hz2, hz1.le⟩⟩)).const_mul (Real.sqrt a)⁻¹
  have hΦ_mono : StrictMonoOn Φ (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) hΦ_cont fun y hy ↦ by
      rw [interior_Ici] at hy; rw [(hΦ_deriv y hy).deriv]
      exact mul_pos (inv_pos.mpr hsqa) (caseB1Integrand_pos hαStar hy)
  have hΦ0 : Φ 0 = -tc := by simp only [Φ, tc, intervalIntegral.integral_symm (0 : ℝ) 1]; ring
  have hΦ1 : Φ 1 = 0 := by simp [Φ]
  have hΦ_atTop : Tendsto Φ atTop atTop := by
    set M := max αStar 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right αStar 1)
    have hlower : ∀ y ≥ M, Φ M + (Real.sqrt a)⁻¹ * (Real.sqrt 2)⁻¹ * (y - M) ≤ Φ y := by
      intro y hy; rcases eq_or_lt_of_le hy with rfl | hlt; · simp
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Φ (fun z ↦ (Real.sqrt a)⁻¹ * f z)
        hlt (hΦ_cont.mono fun z hz ↦ le_trans hM_pos.le hz.1)
        (fun z hz ↦ hΦ_deriv z (lt_trans hM_pos hz.1))
      have hfc : (Real.sqrt 2)⁻¹ ≤ f c := by
        have hc_pos : 0 < c := lt_trans hM_pos hc.1
        have hpow_le := Real.rpow_le_rpow hαStar.le (le_trans (le_max_left αStar 1) hc.1.le) hβ.le
        have hsq_b : c ^ ((n : ℝ) * (γ - 1)) + αStar ^ ((n : ℝ) * (γ - 1)) ≤
            2 * c ^ ((n : ℝ) * (γ - 1)) := by dsimp only [αStar]; linarith
        have hden : Real.sqrt (c ^ ((n : ℝ) * (γ - 1)) + αStar ^ ((n : ℝ) * (γ - 1))) ≤
            Real.sqrt 2 * c ^ ((n : ℝ) * (γ - 1) / 2) := by
          refine le_trans (Real.sqrt_le_sqrt hsq_b) (le_of_eq ?_)
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
            Real.sqrt_eq_rpow (c ^ ((n : ℝ) * (γ - 1))), ← Real.rpow_mul hc_pos.le]
          congr 2; ring
        rw [inv_le_iff_one_le_mul₀ (Real.sqrt_pos.mpr (by norm_num))]
        simp only [f, caseB1Integrand_def]
        rw [div_mul_eq_mul_div, le_div_iff₀ (Real.sqrt_pos.mpr (add_pos
          (Real.rpow_pos_of_pos hc_pos _) (Real.rpow_pos_of_pos hαStar _))), one_mul]; linarith
      have hmul_le : (Real.sqrt a)⁻¹ * (Real.sqrt 2)⁻¹ ≤ (Φ y - Φ M) / (y - M) :=
        hslope ▸ mul_le_mul_of_nonneg_left hfc (inv_pos.mpr hsqa).le
      rw [le_div_iff₀ (sub_pos.mpr hlt)] at hmul_le; linarith
    exact tendsto_atTop_mono' atTop ((eventually_ge_atTop M).mono hlower)
      (tendsto_atTop_add_const_left atTop (Φ M) (Tendsto.const_mul_atTop
        (mul_pos (inv_pos.mpr hsqa) (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))))
        (tendsto_atTop_add_const_right atTop (-M) tendsto_id)))
  have hsurj : ∀ s ≥ -tc, ∃ y ∈ Ici (0 : ℝ), Φ y = s := fun s hs ↦ by
    obtain ⟨B, hB⟩ := (Filter.tendsto_atTop.mp hΦ_atTop s).exists_forall_of_atTop
    obtain ⟨y, hy, hΦy⟩ := intermediate_value_Icc (le_max_right B 0)
      (hΦ_cont.mono fun z hz ↦ hz.1) ⟨hΦ0.symm ▸ hs, hB (max B 0) (le_max_left B 0)⟩
    exact ⟨y, hy.1, hΦy⟩
  set G : ℝ → ℝ := Function.invFunOn Φ (Ici 0)
  have hG_mem : ∀ s ≥ -tc, G s ∈ Ici (0 : ℝ) ∧ Φ (G s) = s := fun s hs ↦
    ⟨Function.invFunOn_mem (hsurj s hs), Function.invFunOn_eq (hsurj s hs)⟩
  have hG_left : ∀ y ≥ 0, G (Φ y) = y := fun y hy ↦ by
    have hΦy_ge : -tc ≤ Φ y := hΦ0 ▸ hΦ_mono.monotoneOn (le_refl (0 : ℝ)) hy hy
    exact hΦ_mono.injOn (hG_mem (Φ y) hΦy_ge).1 hy (hG_mem (Φ y) hΦy_ge).2
  have hG_pos : ∀ s > -tc, 0 < G s := fun s hs ↦
    (hΦ_mono.lt_iff_lt (le_refl (0 : ℝ)) (hG_mem s hs.le).1).mp
      (by rw [hΦ0, (hG_mem s hs.le).2]; exact hs)
  have hG_mono : StrictMonoOn G (Ioi (-tc)) := fun s₁ hs₁ s₂ hs₂ hlt ↦
    (hΦ_mono.lt_iff_lt (hG_mem s₁ hs₁.le).1 (hG_mem s₂ hs₂.le).1).mp
      (by rw [(hG_mem s₁ hs₁.le).2, (hG_mem s₂ hs₂.le).2]; exact hlt)
  have hG_deriv : ∀ s > -tc, HasDerivAt G
      (Real.sqrt (a + 2 * |lam| / ((n : ℝ) * (γ - 1)) * (G s) ^ (-(n : ℝ) * (γ - 1)))) s :=
    fun s hs ↦ by
      have hGs_pos := hG_pos s hs
      have hcont : ContinuousAt G s := hG_mono.continuousAt_of_image_mem_nhds (Ioi_mem_nhds hs)
        (Filter.mem_of_superset (Ioi_mem_nhds hGs_pos) fun y hy ↦
          ⟨Φ y, hΦ0 ▸ hΦ_mono (le_refl (0 : ℝ)) hy.le hy, hG_left y hy.le⟩)
      convert (hΦ_deriv (G s) hGs_pos).of_local_left_inverse hcont
        (mul_pos (inv_pos.mpr hsqa) (caseB1Integrand_pos hαStar hGs_pos)).ne'
        (Filter.Eventually.mono (Ioi_mem_nhds hs) fun τ hτ ↦ (hG_mem τ hτ.le).2) using 1
      rw [mul_inv, inv_inv, ← div_eq_mul_inv, caseB1_sqrt_div_integrand hn hγ hlam ha hGs_pos]
  have hG_deriv2 : ∀ s > -tc,
      HasDerivAt (deriv G) (lam * (G s) ^ (-(n : ℝ) * (γ - 1) - 1)) s := fun s hs ↦
    second_deriv_of_sqrt_energy (a := a) hn hγ hlam (hG_pos s hs) (Or.inl rfl)
      (by have := abs_pos.mpr hlam.ne
          have := Real.rpow_pos_of_pos (hG_pos s hs) (-(n : ℝ) * (γ - 1)); positivity)
      (by simpa only [one_mul] using hG_deriv s hs)
      (Filter.Eventually.mono (Ioi_mem_nhds hs) fun τ hτ ↦ by
        simp only [one_mul]; exact (hG_deriv τ hτ).deriv)
  refine ⟨htc_pos, G, by rw [← hΦ1, hG_left 1 zero_le_one], hG_pos,
    fun s hs ↦ (hΦ_mono.le_iff_le zero_le_one (hG_mem s (by linarith)).1).mp
      (by rw [hΦ1, (hG_mem s (by linarith)).2]; exact hs),
    fun s hs ↦ (hΦ_mono.lt_iff_lt zero_le_one (hG_mem s (by linarith)).1).mp
      (by rw [hΦ1, (hG_mem s (by linarith)).2]; exact hs),
    hG_deriv, hG_deriv2, ?_, ?_⟩
  · rw [Filter.tendsto_atTop]; intro M
    filter_upwards [eventually_ge_atTop (max (Φ (max M 0)) 0)] with s hs
    obtain ⟨hmem, heq⟩ := hG_mem s (by linarith [le_max_right (Φ (max M 0)) 0])
    exact le_trans (le_max_left M 0) ((hΦ_mono.le_iff_le (le_max_right M 0) hmem).mp
      (by rw [heq]; exact le_trans (le_max_left _ _) hs))
  · refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall fun s hs ↦ hG_pos s hs⟩
    rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    have hΦε : -tc < Φ (ε / 2) :=
      hΦ0 ▸ hΦ_mono (le_refl (0 : ℝ)) (half_pos hε).le (half_pos hε)
    refine ⟨Φ (ε / 2) - (-tc), sub_pos.mpr hΦε, fun s hs hdist ↦ ?_⟩
    obtain ⟨hmem, heq⟩ := hG_mem s hs.le
    have hGs_lt : G s < ε / 2 := (hΦ_mono.lt_iff_lt hmem (half_pos hε).le).mp
      (by rw [heq]; have := (abs_lt.mp (by simpa [Real.dist_eq] using hdist)).2; linarith)
    rw [Real.dist_eq, sub_zero, abs_of_pos (hG_pos s hs)]; linarith

/-- Case (B1a) ($\lambda < 0$, $a > 0$, $\dot{\alpha}(0) = b > \sqrt{a}$, lines 1525–1531):
there exists a global $C^2$ solution $\alpha : [0, \infty) \to [1, \infty)$ of `IsAffineScaleODE`
with $\alpha(0) = 1$, $\dot{\alpha}(0) = b$, $\alpha(t) > 1$ for $t > 0$, $\dot{\alpha}(t) >
\sqrt{a}$ for all $t \ge 0$, $\alpha(t) \to +\infty$, and $\dot{\alpha}(t) \to \sqrt{a}$. -/
theorem caseB1a_exists_global_expansion {n : ℕ} (hn : 1 ≤ n) {γ lam a b : ℝ}
    (hγ : 1 < γ) (hlam : lam < 0) (ha : 0 < a) (hb : Real.sqrt a < b)
    (hE0 : b ^ 2 + aZero n γ lam = a) :
    ∃ α : ℝ → ℝ,
      α 0 = 1 ∧ deriv α 0 = b ∧
      (∀ t ≥ 0, 1 ≤ α t ∧ Real.sqrt a < deriv α t) ∧ (∀ t > 0, 1 < α t) ∧
      (∀ t ≥ 0, DifferentiableAt ℝ α t ∧ DifferentiableAt ℝ (deriv α) t ∧
        ContinuousAt (deriv (deriv α)) t ∧ IsAffineScaleODE n γ lam α t) ∧
      Tendsto α atTop atTop ∧ Tendsto (deriv α) atTop (𝓝 (Real.sqrt a)) := by
  have hβ := beta_pos hn hγ
  obtain ⟨htc, G, hG0, hG_pos, hG_ge1, hG_gt1, hG_d1, hG_d2, hG_top, _⟩ :=
    caseB1_fundamental_solution hn hγ hlam ha
  refine ⟨G, hG0, ?_, fun t ht ↦ ⟨hG_ge1 t ht, ?_⟩, hG_gt1, fun t ht ↦ ?_, hG_top, ?_⟩
  · rw [(hG_d1 0 (by linarith)).deriv, hG0, Real.one_rpow, mul_one,
      energy_init_sq hlam hE0, Real.sqrt_sq (lt_trans (Real.sqrt_pos.mpr ha) hb).le]
  · rw [(hG_d1 t (by linarith)).deriv]
    have hterm : 0 < 2 * |lam| / ((n : ℝ) * (γ - 1)) * (G t) ^ (-(n : ℝ) * (γ - 1)) :=
      mul_pos (div_pos (mul_pos two_pos (abs_pos.mpr hlam.ne)) hβ)
        (Real.rpow_pos_of_pos (hG_pos t (by linarith)) _)
    exact Real.sqrt_lt_sqrt ha.le (by linarith)
  · exact c2_of_hasDerivAt_rpow (hG_pos t (by linarith)) (hG_d1 t (by linarith)).continuousAt
      (hG_d1 t (by linarith)).differentiableAt (hG_d2 t (by linarith))
      (Filter.Eventually.mono (Ioi_mem_nhds (by linarith)) fun τ hτ ↦ (hG_d2 τ hτ).deriv)
  · rw [tendsto_congr'
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (hG_d1 t (by linarith)).deriv)]
    have hpow : Tendsto (fun t ↦ (G t) ^ (-(n : ℝ) * (γ - 1))) atTop (𝓝 0) := by
      have h2 : (fun t ↦ (G t) ^ (-(n : ℝ) * (γ - 1))) =
          (fun x : ℝ ↦ x ^ (-((n : ℝ) * (γ - 1)))) ∘ G := by ext t; simp [neg_mul]
      rw [h2]; exact (tendsto_rpow_neg_atTop hβ).comp hG_top
    exact (Real.continuous_sqrt.tendsto a).comp
      (by simpa using tendsto_const_nhds.add (hpow.const_mul (2 * |lam| / ((n : ℝ) * (γ - 1)))))

/-- Case (B1b) ($\lambda < 0$, $a > 0$, $\dot{\alpha}(0) = b < -\sqrt{a}$, lines 1532–1541):
with finite accumulation time $t_c = a^{-1/2} \int_0^1 \mathrm{caseB1Integrand}(\xi)\,d\xi > 0$,
there exists a $C^2$ solution $\alpha$ on $[0, t_c)$ of `IsAffineScaleODE` with $\alpha(0) = 1$,
$\dot{\alpha}(0) = b$, $0 < \alpha(t)$ and $\dot{\alpha}(t) < -\sqrt{a}$ on $[0, t_c)$,
$\alpha(t) \to 0^+$ (hence `IsRadialAccumulation` and `IsAccumulatingMotion`), and
$\dot{\alpha}(t) \downarrow -\infty$ as $t \uparrow t_c$. -/
theorem caseB1b_exists_finite_accumulation {n : ℕ} (hn : 1 ≤ n) {γ lam a b : ℝ}
    (hγ : 1 < γ) (hlam : lam < 0) (ha : 0 < a) (hb : b < -Real.sqrt a)
    (hE0 : b ^ 2 + aZero n γ lam = a) :
    let tc := (Real.sqrt a)⁻¹ *
      ∫ ξ in (0 : ℝ)..1, caseB1Integrand n γ (alphaStar n γ lam a) ξ
    0 < tc ∧ ∃ α : ℝ → ℝ,
      α 0 = 1 ∧ deriv α 0 = b ∧
      (∀ t ∈ Ico 0 tc, 0 < α t ∧ deriv α t < -Real.sqrt a) ∧
      (∀ t ∈ Ico 0 tc, DifferentiableAt ℝ α t ∧ DifferentiableAt ℝ (deriv α) t ∧
        ContinuousAt (deriv (deriv α)) t ∧ IsAffineScaleODE n γ lam α t) ∧
      Tendsto α (𝓝[<] tc) (𝓝[>] 0) ∧
      IsRadialAccumulation (fun t s ↦ α t * s) tc ∧
      IsAccumulatingMotion (n := n) (radialMotion (fun t s ↦ α t * s)) 0 tc ∧
      Tendsto (deriv α) (𝓝[<] tc) atBot := by
  intro tc
  have hβ := beta_pos hn hγ
  obtain ⟨htc, G, hG0, hG_pos, _, _, hG_d1, hG_d2, _, hG_zero⟩ :=
    caseB1_fundamental_solution hn hγ hlam ha
  set α : ℝ → ℝ := fun t ↦ G (-t)
  have hα_d1 : ∀ t < tc, HasDerivAt α
      (-Real.sqrt (a + 2 * |lam| / ((n : ℝ) * (γ - 1)) * (α t) ^ (-(n : ℝ) * (γ - 1)))) t :=
    fun t ht ↦ by
      simpa [α, Function.comp_def] using (hG_d1 (-t) (by linarith)).comp t (hasDerivAt_neg t)
  have hα_d2 : ∀ t < tc,
      HasDerivAt (deriv α) (lam * (α t) ^ (-(n : ℝ) * (γ - 1) - 1)) t := fun t ht ↦ by
    have h0 : HasDerivAt (fun τ ↦ -deriv G (-τ))
        (lam * (α t) ^ (-(n : ℝ) * (γ - 1) - 1)) t :=
      (((hG_d2 (-t) (by linarith)).comp t (hasDerivAt_neg t)).neg).congr_deriv
        (by dsimp only [α]; ring)
    exact h0.congr_of_eventuallyEq
      (Filter.Eventually.mono (Iio_mem_nhds ht) fun τ hτ ↦ by
        dsimp only
        rw [(hα_d1 τ hτ).deriv, (hG_d1 (-τ) (by linarith)).deriv])
  have hα_zero : Tendsto α (𝓝[<] tc) (𝓝[>] 0) := hG_zero.comp (tendsto_nhdsWithin_iff.mpr
    ⟨(continuous_neg.tendsto tc).mono_left nhdsWithin_le_nhds,
     eventually_nhdsWithin_of_forall fun t ht ↦ by change -tc < -t; linarith [mem_Iio.mp ht]⟩)
  have hacc := affine_radial_accumulation_of_tendsto_zero htc
    (hα_zero.mono_right nhdsWithin_le_nhds)
  refine ⟨htc, α, by simp [α, hG0], ?_, ?_, ?_, hα_zero, hacc.1, hacc.2 n,
    tendsto_neg_sqrt_affine_atBot (div_pos (mul_pos two_pos (abs_pos.mpr hlam.ne)) hβ) hβ hα_zero
      (eventually_nhdsWithin_of_forall fun t ht ↦ by rw [(hα_d1 t ht).deriv, neg_mul])⟩
  · rw [(hα_d1 0 htc).deriv]; simp only [α, neg_zero, hG0, Real.one_rpow, mul_one]
    rw [energy_init_sq hlam hE0, Real.sqrt_sq_eq_abs,
      abs_of_neg (lt_trans hb (neg_lt_zero.mpr (Real.sqrt_pos.mpr ha))), neg_neg]
  · intro t ⟨_, hlt⟩
    refine ⟨hG_pos (-t) (by linarith), ?_⟩
    rw [(hα_d1 t hlt).deriv]
    have hterm : 0 < 2 * |lam| / ((n : ℝ) * (γ - 1)) * (α t) ^ (-(n : ℝ) * (γ - 1)) :=
      mul_pos (div_pos (mul_pos two_pos (abs_pos.mpr hlam.ne)) hβ)
        (Real.rpow_pos_of_pos (hG_pos (-t) (by linarith)) _)
    linarith [Real.sqrt_lt_sqrt ha.le (show a < a +
      2 * |lam| / ((n : ℝ) * (γ - 1)) * (α t) ^ (-(n : ℝ) * (γ - 1)) by linarith)]
  · exact fun t ⟨_, hlt⟩ ↦ c2_of_hasDerivAt_rpow (hG_pos (-t) (by linarith))
      (hα_d1 t hlt).continuousAt (hα_d1 t hlt).differentiableAt (hα_d2 t hlt)
      (Filter.Eventually.mono (Iio_mem_nhds hlt) fun τ hτ ↦ (hα_d2 τ hτ).deriv)

end CaseB1

/-! ### Case (B2): $\lambda < 0$ and $a_0 \le a < 0$ -/

section CaseB2

/-- Integrand in `\label{alpha_formula3}` for Case (B2) ($\lambda < 0$, $a_0 \le a < 0$):
$\xi^{n(\gamma - 1)/2} / \sqrt{\alpha_*^{n(\gamma - 1)} - \xi^{n(\gamma - 1)}}$. -/
def caseB2Integrand (n : ℕ) (γ αStar ξ : ℝ) : ℝ :=
  ξ ^ ((n : ℝ) * (γ - 1) / 2) /
    Real.sqrt (αStar ^ ((n : ℝ) * (γ - 1)) - ξ ^ ((n : ℝ) * (γ - 1)))

theorem caseB2Integrand_def (n : ℕ) (γ αStar ξ : ℝ) :
    caseB2Integrand n γ αStar ξ =
      ξ ^ ((n : ℝ) * (γ - 1) / 2) /
        Real.sqrt (αStar ^ ((n : ℝ) * (γ - 1)) - ξ ^ ((n : ℝ) * (γ - 1))) := by rfl

private lemma caseB2Integrand_continuousOn {n : ℕ} (hn : 1 ≤ n) {γ αStar : ℝ} (hγ : 1 < γ) :
    ContinuousOn (caseB2Integrand n γ αStar) (Ico 0 αStar) :=
  (Real.continuous_rpow_const (by have := beta_pos hn hγ; linarith)).continuousOn.div
    (continuous_const.sub (Real.continuous_rpow_const (beta_pos hn hγ).le)).sqrt.continuousOn
    fun _ hξ ↦ (Real.sqrt_pos.mpr (sub_pos.mpr (Real.rpow_lt_rpow hξ.1 hξ.2
      (beta_pos hn hγ)))).ne'

private lemma caseB2Integrand_pos {n : ℕ} (hn : 1 ≤ n) {γ αStar ξ : ℝ}
    (hγ : 1 < γ) (hξ0 : 0 < ξ) (hξ1 : ξ < αStar) : 0 < caseB2Integrand n γ αStar ξ :=
  div_pos (Real.rpow_pos_of_pos hξ0 _)
    (Real.sqrt_pos.mpr (sub_pos.mpr (Real.rpow_lt_rpow hξ0.le hξ1 (beta_pos hn hγ))))

private lemma caseB2Integrand_measurable (n : ℕ) (γ αStar : ℝ) :
    Measurable (caseB2Integrand n γ αStar) :=
  (measurable_id.pow_const _).div ((measurable_const.sub (measurable_id.pow_const _)).sqrt)

/-- Remark 9.2: for $n \ge 1$, $\gamma > 1$, $\alpha_* > 0$, the integrand
$\xi^{n(\gamma - 1)/2} / \sqrt{\alpha_*^{n(\gamma - 1)} - \xi^{n(\gamma - 1)}}$ is integrable on
$[0, \alpha_*]$ (with an inverse-square-root singularity at $\xi = \alpha_*^-$). -/
theorem caseB2_remark_intgrbl2 {n : ℕ} (hn : 1 ≤ n) {γ αStar : ℝ}
    (hγ : 1 < γ) (hαStar : 0 < αStar) :
    IntervalIntegrable (caseB2Integrand n γ αStar) volume 0 αStar := by
  have hβ := beta_pos hn hγ
  set β := (n : ℝ) * (γ - 1)
  have hleft : IntervalIntegrable (caseB2Integrand n γ αStar) volume 0 (αStar / 2) :=
    ((caseB2Integrand_continuousOn hn hγ).mono (by
      rw [uIcc_of_le (half_pos hαStar).le]
      exact fun x ⟨hx1, hx2⟩ ↦ ⟨hx1, by linarith⟩)).intervalIntegrable
  set m : ℝ := β * min ((αStar / 2) ^ (β - 1)) (αStar ^ (β - 1))
  have hm_pos : 0 < m := mul_pos hβ (lt_min (Real.rpow_pos_of_pos (half_pos hαStar) _)
    (Real.rpow_pos_of_pos hαStar _))
  set C : ℝ := αStar ^ (β / 2) / Real.sqrt m
  have hdom : IntervalIntegrable (fun ξ : ℝ ↦ C * (αStar - ξ) ^ (-(1 / 2 : ℝ)))
      volume (αStar / 2) αStar := by
    have h2 := ((intervalIntegral.intervalIntegrable_rpow' (by norm_num : -(1 : ℝ) < -(1 / 2 : ℝ))
      (a := 0) (b := αStar / 2)).comp_sub_left αStar).symm
    exact (by convert h2 using 1 <;> ring :
      IntervalIntegrable (fun ξ : ℝ ↦ (αStar - ξ) ^ (-(1 / 2 : ℝ)))
        volume (αStar / 2) αStar).const_mul C
  refine hleft.trans (hdom.mono_fun' (caseB2Integrand_measurable n γ αStar).aestronglyMeasurable ?_)
  filter_upwards [ae_restrict_mem measurableSet_uIoc,
    ae_restrict_of_ae (mem_ae_iff.mpr (by rw [compl_compl]; exact measure_singleton αStar))]
    with ξ hξ hξ_ne
  rw [uIoc_of_le (by linarith : αStar / 2 ≤ αStar)] at hξ
  have hξ_lt : ξ < αStar := lt_of_le_of_ne hξ.2 hξ_ne
  have hξ_pos : 0 < ξ := lt_trans (half_pos hαStar) hξ.1
  obtain ⟨η, ⟨hη1, hη2⟩, hslope⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ β)
    (fun x ↦ β * x ^ (β - 1)) hξ_lt (Real.continuous_rpow_const hβ.le).continuousOn
    (fun x hx ↦ by
      simpa using (hasDerivAt_id' x).rpow_const (p := β) (Or.inl (lt_trans hξ_pos hx.1).ne'))
  have hη_pow : min ((αStar / 2) ^ (β - 1)) (αStar ^ (β - 1)) ≤ η ^ (β - 1) := by
    rcases le_or_gt 0 (β - 1) with hge | hlt
    · exact le_trans (min_le_left _ _)
        (Real.rpow_le_rpow (half_pos hαStar).le (le_trans hξ.1.le hη1.le) hge)
    · exact le_trans (min_le_right _ _)
        (Real.rpow_le_rpow_of_nonpos (lt_trans hξ_pos hη1) hη2.le hlt.le)
  have hsub_pos : 0 < αStar - ξ := sub_pos.mpr hξ_lt
  have hdiff_ge : m * (αStar - ξ) ≤ αStar ^ β - ξ ^ β := by
    rw [show αStar ^ β - ξ ^ β = β * η ^ (β - 1) * (αStar - ξ) by
      rw [hslope]; field_simp [hsub_pos.ne']]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη_pow hβ.le) hsub_pos.le
  rw [Real.norm_of_nonneg (caseB2Integrand_pos hn hγ hξ_pos hξ_lt).le, caseB2Integrand_def,
    show (αStar - ξ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (αStar - ξ))⁻¹ by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hsub_pos.le],
    show C * (Real.sqrt (αStar - ξ))⁻¹ = αStar ^ (β / 2) / (Real.sqrt m * Real.sqrt (αStar - ξ)) by
      simp only [C]; ring]
  exact div_le_div₀ (Real.rpow_nonneg hαStar.le _)
    (Real.rpow_le_rpow hξ_pos.le hξ_lt.le (by positivity))
    (mul_pos (Real.sqrt_pos.mpr hm_pos) (Real.sqrt_pos.mpr hsub_pos))
    (by rw [← Real.sqrt_mul hm_pos.le]; exact Real.sqrt_le_sqrt hdiff_ge)

private lemma caseB2_integral_pos_of_lt {n : ℕ} (hn : 1 ≤ n) {γ αStar u v : ℝ}
    (hγ : 1 < γ) (hαStar : 0 < αStar) (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ αStar) :
    0 < ∫ ξ in u..v, caseB2Integrand n γ αStar ξ := by
  set m := (u + v) / 2
  have hm1 : u < m := by dsimp only [m]; linarith
  have hm2 : m < v := by dsimp only [m]; linarith
  have hm_pos : 0 < m := lt_of_le_of_lt hu hm1
  have hm_lt : m < αStar := lt_of_lt_of_le hm2 hv
  have hint0 := caseB2_remark_intgrbl2 hn hγ hαStar
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hint0.mono_set (by
      rw [uIcc_of_le hαStar.le]
      exact uIcc_subset_Icc ⟨hu, le_trans hm1.le hm_lt.le⟩ ⟨le_trans hu hm1.le, hm_lt.le⟩))
    (hint0.mono_set (by
      rw [uIcc_of_le hαStar.le]
      exact uIcc_subset_Icc ⟨le_trans hu hm1.le, hm_lt.le⟩
        ⟨le_trans hu (le_trans hm1.le hm2.le), hv⟩))]
  have hpos_l : 0 < ∫ ξ in u..m, caseB2Integrand n γ αStar ξ :=
    intervalIntegral.integral_pos hm1
      ((caseB2Integrand_continuousOn hn hγ).mono fun x ⟨h1, h2⟩ ↦
        ⟨le_trans hu h1, lt_of_le_of_lt h2 hm_lt⟩)
      (fun x hx ↦ (caseB2Integrand_pos hn hγ (lt_of_le_of_lt hu hx.1)
        (lt_of_le_of_lt hx.2 hm_lt)).le)
      ⟨m, ⟨hm1.le, le_rfl⟩, caseB2Integrand_pos hn hγ hm_pos hm_lt⟩
  have hnonneg_r : 0 ≤ ∫ ξ in m..v, caseB2Integrand n γ αStar ξ :=
    intervalIntegral.integral_nonneg hm2.le fun x ⟨hx1, hx2⟩ ↦ by
      rcases eq_or_lt_of_le (le_trans hx2 hv) with rfl | hlt
      · simp [caseB2Integrand_def]
      · exact (caseB2Integrand_pos hn hγ (lt_of_lt_of_le hm_pos hx1) hlt).le
  linarith

private lemma caseB2_energy_sq_eq {n : ℕ} (hn : 1 ≤ n) {γ lam a y : ℝ}
    (hγ : 1 < γ) (hlam : lam < 0) (ha_neg : a < 0) (hy : 0 < y) :
    a + 2 * |lam| / ((n : ℝ) * (γ - 1)) * y ^ (-(n : ℝ) * (γ - 1)) =
      |a| * ((alphaStar n γ lam a) ^ ((n : ℝ) * (γ - 1)) - y ^ ((n : ℝ) * (γ - 1))) /
        y ^ ((n : ℝ) * (γ - 1)) := by
  have hβ := beta_pos hn hγ
  have hpow_ne : y ^ ((n : ℝ) * (γ - 1)) ≠ 0 := (Real.rpow_pos_of_pos hy _).ne'
  rw [alphaStar_rpow_beta hn hγ hlam.ne ha_neg.ne, abs_of_neg ha_neg, neg_mul, Real.rpow_neg hy.le]
  field_simp [hβ.ne', ha_neg.ne, hpow_ne]; ring

private lemma caseB2_rad_pos {n : ℕ} (hn : 1 ≤ n) {γ lam a y : ℝ}
    (hγ : 1 < γ) (hlam : lam < 0) (ha_neg : a < 0) (hy0 : 0 < y)
    (hy1 : y < alphaStar n γ lam a) :
    0 < a + 2 * |lam| / ((n : ℝ) * (γ - 1)) * y ^ (-(n : ℝ) * (γ - 1)) := by
  rw [caseB2_energy_sq_eq hn hγ hlam ha_neg hy0]
  exact div_pos (mul_pos (abs_pos.mpr ha_neg.ne)
    (sub_pos.mpr (Real.rpow_lt_rpow hy0.le hy1 (beta_pos hn hγ)))) (Real.rpow_pos_of_pos hy0 _)

private lemma caseB2_lt_alphaStar {n : ℕ} (hn : 1 ≤ n) {γ lam a y v : ℝ}
    (hγ : 1 < γ) (hlam : lam < 0) (ha_neg : a < 0) (hy : 0 < y) (hv : v ≠ 0)
    (hE : affineEnergy n γ lam y v = a) : y < alphaStar n γ lam a := by
  have hβ := beta_pos hn hγ
  have hαStar := alphaStar_pos hn hγ hlam.ne ha_neg.ne
  have hsq : v ^ 2 = a + 2 * |lam| / ((n : ℝ) * (γ - 1)) * y ^ (-(n : ℝ) * (γ - 1)) := by
    rw [affineEnergy_def] at hE; rw [abs_of_neg hlam, mul_neg, neg_div]; linarith
  rw [caseB2_energy_sq_eq hn hγ hlam ha_neg hy] at hsq
  have hpos : 0 < |a| * ((alphaStar n γ lam a) ^ ((n : ℝ) * (γ - 1)) -
      y ^ ((n : ℝ) * (γ - 1))) / y ^ ((n : ℝ) * (γ - 1)) := hsq ▸ sq_pos_of_ne_zero hv
  exact (Real.rpow_lt_rpow_iff hy.le hαStar.le hβ).mp (sub_pos.mp (pos_of_mul_pos_right
    ((div_pos_iff_of_pos_right (Real.rpow_pos_of_pos hy _)).mp hpos) (abs_nonneg a)))

private lemma caseB2_sqrt_div_integrand {n : ℕ} (hn : 1 ≤ n) {γ lam a y : ℝ}
    (hγ : 1 < γ) (hlam : lam < 0) (ha_neg : a < 0) (hy0 : 0 < y)
    (hy1 : y < alphaStar n γ lam a) :
    Real.sqrt |a| / caseB2Integrand n γ (alphaStar n γ lam a) y =
      Real.sqrt (a + 2 * |lam| / ((n : ℝ) * (γ - 1)) * y ^ (-(n : ℝ) * (γ - 1))) := by
  have hnum_pos : 0 < (alphaStar n γ lam a) ^ ((n : ℝ) * (γ - 1)) - y ^ ((n : ℝ) * (γ - 1)) :=
    sub_pos.mpr (Real.rpow_lt_rpow hy0.le hy1 (beta_pos hn hγ))
  have hy_half : y ^ ((n : ℝ) * (γ - 1) / 2) = Real.sqrt (y ^ ((n : ℝ) * (γ - 1))) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hy0.le]; congr 1; ring
  rw [caseB2_energy_sq_eq hn hγ hlam ha_neg hy0, caseB2Integrand_def, hy_half,
    Real.sqrt_div (mul_nonneg (abs_nonneg a) hnum_pos.le), Real.sqrt_mul (abs_nonneg a)]
  field_simp [(Real.sqrt_pos.mpr hnum_pos).ne',
    (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hy0 _)).ne']

private lemma caseB2_integral_slope {n : ℕ} (hn : 1 ≤ n) {γ lam a t₁ t₂ sgn : ℝ} {α : ℝ → ℝ}
    (hγ : 1 < γ) (hlam : lam < 0) (ha_neg : a < 0) (ht : t₁ ≤ t₂)
    (hα_cont : ContinuousOn α (Icc t₁ t₂))
    (hα_range : ∀ τ ∈ Icc t₁ t₂, α τ ∈ Icc 0 (alphaStar n γ lam a))
    (hα_pos : ∀ τ ∈ Ioo t₁ t₂, 0 < α τ) (hα_diff : ∀ τ ∈ Ioo t₁ t₂, DifferentiableAt ℝ α τ)
    (hE : ∀ τ ∈ Ioo t₁ t₂, affineEnergy n γ lam (α τ) (deriv α τ) = a)
    (hsgn : sgn = 1 ∨ sgn = -1)
    (hsign : ∀ τ ∈ Ioo t₁ t₂, 0 < sgn * deriv α τ) :
    ∫ ξ in α t₁..α t₂, caseB2Integrand n γ (alphaStar n γ lam a) ξ =
      sgn * Real.sqrt |a| * (t₂ - t₁) := by
  set αStar := alphaStar n γ lam a
  have hαStar := alphaStar_pos hn hγ hlam.ne ha_neg.ne
  have hf_cont := caseB2Integrand_continuousOn (αStar := αStar) hn hγ
  have hint0 := caseB2_remark_intgrbl2 hn hγ hαStar
  set P : ℝ → ℝ := fun y ↦ ∫ ξ in α t₁..y, caseB2Integrand n γ αStar ξ
  have hP_cont : ContinuousOn P (Icc 0 αStar) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval' hint0
      (by rw [uIcc_of_le hαStar.le]; exact hα_range t₁ ⟨le_rfl, ht⟩)
    rwa [uIcc_of_le hαStar.le] at h1
  have hg_deriv : ∀ τ ∈ Ioo t₁ t₂, HasDerivAt (P ∘ α) (sgn * Real.sqrt |a|) τ := fun τ hτ ↦ by
    have hατ_pos := hα_pos τ hτ
    have hα'_ne : deriv α τ ≠ 0 := fun h0 ↦ by
      have := hsign τ hτ; rw [h0, mul_zero] at this; exact lt_irrefl 0 this
    have hατ_lt := caseB2_lt_alphaStar hn hγ hlam ha_neg hατ_pos hα'_ne (hE τ hτ)
    have hcomp := HasDerivAt.comp τ (intervalIntegral.integral_hasDerivAt_right
      (hint0.mono_set (by
        rw [uIcc_of_le hαStar.le]
        exact uIcc_subset_Icc (hα_range t₁ ⟨le_rfl, ht⟩) ⟨hατ_pos.le, hατ_lt.le⟩))
      ((caseB2Integrand_measurable n γ αStar).aestronglyMeasurable.stronglyMeasurableAtFilter)
      (hf_cont.continuousAt (Ico_mem_nhds hατ_pos hατ_lt))) (hα_diff τ hτ).hasDerivAt
    have hsq : (deriv α τ) ^ 2 =
        a + 2 * |lam| / ((n : ℝ) * (γ - 1)) * (α τ) ^ (-(n : ℝ) * (γ - 1)) := by
      have h := hE τ hτ; rw [affineEnergy_def] at h
      rw [abs_of_neg hlam, mul_neg, neg_div]; linarith
    have hprod : caseB2Integrand n γ αStar (α τ) * deriv α τ = sgn * Real.sqrt |a| := by
      have hdiv := caseB2_sqrt_div_integrand hn hγ hlam ha_neg hατ_pos hατ_lt
      rw [← hsq, Real.sqrt_sq_eq_abs] at hdiv
      have hf_ne := (caseB2Integrand_pos hn hγ hατ_pos hατ_lt).ne'
      rcases hsgn with rfl | rfl
      · rw [abs_of_pos (show 0 < deriv α τ by linarith [hsign τ hτ])] at hdiv
        rw [← hdiv, one_mul, mul_div_cancel₀ _ hf_ne]
      · rw [abs_of_neg (show deriv α τ < 0 by linarith [hsign τ hτ])] at hdiv
        have h' : deriv α τ = -(Real.sqrt |a| / caseB2Integrand n γ αStar (α τ)) := by linarith
        rw [h', mul_neg, mul_div_cancel₀ _ hf_ne]; ring
    exact hcomp.congr_deriv hprod
  simpa [P] using sub_eq_mul_of_hasDerivAt_const ht (hP_cont.comp hα_cont hα_range) hg_deriv

/-- Case (B2a) pre-stagnation integral formula (`\label{alpha_formula3}`, `$+$` sign,
lines 1564–1578): while $\dot{\alpha} > 0$ on $(0, t)$,
$\int_1^{\alpha(t)} \mathrm{caseB2Integrand}(\xi)\,d\xi = \sqrt{|a|}\,t$. -/
theorem caseB2_alpha_formula_pre_stagnation {n : ℕ} (hn : 1 ≤ n) {γ lam a t : ℝ} {α : ℝ → ℝ}
    (hγ : 1 < γ) (hlam : lam < 0) (ha_neg : a < 0) (ht : 0 ≤ t) (hα0 : α 0 = 1)
    (hα_cont : ContinuousOn α (Icc 0 t))
    (hα_range : ∀ τ ∈ Icc 0 t, α τ ∈ Icc 0 (alphaStar n γ lam a))
    (hα_pos : ∀ τ ∈ Ioo 0 t, 0 < α τ) (hα_diff : ∀ τ ∈ Ioo 0 t, DifferentiableAt ℝ α τ)
    (hE : ∀ τ ∈ Ioo 0 t, affineEnergy n γ lam (α τ) (deriv α τ) = a)
    (hpos : ∀ τ ∈ Ioo 0 t, 0 < deriv α τ) :
    ∫ ξ in (1 : ℝ)..α t, caseB2Integrand n γ (alphaStar n γ lam a) ξ = Real.sqrt |a| * t := by
  simpa [hα0] using caseB2_integral_slope hn hγ hlam ha_neg ht hα_cont hα_range hα_pos hα_diff hE
    (Or.inl rfl) (fun τ hτ ↦ by simpa using hpos τ hτ)

/-- Case (B2b) integral formula (`\label{alpha_formula3}`, `$-$` sign, lines 1564–1590): when
$\dot{\alpha}(0) \le 0$ and $\dot{\alpha} < 0$ on $(0, t)$,
$\int_1^{\alpha(t)} \mathrm{caseB2Integrand}(\xi)\,d\xi = -\sqrt{|a|}\,t$. -/
theorem caseB2b_alpha_formula {n : ℕ} (hn : 1 ≤ n) {γ lam a t : ℝ} {α : ℝ → ℝ}
    (hγ : 1 < γ) (hlam : lam < 0) (ha_neg : a < 0) (ht : 0 ≤ t) (hα0 : α 0 = 1)
    (hα_cont : ContinuousOn α (Icc 0 t))
    (hα_range : ∀ τ ∈ Icc 0 t, α τ ∈ Icc 0 (alphaStar n γ lam a))
    (hα_pos : ∀ τ ∈ Ioo 0 t, 0 < α τ) (hα_diff : ∀ τ ∈ Ioo 0 t, DifferentiableAt ℝ α τ)
    (hE : ∀ τ ∈ Ioo 0 t, affineEnergy n γ lam (α τ) (deriv α τ) = a)
    (hneg : ∀ τ ∈ Ioo 0 t, deriv α τ < 0) :
    ∫ ξ in (1 : ℝ)..α t, caseB2Integrand n γ (alphaStar n γ lam a) ξ = -Real.sqrt |a| * t := by
  simpa [hα0] using caseB2_integral_slope hn hγ hlam ha_neg ht hα_cont hα_range hα_pos hα_diff hE
    (Or.inr rfl) (fun τ hτ ↦ by linarith [hneg τ hτ])

/-- Repaired Case (B2a) post-stagnation integral formula (repairing lines 1577–1578):
after stagnation at $t_*$ ($\alpha(t_*) = \alpha_*$, $\int_1^{\alpha_*} = \sqrt{|a|}\,t_*$),
for $t \ge t_*$ with $\dot{\alpha} < 0$ on $(t_*, t)$, we have
$\int_{\alpha(t)}^{\alpha_*} \mathrm{caseB2Integrand}(\xi)\,d\xi = \sqrt{|a|}\,(t - t_*)$ and
$\int_1^{\alpha(t)} \mathrm{caseB2Integrand}(\xi)\,d\xi = \sqrt{|a|}\,(2 t_* - t)$. -/
theorem caseB2a_post_stagnation_formula_repaired {n : ℕ} (hn : 1 ≤ n) {γ lam a tStar t : ℝ}
    {α : ℝ → ℝ} (hγ : 1 < γ) (hlam : lam < 0) (ha_ge : aZero n γ lam ≤ a) (ha_neg : a < 0)
    (ht : tStar ≤ t) (hαStar_eq : α tStar = alphaStar n γ lam a)
    (htStar_eq : ∫ ξ in (1 : ℝ)..alphaStar n γ lam a,
      caseB2Integrand n γ (alphaStar n γ lam a) ξ = Real.sqrt |a| * tStar)
    (hα_cont : ContinuousOn α (Icc tStar t))
    (hα_range : ∀ τ ∈ Icc tStar t, α τ ∈ Icc 0 (alphaStar n γ lam a))
    (hα_pos : ∀ τ ∈ Ioo tStar t, 0 < α τ) (hα_diff : ∀ τ ∈ Ioo tStar t, DifferentiableAt ℝ α τ)
    (hE : ∀ τ ∈ Ioo tStar t, affineEnergy n γ lam (α τ) (deriv α τ) = a)
    (hneg : ∀ τ ∈ Ioo tStar t, deriv α τ < 0) :
    (∫ ξ in α t..alphaStar n γ lam a, caseB2Integrand n γ (alphaStar n γ lam a) ξ =
      Real.sqrt |a| * (t - tStar)) ∧
    (∫ ξ in (1 : ℝ)..α t, caseB2Integrand n γ (alphaStar n γ lam a) ξ =
      Real.sqrt |a| * (2 * tStar - t)) := by
  set αStar := alphaStar n γ lam a
  have hαStar_pos := alphaStar_pos hn hγ hlam.ne ha_neg.ne
  have hαStar_ge1 := (alphaStar_ge_one_of_neg hn hγ hlam ha_ge ha_neg).1
  have h1 := caseB2_integral_slope hn hγ hlam ha_neg ht hα_cont hα_range hα_pos hα_diff hE
    (Or.inr rfl) (fun τ hτ ↦ by linarith [hneg τ hτ])
  rw [hαStar_eq] at h1
  have hpart1 : ∫ ξ in α t..αStar, caseB2Integrand n γ αStar ξ = Real.sqrt |a| * (t - tStar) := by
    rw [intervalIntegral.integral_symm αStar (α t), h1]; ring
  refine ⟨hpart1, ?_⟩
  have hint0 := caseB2_remark_intgrbl2 hn hγ hαStar_pos
  have hadd : (∫ ξ in (1 : ℝ)..α t, caseB2Integrand n γ αStar ξ) +
      (∫ ξ in α t..αStar, caseB2Integrand n γ αStar ξ) =
      ∫ ξ in (1 : ℝ)..αStar, caseB2Integrand n γ αStar ξ :=
    intervalIntegral.integral_add_adjacent_intervals
      (hint0.mono_set (by
        rw [uIcc_of_le (hαStar_pos.le : (0 : ℝ) ≤ αStar)]
        exact uIcc_subset_Icc ⟨zero_le_one, hαStar_ge1⟩ (hα_range t ⟨ht, le_rfl⟩)))
      (hint0.mono_set (by
        rw [uIcc_of_le (hαStar_pos.le : (0 : ℝ) ≤ αStar)]
        exact uIcc_subset_Icc (hα_range t ⟨ht, le_rfl⟩) ⟨hαStar_pos.le, le_rfl⟩))
  linarith

/-- Erratum counterexample for Section 9.2 Case (B2a) (lines 1577–1578 of `arXiv:2604.22073v1`):
with $n = 3$, $\gamma = 5/3$, $\lambda = -2$, $a = -1$, $b = 1$, the exact solution
$\alpha(t) = \sqrt{-t^2 + 2 t + 1}$ satisfies `IsAffineScaleODE`, $\alpha(0) = 1$,
$\dot{\alpha}(0) = 1 > 0$, stagnation at $t_* = 1$ ($\alpha(1) = \alpha_* = \sqrt{2}$,
$\dot{\alpha}(1) = 0$), and accumulation at $t_c = 1 + \sqrt{2}$, yet at $t = 2 \in (t_*, t_c)$
we have $\alpha(2) = 1$, so $\int_1^{\alpha(2)} \mathrm{caseB2Integrand}(\xi)\,d\xi = 0 \ne
-\sqrt{|-1|} \cdot 2$. -/
theorem erratum_caseB2a_post_stagnation_sign_counterexample :
    let α := alphaQuad (-1) 1
    let tc := 1 + Real.sqrt 2
    α 0 = 1 ∧ deriv α 0 = 1 ∧
      α 1 = alphaStar 3 (5 / 3) (-2) (-1) ∧ deriv α 1 = 0 ∧
      (∀ t ∈ Ico 0 tc, 0 < α t ∧ IsAffineScaleODE 3 (5 / 3) (-2) α t ∧
        affineEnergy 3 (5 / 3) (-2) (α t) (deriv α t) = -1) ∧
      (1 : ℝ) < 2 ∧ (2 : ℝ) < tc ∧ α 2 = 1 ∧
      ∫ ξ in (1 : ℝ)..α 2, caseB2Integrand 3 (5 / 3) (alphaStar 3 (5 / 3) (-2) (-1)) ξ ≠
        -Real.sqrt |(-1 : ℝ)| * 2 := by
  intro α tc
  have hβ : ((3 : ℕ) : ℝ) * ((5 / 3 : ℝ) - 1) = 2 := by norm_num
  have hsqrt2_gt1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hq : ∀ t ∈ Ico (0 : ℝ) tc, 0 < (-1 : ℝ) * t ^ 2 + 2 * 1 * t + 1 := fun t ⟨_, hlt⟩ ↦ by
    have hsq : (t - 1) ^ 2 < (Real.sqrt 2) ^ 2 := by
      have h1 : |t - 1| < Real.sqrt 2 := by rw [abs_lt]; constructor <;> linarith
      nlinarith [sq_abs (t - 1), abs_nonneg (t - 1), Real.sqrt_nonneg 2]
    rw [Real.sq_sqrt (by norm_num)] at hsq; nlinarith
  have hα2 : α 2 = 1 := by simp only [α, alphaQuad_def]; norm_num
  refine ⟨alphaQuad_zero (-1) 1, deriv_alphaQuad_zero (-1) 1,
    by rw [show α 1 = Real.sqrt 2 by simp only [α, alphaQuad_def]; norm_num,
      alphaStar_def, Real.sqrt_eq_rpow]; norm_num,
    by simpa [α] using (hasDerivAt_alphaQuad (a := -1) (b := 1) (t := 1) (by norm_num)).deriv,
    fun t ht ↦ ?_, by norm_num, by linarith, hα2,
    by rw [hα2, intervalIntegral.integral_same]; norm_num⟩
  have hqt := hq t ht
  have hpos : 0 < α t := by simp only [α, alphaQuad_def]; exact Real.sqrt_pos.mpr hqt
  refine ⟨hpos, ?_, ?_⟩
  · rw [isAffineScaleODE_iff]
    have h := alphaQuad_isAffineScaleODE (n := 3) (γ := 5 / 3) (a := -1) (b := 1) hβ hqt
    rw [isAffineScaleODE_iff] at h; convert h using 2; norm_num
  · rw [affineEnergy_def, (hasDerivAt_alphaQuad hqt).deriv]
    have hsq : (alphaQuad (-1) 1 t) ^ 2 = -t ^ 2 + 2 * t + 1 := by
      simpa [alphaQuad_def] using Real.sq_sqrt hqt.le
    rw [show -((3 : ℕ) : ℝ) * ((5 / 3 : ℝ) - 1) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hpos.le, Real.rpow_natCast]
    dsimp only [α] at hpos ⊢; field_simp [hpos.ne']; rw [hsq]
    ring_nf at *

/-- Fundamental even $C^2$ solution $\tilde{H}$ on $(-T_0, T_0)$ for Case (B2) ($\lambda < 0$,
$a_0 \le a < 0$), smooth across the turning point $u = 0$ where $\tilde{H}(0) = \alpha_*$ and
$\tilde{H}'(0) = 0$. -/
private lemma caseB2_fundamental_solution {n : ℕ} (hn : 1 ≤ n) {γ lam a : ℝ}
    (hγ : 1 < γ) (hlam : lam < 0) (ha_neg : a < 0) :
    let αStar := alphaStar n γ lam a
    let T₀ := (Real.sqrt |a|)⁻¹ * ∫ ξ in (0 : ℝ)..αStar, caseB2Integrand n γ αStar ξ
    0 < T₀ ∧ ∃ H : ℝ → ℝ,
      H 0 = αStar ∧ deriv H 0 = 0 ∧
      (∀ u ∈ Ioo (-T₀) T₀, 0 < H u ∧ H u ≤ αStar) ∧
      (∀ u ∈ Ioo (-T₀) T₀, u ≠ 0 → H u < αStar) ∧
      (∀ y ∈ Icc (0 : ℝ) αStar,
        let s := (Real.sqrt |a|)⁻¹ * ∫ ξ in y..αStar, caseB2Integrand n γ αStar ξ
        s ∈ Icc 0 T₀ ∧ H s = y ∧ H (-s) = y) ∧
      (∀ u ∈ Ioo 0 T₀, HasDerivAt H
        (-Real.sqrt (a + 2 * |lam| / ((n : ℝ) * (γ - 1)) * (H u) ^ (-(n : ℝ) * (γ - 1)))) u) ∧
      (∀ u ∈ Ioo (-T₀) 0, HasDerivAt H
        (Real.sqrt (a + 2 * |lam| / ((n : ℝ) * (γ - 1)) * (H u) ^ (-(n : ℝ) * (γ - 1)))) u) ∧
      (∀ u ∈ Ioo (-T₀) T₀, DifferentiableAt ℝ H u ∧
        HasDerivAt (deriv H) (lam * (H u) ^ (-(n : ℝ) * (γ - 1) - 1)) u) ∧
      Tendsto H (𝓝[<] T₀) (𝓝[>] 0) := by
  intro αStar T₀
  have hβ := beta_pos hn hγ
  have hαStar := alphaStar_pos hn hγ hlam.ne ha_neg.ne
  have hsqa : 0 < Real.sqrt |a| := Real.sqrt_pos.mpr (abs_pos.mpr ha_neg.ne)
  set f := caseB2Integrand n γ αStar
  have hint0 := caseB2_remark_intgrbl2 hn hγ hαStar
  have hf_cont : ContinuousOn f (Ico 0 αStar) := caseB2Integrand_continuousOn hn hγ
  have hT₀_pos : 0 < T₀ :=
    mul_pos (inv_pos.mpr hsqa) (caseB2_integral_pos_of_lt hn hγ hαStar le_rfl hαStar le_rfl)
  set S : ℝ → ℝ := fun y ↦ (Real.sqrt |a|)⁻¹ * ∫ ξ in y..αStar, f ξ
  have hS_eq : S = fun y ↦ (Real.sqrt |a|)⁻¹ * -(∫ ξ in αStar..y, f ξ) :=
    funext fun y ↦ by simp only [S, intervalIntegral.integral_symm αStar y]
  have hS_cont : ContinuousOn S (Icc 0 αStar) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval' hint0
      (by rw [uIcc_of_le hαStar.le]; exact ⟨hαStar.le, le_rfl⟩)
    rw [uIcc_of_le hαStar.le] at h1; rw [hS_eq]; exact h1.neg.const_mul (Real.sqrt |a|)⁻¹
  have hS_deriv : ∀ y ∈ Ioo 0 αStar, HasDerivAt S (-((Real.sqrt |a|)⁻¹ * f y)) y := fun y hy ↦ by
    rw [hS_eq]; simpa [mul_neg] using (intervalIntegral.integral_hasDerivAt_right
      (hint0.mono_set (by rw [uIcc_of_le hαStar.le];
                          exact uIcc_subset_Icc ⟨hαStar.le, le_rfl⟩ ⟨hy.1.le, hy.2.le⟩))
      ((caseB2Integrand_measurable n γ αStar).aestronglyMeasurable.stronglyMeasurableAtFilter)
      (hf_cont.continuousAt (Ico_mem_nhds hy.1 hy.2))).neg.const_mul (Real.sqrt |a|)⁻¹
  have hS_anti : StrictAntiOn S (Icc 0 αStar) :=
    strictAntiOn_of_deriv_neg (convex_Icc 0 αStar) hS_cont fun y hy ↦ by
      rw [interior_Icc] at hy; rw [(hS_deriv y hy).deriv]
      exact neg_lt_zero.mpr (mul_pos (inv_pos.mpr hsqa) (caseB2Integrand_pos hn hγ hy.1 hy.2))
  have hS0 : S 0 = T₀ := rfl
  have hSstar : S αStar = 0 := by simp [S]
  have hsurj : ∀ s ∈ Icc 0 T₀, ∃ y ∈ Icc (0 : ℝ) αStar, S y = s := fun s hs ↦
    intermediate_value_Icc' hαStar.le hS_cont ⟨by rw [hSstar]; exact hs.1, by rw [hS0]; exact hs.2⟩
  set H₀ : ℝ → ℝ := Function.invFunOn S (Icc 0 αStar)
  have hH₀_mem : ∀ s ∈ Icc 0 T₀, H₀ s ∈ Icc (0 : ℝ) αStar ∧ S (H₀ s) = s := fun s hs ↦
    ⟨Function.invFunOn_mem (hsurj s hs), Function.invFunOn_eq (hsurj s hs)⟩
  have hH₀_left : ∀ y ∈ Icc (0 : ℝ) αStar, H₀ (S y) = y := fun y hy ↦ by
    have hSy : S y ∈ Icc 0 T₀ := ⟨hSstar ▸ hS_anti.antitoneOn hy ⟨hαStar.le, le_rfl⟩ hy.2,
      hS0 ▸ hS_anti.antitoneOn ⟨le_rfl, hαStar.le⟩ hy hy.1⟩
    exact hS_anti.injOn (hH₀_mem (S y) hSy).1 hy (hH₀_mem (S y) hSy).2
  have hH₀_ioo : ∀ s ∈ Ioo 0 T₀, H₀ s ∈ Ioo (0 : ℝ) αStar := fun s ⟨hs0, hs1⟩ ↦
    ⟨(hS_anti.lt_iff_gt (hH₀_mem s ⟨hs0.le, hs1.le⟩).1 ⟨le_rfl, hαStar.le⟩).mp
       (by rw [hS0, (hH₀_mem s ⟨hs0.le, hs1.le⟩).2]; exact hs1),
     (hS_anti.lt_iff_gt ⟨hαStar.le, le_rfl⟩ (hH₀_mem s ⟨hs0.le, hs1.le⟩).1).mp
       (by rw [hSstar, (hH₀_mem s ⟨hs0.le, hs1.le⟩).2]; exact hs0)⟩
  have hH₀_anti : StrictAntiOn H₀ (Ioo 0 T₀) := fun s₁ hs₁ s₂ hs₂ hlt ↦
    (hS_anti.lt_iff_gt (hH₀_mem s₁ ⟨hs₁.1.le, hs₁.2.le⟩).1 (hH₀_mem s₂ ⟨hs₂.1.le, hs₂.2.le⟩).1).mp
      (by rw [(hH₀_mem s₁ ⟨hs₁.1.le, hs₁.2.le⟩).2, (hH₀_mem s₂ ⟨hs₂.1.le, hs₂.2.le⟩).2]; exact hlt)
  have hH₀_d1 : ∀ s ∈ Ioo 0 T₀, HasDerivAt H₀
      (-Real.sqrt (a + 2 * |lam| / ((n : ℝ) * (γ - 1)) * (H₀ s) ^ (-(n : ℝ) * (γ - 1)))) s :=
    fun s hs ↦ by
      have hy := hH₀_ioo s hs
      have hcont : ContinuousAt H₀ s := by
        have hneg_mono : StrictMonoOn (fun τ ↦ -H₀ τ) (Ioo 0 T₀) :=
          fun x hx y hy' hlt ↦ neg_lt_neg (hH₀_anti hx hy' hlt)
        have hca := hneg_mono.continuousAt_of_image_mem_nhds (Ioo_mem_nhds hs.1 hs.2)
          (Filter.mem_of_superset (Ioo_mem_nhds (neg_lt_neg hy.2) (neg_lt_neg hy.1))
            fun z ⟨hz1, hz2⟩ ↦ by
              have hzy : -z ∈ Icc (0 : ℝ) αStar := ⟨by linarith, by linarith⟩
              exact ⟨S (-z), ⟨hSstar ▸ hS_anti hzy ⟨hαStar.le, le_rfl⟩ (by linarith),
                hS0 ▸ hS_anti ⟨le_rfl, hαStar.le⟩ hzy (by linarith)⟩, by simp [hH₀_left (-z) hzy]⟩)
        simpa using hca.neg
      convert (hS_deriv (H₀ s) hy).of_local_left_inverse hcont
        (neg_ne_zero.mpr (mul_pos (inv_pos.mpr hsqa) (caseB2Integrand_pos hn hγ hy.1 hy.2)).ne')
        (Filter.Eventually.mono (Ioo_mem_nhds hs.1 hs.2) fun τ hτ ↦
          (hH₀_mem τ ⟨hτ.1.le, hτ.2.le⟩).2) using 1
      rw [inv_neg, mul_inv, inv_inv, ← div_eq_mul_inv,
        caseB2_sqrt_div_integrand hn hγ hlam ha_neg hy.1 hy.2]
  have hH₀_d2 : ∀ s ∈ Ioo 0 T₀,
      HasDerivAt (deriv H₀) (lam * (H₀ s) ^ (-(n : ℝ) * (γ - 1) - 1)) s := fun s hs ↦
    second_deriv_of_sqrt_energy hn hγ hlam (hH₀_ioo s hs).1 (Or.inr rfl)
      (caseB2_rad_pos hn hγ hlam ha_neg (hH₀_ioo s hs).1 (hH₀_ioo s hs).2)
      (by simpa using hH₀_d1 s hs)
      (Filter.Eventually.mono (Ioo_mem_nhds hs.1 hs.2) fun τ hτ ↦ by rw [(hH₀_d1 τ hτ).deriv]; ring)
  have hH₀_t0 : Tendsto H₀ (𝓝[>] 0) (𝓝 αStar) := by
    rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    set η := min (ε / 2) (αStar / 2)
    have hη_pos : 0 < η := lt_min (half_pos hε) (half_pos hαStar)
    have hmem_η : αStar - η ∈ Icc (0 : ℝ) αStar :=
      ⟨by linarith [min_le_right (ε / 2) (αStar / 2)], by linarith⟩
    refine ⟨min (S (αStar - η)) T₀,
      lt_min (hSstar ▸ hS_anti hmem_η ⟨hαStar.le, le_rfl⟩ (by linarith)) hT₀_pos,
      fun s hs hdist ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos hs] at hdist
    obtain ⟨hmem, heq⟩ := hH₀_mem s ⟨hs.le, (lt_of_lt_of_le hdist (min_le_right _ _)).le⟩
    have hgt : αStar - η < H₀ s :=
      (hS_anti.lt_iff_gt hmem hmem_η).mp (by rw [heq]; exact lt_of_lt_of_le hdist (min_le_left _ _))
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hmem.2, min_le_left (ε / 2) (αStar / 2)]
  have hH₀_tT₀ : Tendsto H₀ (𝓝[<] T₀) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨?_, Filter.Eventually.mono (Ioo_mem_nhdsLT hT₀_pos) fun s hs ↦ (hH₀_ioo s hs).1⟩
    rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    set η := min (ε / 2) (αStar / 2)
    have hη_pos : 0 < η := lt_min (half_pos hε) (half_pos hαStar)
    have hmem_η : η ∈ Icc (0 : ℝ) αStar :=
      ⟨hη_pos.le, by linarith [min_le_right (ε / 2) (αStar / 2)]⟩
    refine ⟨min (T₀ - S η) T₀,
      lt_min (sub_pos.mpr (hS0 ▸ hS_anti ⟨le_rfl, hαStar.le⟩ hmem_η hη_pos)) hT₀_pos,
      fun s hs hdist ↦ ?_⟩
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs), neg_sub] at hdist
    have hs_pos : 0 < s := by linarith [lt_of_lt_of_le hdist (min_le_right (T₀ - S η) T₀)]
    obtain ⟨hmem, heq⟩ := hH₀_mem s ⟨hs_pos.le, hs.le⟩
    have hlt : H₀ s < η := (hS_anti.lt_iff_gt hmem_η hmem).mp
      (by rw [heq]; linarith [lt_of_lt_of_le hdist (min_le_left (T₀ - S η) T₀)])
    rw [Real.dist_eq, sub_zero, abs_of_pos (hH₀_ioo s ⟨hs_pos, hs⟩).1]
    linarith [min_le_left (ε / 2) (αStar / 2)]
  set H : ℝ → ℝ := fun u ↦ H₀ |u|
  have hH_zero : H 0 = αStar := by
    dsimp only [H]; rw [abs_zero, ← hSstar]; exact hH₀_left αStar ⟨hαStar.le, le_rfl⟩
  have hH_d1_pos : ∀ u ∈ Ioo 0 T₀, HasDerivAt H
      (-Real.sqrt (a + 2 * |lam| / ((n : ℝ) * (γ - 1)) * (H u) ^ (-(n : ℝ) * (γ - 1)))) u :=
    fun u hu ↦ by
      have h0 : HasDerivAt H₀
          (-Real.sqrt (a + 2 * |lam| / ((n : ℝ) * (γ - 1)) * (H u) ^ (-(n : ℝ) * (γ - 1)))) u := by
        simpa [H, abs_of_pos hu.1] using hH₀_d1 u hu
      exact h0.congr_of_eventuallyEq
        (Filter.Eventually.mono (Ioi_mem_nhds hu.1) fun τ hτ ↦ by simp [H, abs_of_pos hτ])
  have hH_d1_neg : ∀ u ∈ Ioo (-T₀) 0, HasDerivAt H
      (Real.sqrt (a + 2 * |lam| / ((n : ℝ) * (γ - 1)) * (H u) ^ (-(n : ℝ) * (γ - 1)))) u :=
    fun u hu ↦ by
      have hcomp := (hH₀_d1 (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩).comp u (hasDerivAt_neg u)
      have h0 : HasDerivAt (fun τ ↦ H₀ (-τ))
          (Real.sqrt (a + 2 * |lam| / ((n : ℝ) * (γ - 1)) * (H u) ^ (-(n : ℝ) * (γ - 1)))) u := by
        simpa [H, Function.comp_def, abs_of_neg hu.2] using hcomp
      exact h0.congr_of_eventuallyEq
        (Filter.Eventually.mono (Iio_mem_nhds hu.2) fun τ hτ ↦ by simp [H, abs_of_neg hτ])
  have hH_cont_zero : ContinuousAt H 0 := by
    have habs0 : Tendsto (fun u : ℝ ↦ |u|) (𝓝 0) (𝓝 0) := by
      simpa using continuous_abs.tendsto (0 : ℝ)
    have habs_t : Tendsto (fun u : ℝ ↦ |u|) (𝓝[≠] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨habs0.mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_of_forall fun u hu ↦ abs_pos.mpr hu⟩
    exact continuousAt_iff_punctured_nhds.mpr (by rw [hH_zero]; exact hH₀_t0.comp habs_t)
  have hH_cont : ContinuousOn H (Ioo (-T₀) T₀) := fun u hu ↦ by
    rcases lt_trichotomy u 0 with hlt | rfl | hgt
    · exact (hH_d1_neg u ⟨hu.1, hlt⟩).continuousAt.continuousWithinAt
    · exact hH_cont_zero.continuousWithinAt
    · exact (hH_d1_pos u ⟨hgt, hu.2⟩).continuousAt.continuousWithinAt
  have hderiv_t0 : Tendsto (deriv H) (𝓝[≠] 0) (𝓝 0) := by
    have hrad0 : a + 2 * |lam| / ((n : ℝ) * (γ - 1)) * αStar ^ (-(n : ℝ) * (γ - 1)) = 0 := by
      rw [caseB2_energy_sq_eq hn hγ hlam ha_neg hαStar, sub_self, mul_zero, zero_div]
    have hc : ContinuousAt (fun y : ℝ ↦ Real.sqrt (a + 2 * |lam| / ((n : ℝ) * (γ - 1)) *
        y ^ (-(n : ℝ) * (γ - 1)))) αStar :=
      ((continuousAt_const.add ((continuousAt_id.rpow_const (Or.inl hαStar.ne')).const_mul _))).sqrt
    have ht0 : Tendsto H (𝓝[≠] 0) (𝓝 αStar) := by
      rw [← hH_zero]; exact hH_cont_zero.tendsto.mono_left nhdsWithin_le_nhds
    have hc0 : Tendsto (fun y : ℝ ↦ Real.sqrt (a + 2 * |lam| / ((n : ℝ) * (γ - 1)) *
        y ^ (-(n : ℝ) * (γ - 1)))) (𝓝 αStar) (𝓝 0) := by
      rw [← show Real.sqrt (a + 2 * |lam| / ((n : ℝ) * (γ - 1)) *
        αStar ^ (-(n : ℝ) * (γ - 1))) = 0 by rw [hrad0, Real.sqrt_zero]]
      exact hc.tendsto
    have hrad_t := hc0.comp ht0
    rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp hrad_t ε hε
    refine ⟨min δ T₀, lt_min hδ_pos hT₀_pos, fun u hu hdist ↦ ?_⟩
    have hu_T₀ : |u| < T₀ := by
      simpa [Real.dist_eq] using lt_of_lt_of_le hdist (min_le_right δ T₀)
    have hval := hδ hu (lt_of_lt_of_le hdist (min_le_left δ T₀))
    rw [Real.dist_eq, sub_zero] at hval ⊢
    rcases lt_or_gt_of_ne (Set.mem_compl_singleton_iff.mp hu) with hlt | hgt
    · rw [(hH_d1_neg u ⟨(abs_lt.mp hu_T₀).1, hlt⟩).deriv]; exact hval
    · rw [(hH_d1_pos u ⟨hgt, (abs_lt.mp hu_T₀).2⟩).deriv, abs_neg]; exact hval
  have hH_d1_zero : HasDerivAt H 0 0 :=
    hasDerivAt_of_tendsto_deriv_punctured hT₀_pos (by simpa using hH_cont)
      (fun u hu hne ↦ by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (hH_d1_neg u ⟨by linarith [hu.1], hlt⟩).differentiableAt.hasDerivAt
        · exact (hH_d1_pos u ⟨hgt, by linarith [hu.2]⟩).differentiableAt.hasDerivAt) hderiv_t0
  have hH_d2_pos : ∀ u ∈ Ioo 0 T₀,
      HasDerivAt (deriv H) (lam * (H u) ^ (-(n : ℝ) * (γ - 1) - 1)) u := fun u hu ↦
    (((hH₀_d2 u hu).congr_of_eventuallyEq
      (Filter.Eventually.mono (Ioo_mem_nhds hu.1 hu.2) fun τ hτ ↦ by
        rw [(hH_d1_pos τ hτ).deriv, (hH₀_d1 τ hτ).deriv]; simp [H, abs_of_pos hτ.1])).congr_deriv
      (by simp [H, abs_of_pos hu.1]))
  have hH_d2_neg : ∀ u ∈ Ioo (-T₀) 0,
      HasDerivAt (deriv H) (lam * (H u) ^ (-(n : ℝ) * (γ - 1) - 1)) u := fun u hu ↦ by
    have hev : deriv H =ᶠ[𝓝 u] fun τ ↦ -deriv H₀ (-τ) :=
      Filter.Eventually.mono (Ioo_mem_nhds hu.1 hu.2) fun τ hτ ↦ by
        dsimp only; rw [(hH_d1_neg τ hτ).deriv,
          (hH₀_d1 (-τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩).deriv, neg_neg]
        simp [H, abs_of_neg hτ.2]
    exact (((hH₀_d2 (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩).comp u
      (hasDerivAt_neg u)).neg.congr_of_eventuallyEq hev).congr_deriv (by simp [H, abs_of_neg hu.2])
  have hH_d2_zero : HasDerivAt (deriv H) (lam * (H 0) ^ (-(n : ℝ) * (γ - 1) - 1)) 0 := by
    have hderiv_cont : ContinuousOn (deriv H) (Ioo (-T₀) T₀) := fun u hu ↦ by
      rcases lt_trichotomy u 0 with hlt | rfl | hgt
      · exact (hH_d2_neg u ⟨hu.1, hlt⟩).continuousAt.continuousWithinAt
      · refine ContinuousAt.continuousWithinAt ?_
        rw [continuousAt_iff_punctured_nhds, hH_d1_zero.deriv]; exact hderiv_t0
      · exact (hH_d2_pos u ⟨hgt, hu.2⟩).continuousAt.continuousWithinAt
    refine hasDerivAt_of_tendsto_deriv_punctured hT₀_pos (by simpa using hderiv_cont)
      (fun u hu hne ↦ by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hH_d2_neg u ⟨by linarith [hu.1], hlt⟩
        · exact hH_d2_pos u ⟨hgt, by linarith [hu.2]⟩) ?_
    have hH0_pos : 0 < H 0 := by rw [hH_zero]; exact hαStar
    exact ((continuousAt_id.rpow_const (Or.inl hH0_pos.ne')).const_mul lam).tendsto.comp
      (hH_cont_zero.tendsto.mono_left nhdsWithin_le_nhds)
  refine ⟨hT₀_pos, H, hH_zero, hH_d1_zero.deriv, ?_, ?_, ?_, hH_d1_pos, hH_d1_neg, ?_, ?_⟩
  · intro u ⟨h1, h2⟩
    rcases eq_or_ne u 0 with rfl | hne
    · rw [hH_zero]; exact ⟨hαStar, le_rfl⟩
    · have habs := hH₀_ioo |u| ⟨abs_pos.mpr hne, abs_lt.mpr ⟨h1, h2⟩⟩; exact ⟨habs.1, habs.2.le⟩
  · exact fun u hu hne ↦ (hH₀_ioo |u| ⟨abs_pos.mpr hne, abs_lt.mpr hu⟩).2
  · intro y hy
    have hSy : S y ∈ Icc 0 T₀ := ⟨hSstar ▸ hS_anti.antitoneOn hy ⟨hαStar.le, le_rfl⟩ hy.2,
      hS0 ▸ hS_anti.antitoneOn ⟨le_rfl, hαStar.le⟩ hy hy.1⟩
    exact ⟨hSy, by dsimp only [H]; rw [abs_of_nonneg hSy.1]; exact hH₀_left y hy,
      by dsimp only [H]; rw [abs_neg, abs_of_nonneg hSy.1]; exact hH₀_left y hy⟩
  · intro u hu
    rcases lt_trichotomy u 0 with hlt | rfl | hgt
    · exact ⟨(hH_d1_neg u ⟨hu.1, hlt⟩).differentiableAt, hH_d2_neg u ⟨hu.1, hlt⟩⟩
    · exact ⟨hH_d1_zero.differentiableAt, hH_d2_zero⟩
    · exact ⟨(hH_d1_pos u ⟨hgt, hu.2⟩).differentiableAt, hH_d2_pos u ⟨hgt, hu.2⟩⟩
  · exact hH₀_tT₀.congr' (Filter.Eventually.mono (Ioo_mem_nhdsLT hT₀_pos) fun u hu ↦ by
      simp [H, abs_of_pos hu.1])

private lemma caseB2_integral_split {n : ℕ} (hn : 1 ≤ n) {γ αStar : ℝ}
    (hγ : 1 < γ) (hαStar : 0 < αStar) (hge1 : 1 ≤ αStar) :
    (∫ ξ in (0 : ℝ)..1, caseB2Integrand n γ αStar ξ) +
      (∫ ξ in (1 : ℝ)..αStar, caseB2Integrand n γ αStar ξ) =
      ∫ ξ in (0 : ℝ)..αStar, caseB2Integrand n γ αStar ξ := by
  have hint0 := caseB2_remark_intgrbl2 hn hγ hαStar
  refine intervalIntegral.integral_add_adjacent_intervals
    (hint0.mono_set (by
      rw [uIcc_of_le hαStar.le]; exact uIcc_subset_Icc ⟨le_rfl, hαStar.le⟩ ⟨zero_le_one, hge1⟩))
    (hint0.mono_set (by
      rw [uIcc_of_le hαStar.le]; exact uIcc_subset_Icc ⟨zero_le_one, hge1⟩ ⟨hαStar.le, le_rfl⟩))

private lemma caseB2_shift_deriv_neg_and_atBot {n : ℕ} (hn : 1 ≤ n) {γ lam a T₀ c t₁ tc : ℝ}
    {H : ℝ → ℝ} (hγ : 1 < γ) (hlam : lam < 0) (ha_neg : a < 0) (hT₀ : 0 < T₀) (ht₁ : t₁ < tc)
    (hmem : ∀ t ∈ Ioo t₁ tc, c + t ∈ Ioo 0 T₀)
    (hH_rng : ∀ u ∈ Ioo (-T₀) T₀, 0 < H u ∧ H u ≤ alphaStar n γ lam a)
    (hH_lt : ∀ u ∈ Ioo (-T₀) T₀, u ≠ 0 → H u < alphaStar n γ lam a)
    (hH_pos : ∀ u ∈ Ioo 0 T₀, HasDerivAt H
      (-Real.sqrt (a + 2 * |lam| / ((n : ℝ) * (γ - 1)) * (H u) ^ (-(n : ℝ) * (γ - 1)))) u)
    (hshift_d1 : ∀ t ∈ Ioo t₁ tc, HasDerivAt (fun τ ↦ H (c + τ)) (deriv H (c + t)) t)
    (hα_zero : Tendsto (fun τ ↦ H (c + τ)) (𝓝[<] tc) (𝓝[>] 0)) :
    (∀ t ∈ Ioo t₁ tc, deriv (fun τ ↦ H (c + τ)) t < 0) ∧
      Tendsto (deriv (fun τ ↦ H (c + τ))) (𝓝[<] tc) atBot := by
  have hβ := beta_pos hn hγ
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · have hm := hmem t ht
    rw [(hshift_d1 t ht).deriv, (hH_pos (c + t) hm).deriv]
    exact neg_lt_zero.mpr (Real.sqrt_pos.mpr (caseB2_rad_pos hn hγ hlam ha_neg
      (hH_rng (c + t) ⟨by linarith [hm.1], hm.2⟩).1
      (hH_lt (c + t) ⟨by linarith [hm.1], hm.2⟩ hm.1.ne')))
  · refine tendsto_neg_sqrt_affine_atBot (a := a)
      (div_pos (mul_pos two_pos (abs_pos.mpr hlam.ne)) hβ) hβ hα_zero ?_
    filter_upwards [Ioo_mem_nhdsLT ht₁] with t ht
    rw [(hshift_d1 t ht).deriv, (hH_pos (c + t) (hmem t ht)).deriv, neg_mul]

/-- Case (B2a) ($\lambda < 0$, $a_0 < a < 0$, $\dot{\alpha}(0) = b > 0$, lines 1574–1585):
with stagnation time $t_* = |a|^{-1/2} \int_1^{\alpha_*} \mathrm{caseB2Integrand}(\xi)\,d\xi$
and accumulation time $t_c = t_* + |a|^{-1/2} \int_0^{\alpha_*}
\mathrm{caseB2Integrand}(\xi)\,d\xi$, we have $0 < t_* < t_c$ and there exists a $C^2$ solution
$\alpha$ on $[0, t_c)$ (smooth across the turning point $t = t_*$) with $\alpha(0) = 1$,
$\dot{\alpha}(0) = b$, $\alpha(t_*) = \alpha_*$, $\dot{\alpha}(t_*) = 0$, solving
`IsAffineScaleODE` on $[0, t_c)$, suffering accumulation at $t_c$ (`IsRadialAccumulation` and
`IsAccumulatingMotion`), and with $\dot{\alpha}(t) \downarrow -\infty$ as $t \uparrow t_c$. -/
theorem caseB2a_exists_stagnation_accumulation {n : ℕ} (hn : 1 ≤ n) {γ lam a b : ℝ}
    (hγ : 1 < γ) (hlam : lam < 0) (hb : 0 < b) (ha_neg : a < 0)
    (hE0 : b ^ 2 + aZero n γ lam = a) :
    let αStar := alphaStar n γ lam a
    let tStar := (Real.sqrt |a|)⁻¹ * ∫ ξ in (1 : ℝ)..αStar, caseB2Integrand n γ αStar ξ
    let tc := tStar + (Real.sqrt |a|)⁻¹ * ∫ ξ in (0 : ℝ)..αStar, caseB2Integrand n γ αStar ξ
    0 < tStar ∧ tStar < tc ∧ ∃ α : ℝ → ℝ,
      α 0 = 1 ∧ deriv α 0 = b ∧ α tStar = αStar ∧ deriv α tStar = 0 ∧
      (∀ t ∈ Ico 0 tc, 0 < α t ∧ DifferentiableAt ℝ α t ∧ DifferentiableAt ℝ (deriv α) t ∧
        ContinuousAt (deriv (deriv α)) t ∧ IsAffineScaleODE n γ lam α t) ∧
      (∀ t ∈ Ico 0 tStar, 0 < deriv α t) ∧
      (∀ t ∈ Ioo tStar tc, deriv α t < 0) ∧
      Tendsto α (𝓝[<] tc) (𝓝[>] 0) ∧
      IsRadialAccumulation (fun t s ↦ α t * s) tc ∧
      IsAccumulatingMotion (n := n) (radialMotion (fun t s ↦ α t * s)) 0 tc ∧
      Tendsto (deriv α) (𝓝[<] tc) atBot := by
  intro αStar tStar tc
  have ha_ge : aZero n γ lam ≤ a := by nlinarith [sq_nonneg b]
  have hαStar_ge1 := (alphaStar_ge_one_of_neg hn hγ hlam ha_ge ha_neg).1
  have hαStar_gt1 : 1 < αStar := lt_of_le_of_ne hαStar_ge1 fun h1 ↦
    (by nlinarith [sq_pos_of_pos hb] : aZero n γ lam < a).ne'
      ((alphaStar_ge_one_of_neg hn hγ hlam ha_ge ha_neg).2.mp h1.symm)
  have hαStar := alphaStar_pos hn hγ hlam.ne ha_neg.ne
  have hsqa : 0 < Real.sqrt |a| := Real.sqrt_pos.mpr (abs_pos.mpr ha_neg.ne)
  obtain ⟨hT₀, H, hH0, hH'0, hH_rng, hH_lt, hH_eval, hH_pos, hH_neg, hH_c2, hH_zero⟩ :=
    caseB2_fundamental_solution hn hγ hlam ha_neg
  set T₀ := (Real.sqrt |a|)⁻¹ * ∫ ξ in (0 : ℝ)..αStar, caseB2Integrand n γ αStar ξ
  have htStar_pos : 0 < tStar := mul_pos (inv_pos.mpr hsqa)
    (caseB2_integral_pos_of_lt hn hγ hαStar zero_le_one hαStar_gt1 le_rfl)
  have htStar_lt_T₀ : tStar < T₀ := by
    simp only [tStar, T₀]; rw [← caseB2_integral_split hn hγ hαStar hαStar_ge1, mul_add]
    linarith [mul_pos (inv_pos.mpr hsqa)
      (caseB2_integral_pos_of_lt hn hγ hαStar le_rfl zero_lt_one hαStar_ge1)]
  set α : ℝ → ℝ := fun t ↦ H (-tStar + t)
  have hshift_d1 : ∀ t ∈ Ico 0 tc, HasDerivAt α (deriv H (-tStar + t)) t := fun t ⟨h0, hlt⟩ ↦ by
    simpa [α, Function.comp_def] using
      ((hH_c2 (-tStar + t) ⟨by linarith, by linarith⟩).1.hasDerivAt).comp t
        ((hasDerivAt_id' t).const_add (-tStar))
  have hα0 : α 0 = 1 := by simpa [α] using (hH_eval 1 ⟨zero_le_one, hαStar_ge1⟩).2.2
  have hα_zero : Tendsto α (𝓝[<] tc) (𝓝[>] 0) :=
    hH_zero.comp (tendsto_const_add_nhdsLT (by simp only [tc, T₀]; ring))
  have hacc := affine_radial_accumulation_of_tendsto_zero (show 0 < tc by linarith)
    (hα_zero.mono_right nhdsWithin_le_nhds)
  have hpost := caseB2_shift_deriv_neg_and_atBot hn hγ hlam ha_neg hT₀ (show tStar < tc by linarith)
    (fun t ⟨hgt, hlt⟩ ↦ ⟨by linarith, by linarith⟩) hH_rng hH_lt hH_pos
    (fun t ⟨hgt, hlt⟩ ↦ hshift_d1 t ⟨by linarith, hlt⟩) hα_zero
  refine ⟨htStar_pos, by linarith, α, hα0, ?_, by dsimp only [α]; rw [neg_add_cancel]; exact hH0,
    by rw [(hshift_d1 tStar ⟨htStar_pos.le, by linarith⟩).deriv, neg_add_cancel, hH'0],
    fun t ⟨h0, hlt⟩ ↦ shift_affine_c2_ode ⟨by linarith, by linarith⟩
      (fun u hu ↦ (hH_rng u hu).1) hH_c2,
    fun t ⟨h0, hlt⟩ ↦ ?_, hpost.1, hα_zero, hacc.1, hacc.2 n, hpost.2⟩
  · rw [(hshift_d1 0 ⟨le_rfl, by linarith⟩).deriv, add_zero,
      (hH_neg (-tStar) ⟨by linarith, neg_lt_zero.mpr htStar_pos⟩).deriv,
      show H (-tStar) = 1 by simpa [α] using hα0, Real.one_rpow, mul_one,
      energy_init_sq hlam hE0, Real.sqrt_sq hb.le]
  · rw [(hshift_d1 t ⟨h0, by linarith⟩).deriv,
      (hH_neg (-tStar + t) ⟨by linarith, by linarith⟩).deriv]
    exact Real.sqrt_pos.mpr (caseB2_rad_pos hn hγ hlam ha_neg
      (hH_rng (-tStar + t) ⟨by linarith, by linarith⟩).1
      (hH_lt (-tStar + t) ⟨by linarith, by linarith⟩ (by linarith)))

/-- Case (B2b) ($\lambda < 0$, $a_0 \le a < 0$, $\dot{\alpha}(0) = b \le 0$, lines 1586–1590):
with finite accumulation time $t_c = |a|^{-1/2} \int_0^1 \mathrm{caseB2Integrand}(\xi)\,d\xi > 0$,
there exists a $C^2$ solution $\alpha$ on $[0, t_c)$ of `IsAffineScaleODE` with $\alpha(0) = 1$,
$\dot{\alpha}(0) = b$, $\dot{\alpha}(t) < 0$ on $(0, t_c)$, $\alpha(t) \to 0^+$ (hence
`IsRadialAccumulation` and `IsAccumulatingMotion`), and $\dot{\alpha}(t) \downarrow -\infty$ as
$t \uparrow t_c$. -/
theorem caseB2b_exists_accumulation {n : ℕ} (hn : 1 ≤ n) {γ lam a b : ℝ}
    (hγ : 1 < γ) (hlam : lam < 0) (hb : b ≤ 0) (ha_neg : a < 0)
    (hE0 : b ^ 2 + aZero n γ lam = a) :
    let αStar := alphaStar n γ lam a
    let tc := (Real.sqrt |a|)⁻¹ * ∫ ξ in (0 : ℝ)..1, caseB2Integrand n γ αStar ξ
    0 < tc ∧ ∃ α : ℝ → ℝ,
      α 0 = 1 ∧ deriv α 0 = b ∧
      (∀ t ∈ Ico 0 tc, 0 < α t ∧ DifferentiableAt ℝ α t ∧ DifferentiableAt ℝ (deriv α) t ∧
        ContinuousAt (deriv (deriv α)) t ∧ IsAffineScaleODE n γ lam α t) ∧
      (∀ t ∈ Ioo 0 tc, deriv α t < 0) ∧
      Tendsto α (𝓝[<] tc) (𝓝[>] 0) ∧
      IsRadialAccumulation (fun t s ↦ α t * s) tc ∧
      IsAccumulatingMotion (n := n) (radialMotion (fun t s ↦ α t * s)) 0 tc ∧
      Tendsto (deriv α) (𝓝[<] tc) atBot := by
  intro αStar tc
  have ha_ge : aZero n γ lam ≤ a := by nlinarith [sq_nonneg b]
  have hαStar_ge1 := (alphaStar_ge_one_of_neg hn hγ hlam ha_ge ha_neg).1
  have hαStar := alphaStar_pos hn hγ hlam.ne ha_neg.ne
  have hsqa : 0 < Real.sqrt |a| := Real.sqrt_pos.mpr (abs_pos.mpr ha_neg.ne)
  obtain ⟨hT₀, H, _, hH'0, hH_rng, hH_lt, hH_eval, hH_pos, _, hH_c2, hH_zero⟩ :=
    caseB2_fundamental_solution hn hγ hlam ha_neg
  set s₀ := (Real.sqrt |a|)⁻¹ * ∫ ξ in (1 : ℝ)..αStar, caseB2Integrand n γ αStar ξ
  have htc_eq : s₀ + tc =
      (Real.sqrt |a|)⁻¹ * ∫ ξ in (0 : ℝ)..αStar, caseB2Integrand n γ αStar ξ := by
    simp only [s₀, tc]; rw [← mul_add, add_comm, caseB2_integral_split hn hγ hαStar hαStar_ge1]
  have htc_pos : 0 < tc := mul_pos (inv_pos.mpr hsqa)
    (caseB2_integral_pos_of_lt hn hγ hαStar le_rfl zero_lt_one hαStar_ge1)
  have hs₀_nonneg : 0 ≤ s₀ := (hH_eval 1 ⟨zero_le_one, hαStar_ge1⟩).1.1
  set α : ℝ → ℝ := fun t ↦ H (s₀ + t)
  have hshift_d1 : ∀ t ∈ Ico 0 tc, HasDerivAt α (deriv H (s₀ + t)) t := fun t ⟨h0, hlt⟩ ↦ by
    simpa [α, Function.comp_def] using
      ((hH_c2 (s₀ + t) ⟨by linarith, by linarith⟩).1.hasDerivAt).comp t
        ((hasDerivAt_id' t).const_add s₀)
  have hα0 : α 0 = 1 := by simpa [α] using (hH_eval 1 ⟨zero_le_one, hαStar_ge1⟩).2.1
  have hα_zero : Tendsto α (𝓝[<] tc) (𝓝[>] 0) := hH_zero.comp (tendsto_const_add_nhdsLT htc_eq)
  have hacc := affine_radial_accumulation_of_tendsto_zero htc_pos
    (hα_zero.mono_right nhdsWithin_le_nhds)
  have hpost := caseB2_shift_deriv_neg_and_atBot hn hγ hlam ha_neg hT₀ htc_pos
    (fun t ⟨h0, hlt⟩ ↦ ⟨by linarith, by linarith⟩) hH_rng hH_lt hH_pos
    (fun t ⟨h0, hlt⟩ ↦ hshift_d1 t ⟨h0.le, hlt⟩) hα_zero
  refine ⟨htc_pos, α, hα0, ?_,
    fun t ⟨h0, hlt⟩ ↦ shift_affine_c2_ode ⟨by linarith, by linarith⟩
      (fun u hu ↦ (hH_rng u hu).1) hH_c2,
    hpost.1, hα_zero, hacc.1, hacc.2 n, hpost.2⟩
  rw [(hshift_d1 0 ⟨le_rfl, htc_pos⟩).deriv, add_zero]
  rcases eq_or_lt_of_le hb with rfl | hb_neg
  · have h1 : αStar = 1 := (alphaStar_ge_one_of_neg hn hγ hlam ha_ge ha_neg).2.mpr (by linarith)
    simp only [s₀, h1, intervalIntegral.integral_same, mul_zero, hH'0]
  · have hstar_gt : 1 < αStar := lt_of_le_of_ne hαStar_ge1 fun h1 ↦
      (by nlinarith [sq_pos_of_neg hb_neg] : aZero n γ lam < a).ne'
        ((alphaStar_ge_one_of_neg hn hγ hlam ha_ge ha_neg).2.mp h1.symm)
    have hs₀_pos : 0 < s₀ := mul_pos (inv_pos.mpr hsqa)
      (caseB2_integral_pos_of_lt hn hγ hαStar zero_le_one hstar_gt le_rfl)
    rw [(hH_pos s₀ ⟨hs₀_pos, by linarith⟩).deriv, show H s₀ = 1 by simpa [α] using hα0,
      Real.one_rpow, mul_one, energy_init_sq hlam hE0, Real.sqrt_sq_eq_abs,
      abs_of_neg hb_neg, neg_neg]

/-- Impossibility of an exterior vacuum in Case (B) ($\lambda < 0$, lines 1601–1602):
since $\bar{p}'(s) > 0$ for all $s > 0$ and $\bar{p}(0) \ge 0$, we have $\bar{p}(s_0) > 0$
for every finite $s_0 > 0$ (no finite vacuum radius $\bar{p}(s_0) = 0$ exists). -/
theorem caseB_no_exterior_vacuum {pBar : ℝ → ℝ}
    (hp0 : 0 ≤ pBar 0) (hcont : ContinuousOn pBar (Ici 0))
    (hdiff : ∀ s > 0, DifferentiableAt ℝ pBar s)
    (hderiv : ∀ s > 0, 0 < deriv pBar s) :
    ∀ s₀ > 0, 0 < pBar s₀ := fun s₀ hs₀ ↦ by
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope pBar (deriv pBar) hs₀
    (hcont.mono Icc_subset_Ici_self) (fun s hs ↦ (hdiff s hs.1).hasDerivAt)
  have hpos : 0 < (pBar s₀ - pBar 0) / s₀ := by simpa [hslope] using hderiv c hc.1
  rw [div_pos_iff_of_pos_right hs₀] at hpos; linarith

end CaseB2

/-! ### Example 9.2 (`\label{ex_lam_neg}`, lines 1658–1696) -/

section Example92

private lemma example_lam_neg_u_pos {lam t : ℝ} (hlam : lam < 0)
    (ht : t < (2 * Real.sqrt |lam|)⁻¹) : 0 < 1 - 2 * Real.sqrt |lam| * t := by
  have hsq : 0 < Real.sqrt |lam| := Real.sqrt_pos.mpr (abs_pos.mpr hlam.ne)
  have hmul := mul_lt_mul_of_pos_left ht (show 0 < 2 * Real.sqrt |lam| by positivity)
  rw [mul_inv_cancel₀ (by positivity)] at hmul; linarith

private lemma example_lam_neg_u_hasDerivAt (lam t : ℝ) :
    HasDerivAt (fun τ ↦ 1 - 2 * Real.sqrt |lam| * τ) (-(2 * Real.sqrt |lam|)) t := by
  simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id' t).const_mul _)

private lemma example_lam_neg_rpow_tendsto_zero {lam p : ℝ} (hlam : lam < 0) (hp : 0 < p) :
    Tendsto (fun t : ℝ ↦ (1 - 2 * Real.sqrt |lam| * t) ^ p)
      (𝓝[<] (2 * Real.sqrt |lam|)⁻¹) (𝓝 0) := by
  have hsq : 0 < Real.sqrt |lam| := Real.sqrt_pos.mpr (abs_pos.mpr hlam.ne)
  have hu0 : Tendsto (fun t : ℝ ↦ 1 - 2 * Real.sqrt |lam| * t)
      (𝓝[<] (2 * Real.sqrt |lam|)⁻¹) (𝓝 0) := by
    rw [← show 1 - 2 * Real.sqrt |lam| * (2 * Real.sqrt |lam|)⁻¹ = 0 by
      rw [mul_inv_cancel₀ (by positivity), sub_self]]
    exact ((continuous_const.sub (continuous_const.mul continuous_id)).tendsto
      (2 * Real.sqrt |lam|)⁻¹).mono_left nhdsWithin_le_nhds
  simpa [Function.comp_def, Real.zero_rpow hp.ne'] using
    ((Real.continuous_rpow_const hp.le).tendsto 0).comp hu0

/-- Example 9.2 scale function (`\label{alph}`, lines 1658–1672): for $n(\gamma - 1) = 2$ and
$\lambda < 0$, with $t_c = (2\sqrt{|\lambda|})^{-1}$, the explicit scale factor
$\alpha(t) = (1 - 2\sqrt{|\lambda|}\,t)^{1/2}$ satisfies $\alpha(0) = 1$, `IsAffineScaleODE`,
zero first-integral energy $a = 0$, $\alpha(t) \to 0^+$ as $t \uparrow t_c$, and total
accumulation (`IsRadialAccumulation` and `IsAccumulatingMotion`). -/
theorem example_lam_neg_scale {n : ℕ} {γ lam : ℝ}
    (hβ : (n : ℝ) * (γ - 1) = 2) (hlam : lam < 0) :
    let tc := (2 * Real.sqrt |lam|)⁻¹
    let α : ℝ → ℝ := fun t ↦ (1 - 2 * Real.sqrt |lam| * t) ^ ((2 : ℝ)⁻¹)
    0 < tc ∧ α 0 = 1 ∧
      (∀ t ∈ Ico 0 tc, 0 < α t ∧ DifferentiableAt ℝ α t ∧ DifferentiableAt ℝ (deriv α) t ∧
        IsAffineScaleODE n γ lam α t ∧ affineEnergy n γ lam (α t) (deriv α t) = 0) ∧
      Tendsto α (𝓝[<] tc) (𝓝[>] 0) ∧
      IsRadialAccumulation (fun t s ↦ α t * s) tc ∧
      IsAccumulatingMotion (n := n) (radialMotion (fun t s ↦ α t * s)) 0 tc := by
  intro tc α
  have hsq : 0 < Real.sqrt |lam| := Real.sqrt_pos.mpr (abs_pos.mpr hlam.ne)
  have htc : 0 < tc := inv_pos.mpr (by positivity)
  have hd1 : ∀ t < tc, HasDerivAt α
      (-Real.sqrt |lam| * (1 - 2 * Real.sqrt |lam| * t) ^ (-(2 : ℝ)⁻¹)) t := fun t ht ↦ by
    convert (example_lam_neg_u_hasDerivAt lam t).rpow_const (p := (2 : ℝ)⁻¹)
      (Or.inl (example_lam_neg_u_pos hlam ht).ne') using 1
    rw [show (2 : ℝ)⁻¹ - 1 = -(2 : ℝ)⁻¹ by norm_num]; ring
  have hd2 : ∀ t < tc, HasDerivAt (deriv α) (lam * (α t) ^ (-(n : ℝ) * (γ - 1) - 1)) t :=
    fun t ht ↦ by
      have hp := ((example_lam_neg_u_hasDerivAt lam t).rpow_const (p := -(2 : ℝ)⁻¹)
        (Or.inl (example_lam_neg_u_pos hlam ht).ne')).const_mul (-Real.sqrt |lam|)
      refine (hp.congr_of_eventuallyEq (Filter.Eventually.mono (Iio_mem_nhds ht)
        fun τ hτ ↦ (hd1 τ hτ).deriv)).congr_deriv ?_
      have hpow : (α t) ^ (-(n : ℝ) * (γ - 1) - 1) =
          (1 - 2 * Real.sqrt |lam| * t) ^ (-(2 : ℝ)⁻¹ - 1) := by
        simp only [α]; rw [← Real.rpow_mul (example_lam_neg_u_pos hlam ht).le]; congr 1; linarith
      have hsq2 : Real.sqrt |lam| * Real.sqrt |lam| = -lam := by
        rw [Real.mul_self_sqrt (abs_nonneg lam), abs_of_neg hlam]
      rw [hpow]; linear_combination -((1 - 2 * Real.sqrt |lam| * t) ^ (-(2 : ℝ)⁻¹ - 1)) * hsq2
  have hα_zero : Tendsto α (𝓝[<] tc) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨example_lam_neg_rpow_tendsto_zero hlam (by norm_num),
      eventually_nhdsWithin_of_forall fun t ht ↦
        Real.rpow_pos_of_pos (example_lam_neg_u_pos hlam ht) _⟩
  have hacc :=
    affine_radial_accumulation_of_tendsto_zero htc (hα_zero.mono_right nhdsWithin_le_nhds)
  refine ⟨htc, by simp [α], fun t ⟨_, hlt⟩ ↦ ?_, hα_zero, hacc.1, hacc.2 n⟩
  have hu := example_lam_neg_u_pos hlam hlt
  have hsq1 : (-Real.sqrt |lam| * (1 - 2 * Real.sqrt |lam| * t) ^ (-(2 : ℝ)⁻¹)) ^ 2 =
      -lam * (1 - 2 * Real.sqrt |lam| * t) ^ (-(1 : ℝ)) := by
    rw [mul_pow, neg_sq, Real.sq_sqrt (abs_nonneg lam),
      ← Real.rpow_natCast ((1 - 2 * Real.sqrt |lam| * t) ^ (-(2 : ℝ)⁻¹)) 2,
      ← Real.rpow_mul hu.le, abs_of_neg hlam]; congr 2; norm_num
  have hpow2 : (α t) ^ (-(n : ℝ) * (γ - 1)) = (1 - 2 * Real.sqrt |lam| * t) ^ (-(1 : ℝ)) := by
    simp only [α]; rw [← Real.rpow_mul hu.le]; congr 1; linarith
  exact ⟨Real.rpow_pos_of_pos hu _, (hd1 t hlt).differentiableAt, (hd2 t hlt).differentiableAt,
    by rw [isAffineScaleODE_iff]; exact (hd2 t hlt).deriv,
    by rw [affineEnergy_def, (hd1 t hlt).deriv, hβ, hsq1, hpow2]; ring⟩

/-- Example 9.2 explicit 1-characteristics (`\label{1_char_lam_neg}`, lines 1673–1691):
with $\bar{p}(s) = s^\kappa$ ($\kappa > 0$) and $\beta = \frac{1}{2}(1 + \sqrt{\gamma / \kappa})$,
every 1-characteristic $r(t) = r_0 (1 - 2\sqrt{|\lambda|}\,t)^\beta$ ($r_0 > 0$) satisfies the
1-characteristic ODE (`affineNonzero_char_ode_iff` with `sgn = -1`) on $[0, t_c)$ and accumulates
at the origin at the same critical time $t_c = (2\sqrt{|\lambda|})^{-1}$. -/
theorem example_lam_neg_oneChar {n : ℕ} (hn : 1 ≤ n) {γ lam κ r₀ : ℝ}
    (hβ_eq : (n : ℝ) * (γ - 1) = 2) (hlam : lam < 0) (hκ : 0 < κ) (hr₀ : 0 < r₀) :
    let tc := (2 * Real.sqrt |lam|)⁻¹
    let α : ℝ → ℝ := fun t ↦ (1 - 2 * Real.sqrt |lam| * t) ^ ((2 : ℝ)⁻¹)
    let pBar : ℝ → ℝ := fun s ↦ s ^ κ
    let β := (1 + Real.sqrt (γ / κ)) / 2
    let r : ℝ → ℝ := fun t ↦ r₀ * (1 - 2 * Real.sqrt |lam| * t) ^ β
    r 0 = r₀ ∧ (∀ t ∈ Ico 0 tc,
        deriv r t = affineNonzeroVel α t (r t) +
          (-1) * soundSpeed γ (affineNonzeroRho n lam pBar α t (r t))
            (affineNonzeroPressure n γ pBar α t (r t))) ∧
      Tendsto r (𝓝[<] tc) (𝓝 0) := by
  intro tc α pBar β r
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega); have hγ_pos : 0 < γ := by nlinarith
  have hβ_pos : 0 < β := by have := Real.sqrt_nonneg (γ / κ); simp only [β]; linarith
  refine ⟨by simp [r], fun t ⟨_, hlt⟩ ↦ ?_,
    by simpa [r, tc] using (example_lam_neg_rpow_tendsto_zero hlam hβ_pos).const_mul r₀⟩
  set u := 1 - 2 * Real.sqrt |lam| * t; have hu := example_lam_neg_u_pos hlam hlt
  have hα_pos : 0 < α t := Real.rpow_pos_of_pos hu _
  have hr_pos : 0 < r t := mul_pos hr₀ (Real.rpow_pos_of_pos hu _)
  set F : ℝ → ℝ := fun τ ↦ r τ / α τ; have hFt_pos : 0 < F t := div_pos hr_pos hα_pos
  have hp'_at : ∀ s > 0, deriv pBar s = κ * s ^ (κ - 1) := fun s hs ↦ by
    simpa using ((hasDerivAt_id' s).rpow_const (p := κ) (Or.inl hs.ne')).deriv
  have hp'_pos : 0 < deriv pBar (F t) :=
    hp'_at (F t) hFt_pos ▸ mul_pos hκ (Real.rpow_pos_of_pos hFt_pos _)
  have hiff := affineNonzero_char_ode_iff (n := n) (sgn := -1) hγ_pos hα_pos hr_pos hlam.ne
    (Real.rpow_pos_of_pos hFt_pos κ) (mul_neg_of_neg_of_pos hlam hp'_pos)
    ((example_lam_neg_u_hasDerivAt lam t).rpow_const (p := (2 : ℝ)⁻¹)
      (Or.inl hu.ne')).differentiableAt
    (((example_lam_neg_u_hasDerivAt lam t).rpow_const (p := β)
      (Or.inl hu.ne')).const_mul r₀).differentiableAt
  dsimp only at hiff; rw [hiff]
  set δ := Real.sqrt (γ / κ) / 2
  have hF_ev : F =ᶠ[𝓝 t] fun τ ↦ r₀ * (1 - 2 * Real.sqrt |lam| * τ) ^ δ :=
    Filter.Eventually.mono (Iio_mem_nhds hlt) fun τ hτ ↦ by
      simp only [F, r, α, mul_div_assoc, ← Real.rpow_sub (example_lam_neg_u_pos hlam hτ)]
      congr 2; simp only [β, δ]; ring
  have hF_deriv : deriv F t = r₀ * (δ * u ^ (δ - 1) * -(2 * Real.sqrt |lam|)) := by
    rw [Filter.EventuallyEq.deriv_eq hF_ev]
    simpa [u, mul_assoc, mul_comm, mul_left_comm] using
      (((example_lam_neg_u_hasDerivAt lam t).rpow_const (p := δ)
        (Or.inl hu.ne')).const_mul r₀).deriv
  have hsqrt_rad : Real.sqrt (|deriv pBar (F t)| / (F t * pBar (F t))) = Real.sqrt κ / F t := by
    rw [abs_of_pos hp'_pos, hp'_at (F t) hFt_pos]; dsimp only [pBar]
    rw [Real.rpow_sub hFt_pos, Real.rpow_one,
      show κ * (F t ^ κ / F t) / (F t * F t ^ κ) = κ / (F t) ^ 2 by
        field_simp [hFt_pos.ne', (Real.rpow_pos_of_pos hFt_pos κ).ne'],
      Real.sqrt_div hκ.le, Real.sqrt_sq hFt_pos.le]
  have hα_pow : (α t) ^ (-(n : ℝ) * (γ - 1) / 2 - 1) = u⁻¹ := by
    simp only [α]; rw [← Real.rpow_mul hu.le,
      show ((2 : ℝ)⁻¹ * (-(n : ℝ) * (γ - 1) / 2 - 1)) = -1 by linarith, Real.rpow_neg_one]
  have hsq_comb : Real.sqrt (γ / κ) * Real.sqrt κ = Real.sqrt γ := by
    rw [Real.sqrt_div hγ_pos.le, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hκ).ne']
  rw [hF_deriv, hsqrt_rad, hα_pow, hF_ev.self_of_nhds, Real.rpow_sub hu, Real.rpow_one,
    div_eq_mul_inv, Real.sqrt_mul hγ_pos.le]
  simp only [δ]; dsimp only [u]; field_simp [hr₀.ne', (Real.rpow_pos_of_pos hu _).ne', hu.ne']
  rw [show Real.sqrt (γ / κ) * Real.sqrt |lam| * Real.sqrt κ =
    Real.sqrt |lam| * (Real.sqrt (γ / κ) * Real.sqrt κ) by ring, hsq_comb]

/-- Example 9.2 universal overtaking (lines 1692–1696): for every $\kappa > 0$, every particle
starting position $s > 0$, and every 1-characteristic starting position $r_0 > s$, there exists a
unique overtaking time $t_{\mathrm{ov}} \in (0, t_c)$ at which $r(t_{\mathrm{ov}}) =
\alpha(t_{\mathrm{ov}}) s$, and $r(t) < \alpha(t) s$ for all $t \in (t_{\mathrm{ov}}, t_c)$. -/
theorem example_lam_neg_overtaking {n : ℕ} (hn : 1 ≤ n) {γ lam κ s r₀ : ℝ}
    (hβ_eq : (n : ℝ) * (γ - 1) = 2) (hlam : lam < 0) (hκ : 0 < κ) (hs : 0 < s) (hr₀ : s < r₀) :
    let tc := (2 * Real.sqrt |lam|)⁻¹
    let α : ℝ → ℝ := fun t ↦ (1 - 2 * Real.sqrt |lam| * t) ^ ((2 : ℝ)⁻¹)
    let β := (1 + Real.sqrt (γ / κ)) / 2
    let r : ℝ → ℝ := fun t ↦ r₀ * (1 - 2 * Real.sqrt |lam| * t) ^ β
    ∃! t_ov ∈ Ioo 0 tc, r t_ov = α t_ov * s ∧ ∀ t ∈ Ioo t_ov tc, r t < α t * s := by
  intro tc α β r
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hγ_pos : 0 < γ := by nlinarith
  have hsq : 0 < Real.sqrt |lam| := Real.sqrt_pos.mpr (abs_pos.mpr hlam.ne)
  have hr₀_pos : 0 < r₀ := lt_trans hs hr₀
  set δ := Real.sqrt (γ / κ) / 2
  have hδ_pos : 0 < δ := half_pos (Real.sqrt_pos.mpr (div_pos hγ_pos hκ))
  set q := (s / r₀) ^ δ⁻¹; have hsr_pos : 0 < s / r₀ := div_pos hs hr₀_pos
  have hqδ : q ^ δ = s / r₀ := by
    simp only [q]; rw [← Real.rpow_mul hsr_pos.le, inv_mul_cancel₀ hδ_pos.ne', Real.rpow_one]
  set t_ov := (1 - q) / (2 * Real.sqrt |lam|)
  have hu_tov : 1 - 2 * Real.sqrt |lam| * t_ov = q := by
    simp only [t_ov]; field_simp [hsq.ne']; ring
  have ht_ov_mem : t_ov ∈ Ioo 0 tc :=
    ⟨div_pos (sub_pos.mpr
        (Real.rpow_lt_one hsr_pos.le ((div_lt_one hr₀_pos).mpr hr₀) (inv_pos.mpr hδ_pos)))
      (by positivity), by
      simp only [t_ov, tc]; rw [div_lt_iff₀ (by positivity), inv_mul_cancel₀ (by positivity)]
      linarith [Real.rpow_pos_of_pos hsr_pos δ⁻¹]⟩
  have hsplit : ∀ {u : ℝ}, 0 < u → u ^ β = u ^ ((2 : ℝ)⁻¹) * u ^ δ := fun hu ↦ by
    rw [← Real.rpow_add hu]; congr 1; simp only [β, δ]; ring
  have hrel : ∀ t < tc, r t = α t * s ↔ 1 - 2 * Real.sqrt |lam| * t = q := fun t ht ↦ by
    set u := 1 - 2 * Real.sqrt |lam| * t; have hu := example_lam_neg_u_pos hlam ht
    simp only [r, α]; rw [hsplit hu]
    refine ⟨fun heq ↦ ?_, fun huq ↦ ?_⟩
    · change r₀ * (u ^ ((2 : ℝ)⁻¹) * u ^ δ) = u ^ ((2 : ℝ)⁻¹) * s at heq
      have h2 : u ^ δ = s / r₀ := (eq_div_iff hr₀_pos.ne').mpr
        (mul_right_cancel₀ (Real.rpow_pos_of_pos hu ((2 : ℝ)⁻¹)).ne' (by linarith))
      have h3 : (u ^ δ) ^ δ⁻¹ = q := congrArg (· ^ δ⁻¹) h2
      rwa [← Real.rpow_mul hu.le, mul_inv_cancel₀ hδ_pos.ne', Real.rpow_one] at h3
    · have h1 : r₀ * u ^ δ = s := by rw [huq, hqδ]; field_simp [hr₀_pos.ne']
      calc r₀ * (u ^ ((2 : ℝ)⁻¹) * u ^ δ) = (r₀ * u ^ δ) * u ^ ((2 : ℝ)⁻¹) := by ring
        _ = u ^ ((2 : ℝ)⁻¹) * s := by rw [h1]; ring
  refine ⟨t_ov, ⟨ht_ov_mem, (hrel t_ov ht_ov_mem.2).mpr hu_tov, fun t ⟨hgt, hlt⟩ ↦ ?_⟩,
    fun t' ⟨ht'_mem, heq, _⟩ ↦ mul_left_cancel₀ (show 2 * Real.sqrt |lam| ≠ 0 by positivity)
      (by have := (hrel t' ht'_mem.2).mp heq; linarith)⟩
  set u := 1 - 2 * Real.sqrt |lam| * t; have hu := example_lam_neg_u_pos hlam hlt
  have hu_lt : u < q := by
    have := mul_lt_mul_of_pos_left hgt (show 0 < 2 * Real.sqrt |lam| by positivity); linarith
  simp only [r, α]; rw [hsplit hu]
  nlinarith [Real.rpow_pos_of_pos hu ((2 : ℝ)⁻¹),
    (lt_div_iff₀' hr₀_pos).mp (hqδ ▸ Real.rpow_lt_rpow hu.le hu_lt hδ_pos)]

end Example92

end Papers.arxiv_2604_22073
