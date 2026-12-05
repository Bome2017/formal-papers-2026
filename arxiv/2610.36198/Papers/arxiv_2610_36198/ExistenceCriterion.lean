module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. S. Hallyburton, I. Giorgio, C.
   Rodriguez, "One-dimensional second-gradient elasticity: pantograph-inspired energies and
   solitary waves", arXiv:2610.36198 (v1), https://arxiv.org/abs/2610.36198. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Filter
public import Papers.arxiv_2610_36198.Kinematics
public import Papers.arxiv_2610_36198.VirtualPower
public import Papers.arxiv_2610_36198.FirstIntegral

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Existence Criterion, Exponential Tails, Energy Integrability, and Uniqueness

Formalizes Section 4.1 and Appendix A Part 2 (exact logarithmic expansion of
the quadrature map, exponential tail asymptotics of the strain and stretch profiles, displacement
reconstruction and PDE verification, orientation-preserving bijectivity of the traveling motion,
asymptotic displacement offset, absolute integrability of the total mechanical energy, and
uniqueness up to translation and additive constant) of R. S. Hallyburton, I. Giorgio, and
C. Rodriguez, *One-dimensional second-gradient elasticity: pantograph-inspired energies and
solitary waves* (`arXiv:2610.36198v1`).

## Main declarations

* `IsMatchedTravelingSolitaryWave`, `isMatchedTravelingSolitaryWave_iff_profile_ode`,
  `matched_solitary_wave_first_integral_of_pde`: classical traveling solitary-wave predicate for
  matched pantograph-inspired second-gradient dynamics, equivalence with the profile ODE, and
  derivation of the once-integrated tension equation and universal first integral.
* `quadratureZ_log_expansion`: logarithmic expansion
  `Z(s) = -(1/\lambda) \log s + B + O(s)` as `s \to 0^+`.
* `centeredStretchProfile`, `centeredStretchProfile_spec`, `centeredStrainProfile_exp_tails`:
  stretch profile `f = \eta^{-1} \circ \varepsilon`, exact exponential tail asymptotics
  `O(e^{-2\lambda|z|})`, derivative decay `O(e^{-\lambda|z|})`, and solitary-wave limits.
* `centeredDisplacementProfile`, `centeredStretchProfile_sub_one_integrable`,
  `centeredDisplacementProfile_hasDerivAt`, `centeredDisplacementProfile_solves_pde`,
  `centeredDisplacementProfile_limits_and_offset`, `centeredMotion_bijective`,
  `centeredWave_total_energy_integrable`: displacement profile reconstruction, PDE verification,
  finite endpoint limits with nonzero signed offset, bijective orientation-preserving motion, and
  absolute integrability of the total mechanical energy.
* `centeredStrainProfile_eq_of_first_integral`, `matched_solitary_wave_unique`: global ODE
  uniqueness at the crest and uniqueness up to spatial translation and additive displacement
  constant.
* `proposition_general_solitary_wave`: combined general existence, decay, energy, offset, and
  uniqueness criterion for matched pantograph-inspired solitary waves.

## Source correspondence

Corresponds to `1D_SG_Elasticity_v26.tex`, Section 4.1
(lines 1175–1200, 1248–1309) and Appendix A Part 2 (lines 2065–2127).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_36198

open Filter MeasureTheory Set Topology Asymptotics

/-! ### Private Calculus, Asymptotics, and Integrability Helpers -/

private lemma iteratedDeriv_two_comp_of_contDiffAt {g h : ℝ → ℝ} {x : ℝ}
    (hg : ContDiffAt ℝ (2 : ℕ) g (h x)) (hh : ContDiffAt ℝ (2 : ℕ) h x) :
    iteratedDeriv 2 (fun y ↦ g (h y)) x =
      iteratedDeriv 2 g (h x) * (deriv h x) ^ 2 + deriv g (h x) * iteratedDeriv 2 h x := by
  have hgev : ∀ᶠ z in 𝓝 (h x), DifferentiableAt ℝ g z := by
    filter_upwards [hg.eventually (by simp)] with z hz using hz.differentiableAt (by simp)
  have hderiv_ev : deriv (fun y ↦ g (h y)) =ᶠ[𝓝 x] fun y ↦ deriv g (h y) * deriv h y := by
    filter_upwards [hh.continuousAt.eventually hgev, hh.eventually (by simp)] with y hgy hhy
    exact (hgy.hasDerivAt.comp y (hhy.differentiableAt (by simp)).hasDerivAt).deriv
  have hg'_at : HasDerivAt (deriv g) (iteratedDeriv 2 g (h x)) (h x) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact ((hg.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)).hasDerivAt
  have hh'_at : HasDerivAt (deriv h) (iteratedDeriv 2 h x) x := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact ((hh.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)).hasDerivAt
  have hprod : HasDerivAt (fun y ↦ deriv g (h y) * deriv h y)
      (iteratedDeriv 2 g (h x) * deriv h x * deriv h x +
        deriv g (h x) * iteratedDeriv 2 h x) x := by
    simpa only [Function.comp_def] using
      (hg'_at.comp x (hh.differentiableAt (by simp)).hasDerivAt).fun_mul hh'_at
  rw [iteratedDeriv_succ, iteratedDeriv_one, Filter.EventuallyEq.deriv_eq hderiv_ev, hprod.deriv]
  ring

private lemma tendsto_iteratedDeriv_two_comp_zero {g h : ℝ → ℝ} {U_set : Set ℝ} {y₀ : ℝ}
    (hU_open : IsOpen U_set) (hy₀ : y₀ ∈ U_set) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U_set)
    (hh : ContDiff ℝ (2 : ℕ) h) (hh_mem : ∀ z, h z ∈ U_set)
    (hh_tend : Tendsto h (cocompact ℝ) (𝓝 y₀))
    (hh'_tend : Tendsto (deriv h) (cocompact ℝ) (𝓝 0))
    (hh''_tend : Tendsto (iteratedDeriv 2 h) (cocompact ℝ) (𝓝 0)) :
    Tendsto (iteratedDeriv 2 (fun z ↦ g (h z))) (cocompact ℝ) (𝓝 0) := by
  have hg'_cont : ContinuousAt (deriv g) y₀ :=
    (hg.deriv_of_isOpen hU_open (m := (⊤ : ℕ∞)) (by simp)).continuousOn.continuousAt
      (hU_open.mem_nhds hy₀)
  have hg''_cont : ContinuousAt (iteratedDeriv 2 g) y₀ := by
    have hcd : ContDiffAt ℝ (2 : ℕ) g y₀ :=
      (hg.contDiffAt (hU_open.mem_nhds hy₀)).of_le (WithTop.coe_le_coe.mpr le_top)
    have heq : iteratedDeriv 2 g = deriv (deriv g) := by
      ext x; rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [heq]
    exact ((hcd.derivWithin (m := 1) (by norm_num)).derivWithin (m := 0) (by norm_num)).continuousAt
  have hlim : Tendsto (fun z ↦ iteratedDeriv 2 g (h z) * (deriv h z) ^ 2 +
      deriv g (h z) * iteratedDeriv 2 h z) (cocompact ℝ) (𝓝 0) := by
    simpa only [Function.comp_def, zero_pow two_ne_zero, mul_zero, add_zero] using
      ((hg''_cont.tendsto.comp hh_tend).mul (hh'_tend.pow 2)).add
        ((hg'_cont.tendsto.comp hh_tend).mul hh''_tend)
  refine hlim.congr fun z ↦ ?_
  have hg_cd2 : ContDiffAt ℝ (2 : ℕ) g (h z) :=
    (hg.contDiffAt (hU_open.mem_nhds (hh_mem z))).of_le (WithTop.coe_le_coe.mpr le_top)
  exact (iteratedDeriv_two_comp_of_contDiffAt hg_cd2 hh.contDiffAt).symm

private lemma isBigO_even_cocompact {g h : ℝ → ℝ}
    (hg_even : ∀ z, g (-z) = g z) (hh_even : ∀ z, h (-z) = h z)
    (htop : g =O[atTop] h) : g =O[cocompact ℝ] h := by
  rw [cocompact_eq_atBot_atTop, isBigO_sup]
  exact ⟨(htop.comp_tendsto tendsto_neg_atBot_atTop).congr'
    (Eventually.of_forall hg_even) (Eventually.of_forall hh_even), htop⟩

private lemma isBigO_exp_neg_two_mul_abs {a : ℝ} (ha : 0 < a) :
    (fun z : ℝ ↦ Real.exp (-2 * a * |z|)) =O[cocompact ℝ] (fun z : ℝ ↦ Real.exp (-a * |z|)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, Eventually.of_forall fun z ↦ ?_⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    abs_of_pos (Real.exp_pos _), one_mul]
  exact Real.exp_le_exp.mpr (by nlinarith [abs_nonneg z])

private lemma exp_neg_mul_abs_sq (a z : ℝ) :
    (Real.exp (-a * |z|)) ^ 2 = Real.exp (-2 * a * |z|) := by
  rw [sq, ← Real.exp_add]; congr 1; ring

private lemma isBigO_of_sub_exp_two {g : ℝ → ℝ} {c a : ℝ} (ha : 0 < a)
    (h : (fun z ↦ g z - c * Real.exp (-a * |z|)) =O[cocompact ℝ]
      (fun z ↦ Real.exp (-2 * a * |z|))) :
    g =O[cocompact ℝ] (fun z ↦ Real.exp (-a * |z|)) :=
  ((h.trans (isBigO_exp_neg_two_mul_abs ha)).add
    ((isBigO_refl (fun z : ℝ ↦ Real.exp (-a * |z|)) (cocompact ℝ)).const_mul_left c)).congr'
    (Eventually.of_forall fun z ↦ by ring) (Eventually.of_forall fun _ ↦ rfl)

private lemma integrable_exp_neg_mul_abs {a : ℝ} (ha : 0 < a) :
    Integrable (fun z : ℝ ↦ Real.exp (-a * |z|)) volume := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  refine IntegrableOn.union
    ((integrableOn_exp_mul_Iic ha (0 : ℝ)).congr_fun
      (fun z hz ↦ by rw [abs_of_nonpos hz]; ring_nf) measurableSet_Iic)
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) (0 : ℝ)).congr_fun
      (fun z hz ↦ by rw [abs_of_pos hz]) measurableSet_Ioi)

private lemma integrable_of_continuous_of_isBigO_exp_neg_abs {g : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hg_cont : Continuous g)
    (hg_bigO : g =O[cocompact ℝ] (fun z : ℝ ↦ Real.exp (-a * |z|))) :
    Integrable g volume := by
  rcases Asymptotics.isBigO_iff.mp hg_bigO with ⟨C, hC⟩
  rw [Filter.Eventually, Filter.mem_cocompact] at hC
  rcases hC with ⟨K, hK_c, hK_sub⟩
  rcases hK_c.isBounded.subset_closedBall (0 : ℝ) with ⟨R, hR⟩
  let M : ℝ := max R 1
  have hK_Icc : K ⊆ Icc (-M) M := fun x hx ↦ by
    have hb : |x| ≤ R := by simpa [Metric.mem_closedBall, Real.dist_eq] using hR hx
    exact abs_le.mp (hb.trans (le_max_left R 1))
  rw [← integrableOn_univ, ← union_compl_self (Icc (-M) M)]
  refine IntegrableOn.union hg_cont.continuousOn.integrableOn_Icc ?_
  have hdom : IntegrableOn (fun z : ℝ ↦ |C| * Real.exp (-a * |z|)) (Icc (-M) M)ᶜ volume :=
    ((integrable_exp_neg_mul_abs ha).const_mul |C|).integrableOn
  refine hdom.mono' hg_cont.aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Icc.compl]
  refine Eventually.of_forall fun z hz ↦ ?_
  have hle : ‖g z‖ ≤ C * ‖Real.exp (-a * |z|)‖ := hK_sub fun hK ↦ hz (hK_Icc hK)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hle
  rw [Real.norm_eq_abs]
  exact hle.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)

private lemma tendsto_exp_neg_mul_abs_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun z : ℝ ↦ Real.exp (-a * |z|)) (cocompact ℝ) (𝓝 0) := by
  rw [cocompact_eq_atBot_atTop, tendsto_sup]
  have htop : Tendsto (fun z : ℝ ↦ Real.exp (-a * z)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr ha))
  refine ⟨(htop.comp tendsto_neg_atBot_atTop).congr' ?_, htop.congr' ?_⟩
  · filter_upwards [eventually_le_atBot (0 : ℝ)] with z hz
    dsimp only [Function.comp_apply]
    rw [abs_of_nonpos hz]
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with z hz using by rw [abs_of_nonneg hz]

private lemma strain_mem_range_of_uIcc (S : NormalizedStrain) {σ A s : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hA : 0 < A) (hseg : uIcc 0 (σ * A) ⊆ S.range)
    (hs : s ∈ Icc 0 A) : σ * s ∈ S.range := by
  apply hseg
  rcases hσ with rfl | rfl
  · rw [one_mul, one_mul, uIcc_of_le hA.le]; exact hs
  · rw [neg_one_mul, neg_one_mul, uIcc_of_ge (neg_nonpos.mpr hA.le)]
    exact ⟨neg_le_neg hs.2, neg_nonpos.mpr hs.1⟩

private lemma mul_mem_Icc_of_mem_uIcc {σ A x : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hA : 0 < A) (hx : x ∈ uIcc 0 (σ * A)) :
    0 ≤ σ * x ∧ σ * x ≤ A := by
  rcases hσ with rfl | rfl
  · rw [one_mul, uIcc_of_le hA.le] at hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · rw [neg_one_mul, uIcc_of_ge (neg_nonpos.mpr hA.le)] at hx
    exact ⟨by linarith [hx.2], by linarith [hx.1]⟩

/-! ### Section 4.1: Traveling Solitary-Wave Predicate, Profile ODE, and First Integral -/

/-- Classical traveling solitary-wave predicate for the unforced matched second-gradient dynamic
equation `\rho_0 \ddot U = \partial_X(P - \partial_X M)` with traveling ansatz
`U(X, t) = \mathcal{U}(X - ct)` and stretch profile `f(z) = 1 + \mathcal{U}'(z)`.
Requires `\mathcal{U} \in C^4(\mathbb{R})`, admissible stretches `f(z) \in S.J`, the dynamic PDE
for all `(X, t) \in \mathbb{R}^2`, and the solitary-wave asymptotic limits
`f(z) \to 1`, `f'(z) \to 0`, `f''(z) \to 0` as `|z| \to \infty`. -/
def IsMatchedTravelingSolitaryWave (S : NormalizedStrain) (U : ℝ → ℝ)
    (ρ₀ c κ : ℝ) (disp : ℝ → ℝ) : Prop :=
  let f : ℝ → ℝ := fun z ↦ 1 + deriv disp z
  ContDiff ℝ (4 : ℕ) disp ∧
  (∀ z, f z ∈ S.J) ∧
  (∀ X t,
    ρ₀ * iteratedDeriv 2 (fun s ↦ disp (X - c * s)) t =
      deriv (fun y ↦
        matchedPiolaForce κ S.η U (fun x ↦ f (x - c * t)) y -
          deriv (matchedPiolaDoubleForce κ S.η (fun x ↦ f (x - c * t))) y) X) ∧
  Tendsto f (cocompact ℝ) (𝓝 1) ∧
  Tendsto (deriv f) (cocompact ℝ) (𝓝 0) ∧
  Tendsto (iteratedDeriv 2 f) (cocompact ℝ) (𝓝 0)

lemma isMatchedTravelingSolitaryWave_def (S : NormalizedStrain) (U : ℝ → ℝ)
    (ρ₀ c κ : ℝ) (disp : ℝ → ℝ) :
    IsMatchedTravelingSolitaryWave S U ρ₀ c κ disp =
      (let f : ℝ → ℝ := fun z ↦ 1 + deriv disp z
       ContDiff ℝ (4 : ℕ) disp ∧
       (∀ z, f z ∈ S.J) ∧
       (∀ X t,
         ρ₀ * iteratedDeriv 2 (fun s ↦ disp (X - c * s)) t =
           deriv (fun y ↦
             matchedPiolaForce κ S.η U (fun x ↦ f (x - c * t)) y -
               deriv (matchedPiolaDoubleForce κ S.η (fun x ↦ f (x - c * t))) y) X) ∧
       Tendsto f (cocompact ℝ) (𝓝 1) ∧
       Tendsto (deriv f) (cocompact ℝ) (𝓝 0) ∧
       Tendsto (iteratedDeriv 2 f) (cocompact ℝ) (𝓝 0)) := by
  rfl

private lemma traveling_second_time_deriv {disp : ℝ → ℝ} (hdisp : ContDiff ℝ (4 : ℕ) disp)
    (X c t : ℝ) :
    iteratedDeriv 2 (fun s ↦ disp (X - c * s)) t =
      c ^ 2 * deriv (fun z ↦ 1 + deriv disp z) (X - c * t) := by
  have hlin : ∀ s, HasDerivAt (fun τ ↦ X - c * τ) (-c) s := fun s ↦ by
    simpa only [mul_one] using ((hasDerivAt_id' s).const_mul c).const_sub X
  have hd1 : ∀ s, HasDerivAt (fun τ ↦ disp (X - c * τ))
      (-c * deriv disp (X - c * s)) s := fun s ↦ by
    have hcomp : HasDerivAt (fun τ ↦ disp (X - c * τ)) (deriv disp (X - c * s) * (-c)) s := by
      simpa only [Function.comp_def] using
        ((hdisp.differentiable (by simp) (X - c * s)).hasDerivAt).comp s (hlin s)
    simpa only [mul_comm] using hcomp
  have hderiv_fun : deriv (fun s ↦ disp (X - c * s)) =
      fun s ↦ -c * deriv disp (X - c * s) := funext fun s ↦ (hd1 s).deriv
  have hdisp'_diff : DifferentiableAt ℝ (deriv disp) (X - c * t) :=
    ((hdisp.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ (4 : ℕ))).deriv' (n := 1)).differentiable
      (by simp) (X - c * t)
  have hcomp2 : HasDerivAt (fun s ↦ deriv disp (X - c * s))
      (deriv (deriv disp) (X - c * t) * (-c)) t := by
    simpa only [Function.comp_def] using hdisp'_diff.hasDerivAt.comp t (hlin t)
  have hd2 : HasDerivAt (fun s ↦ -c * deriv disp (X - c * s))
      (c ^ 2 * deriv (deriv disp) (X - c * t)) t := by
    have hmul := hcomp2.const_mul (-c)
    have hval : -c * (deriv (deriv disp) (X - c * t) * -c) =
        c ^ 2 * deriv (deriv disp) (X - c * t) := by ring
    rwa [hval] at hmul
  rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_fun, hd2.deriv, deriv_const_add']

private lemma matched_tension_shift (κ : ℝ) (η U f : ℝ → ℝ) (a X : ℝ) :
    deriv (fun y ↦
      matchedPiolaForce κ η U (fun x ↦ f (x - a)) y -
        deriv (matchedPiolaDoubleForce κ η (fun x ↦ f (x - a))) y) X =
      deriv (fun y ↦
        matchedPiolaForce κ η U f y - deriv (matchedPiolaDoubleForce κ η f) y) (X - a) := by
  have hP : ∀ y, matchedPiolaForce κ η U (fun x ↦ f (x - a)) y =
      matchedPiolaForce κ η U f (y - a) := fun y ↦ by
    rw [matchedPiolaForce_def, matchedPiolaForce_def, deriv_comp_sub_const]
  have hM : matchedPiolaDoubleForce κ η (fun x ↦ f (x - a)) =
      fun y ↦ matchedPiolaDoubleForce κ η f (y - a) := funext fun y ↦ by
    rw [matchedPiolaDoubleForce_def, matchedPiolaDoubleForce_def, deriv_comp_sub_const]
  let T : ℝ → ℝ := fun z ↦ matchedPiolaForce κ η U f z - deriv (matchedPiolaDoubleForce κ η f) z
  have hfun : (fun y ↦ matchedPiolaForce κ η U (fun x ↦ f (x - a)) y -
        deriv (matchedPiolaDoubleForce κ η (fun x ↦ f (x - a))) y) =
      fun y ↦ T (y - a) := funext fun y ↦ by rw [hP y, hM, deriv_comp_sub_const]
  rw [hfun]
  exact deriv_comp_sub_const T a X

/-- A `C^4` traveling displacement profile satisfies the dynamic matched second-gradient PDE in
`(X, t)` if and only if its stretch profile `f(z) = 1 + \mathcal{U}'(z)` satisfies the
one-dimensional traveling-wave ODE `\rho_0 c^2 f'(z) = (P - M')'(z)` for all `z \in \mathbb{R}`. -/
theorem isMatchedTravelingSolitaryWave_iff_profile_ode (S : NormalizedStrain)
    (U : ℝ → ℝ) (ρ₀ c κ : ℝ) (disp : ℝ → ℝ) :
    IsMatchedTravelingSolitaryWave S U ρ₀ c κ disp ↔
      let f : ℝ → ℝ := fun z ↦ 1 + deriv disp z
      ContDiff ℝ (4 : ℕ) disp ∧
      (∀ z, f z ∈ S.J) ∧
      (∀ z, ρ₀ * c ^ 2 * deriv f z =
        deriv (fun y ↦
          matchedPiolaForce κ S.η U f y -
            deriv (matchedPiolaDoubleForce κ S.η f) y) z) ∧
      Tendsto f (cocompact ℝ) (𝓝 1) ∧
      Tendsto (deriv f) (cocompact ℝ) (𝓝 0) ∧
      Tendsto (iteratedDeriv 2 f) (cocompact ℝ) (𝓝 0) := by
  rw [isMatchedTravelingSolitaryWave_def]
  let f : ℝ → ℝ := fun z ↦ 1 + deriv disp z
  constructor
  · rintro ⟨hdisp, hfJ, hpde, hlim1, hlim2, hlim3⟩
    refine ⟨hdisp, hfJ, fun z ↦ ?_, hlim1, hlim2, hlim3⟩
    have h0 := hpde z 0
    rw [traveling_second_time_deriv hdisp z c 0,
      matched_tension_shift κ S.η U f (c * 0) z] at h0
    simp only [mul_zero, sub_zero] at h0
    linarith
  · rintro ⟨hdisp, hfJ, hode, hlim1, hlim2, hlim3⟩
    refine ⟨hdisp, hfJ, fun X t ↦ ?_, hlim1, hlim2, hlim3⟩
    rw [traveling_second_time_deriv hdisp X c t,
      matched_tension_shift κ S.η U f (c * t) X]
    linarith [hode (X - c * t)]

/-- Any classical traveling solitary wave of the unforced matched second-gradient dynamic PDE
satisfies the once-integrated tension equation, the second-order strain profile ODE
`\kappa \varepsilon'' = Q_c'(\varepsilon)`, and the universal first integral
`\frac{\kappa}{2} (\varepsilon')^2 = Q_c(\varepsilon)`. -/
theorem matched_solitary_wave_first_integral_of_pde (S : NormalizedStrain) {U : ℝ → ℝ}
    {ρ₀ c κ : ℝ} {disp : ℝ → ℝ}
    (hU_cd : ContDiffOn ℝ (2 : ℕ) U S.range) (hU0 : U 0 = 0) (hU'0 : deriv U 0 = 0)
    (hwave : IsMatchedTravelingSolitaryWave S U ρ₀ c κ disp) :
    let f : ℝ → ℝ := fun z ↦ 1 + deriv disp z
    let ε : ℝ → ℝ := fun z ↦ S.η (f z)
    (∀ z, deriv S.η (f z) * (deriv U (ε z) - κ * iteratedDeriv 2 ε z) =
      ρ₀ * c ^ 2 * (f z - 1)) ∧
    (∀ z, κ * iteratedDeriv 2 ε z = deriv (effectivePotential S U ρ₀ c) (ε z)) ∧
    (∀ z, κ / 2 * (deriv ε z) ^ 2 = effectivePotential S U ρ₀ c (ε z)) := by
  intro f ε
  rw [isMatchedTravelingSolitaryWave_iff_profile_ode] at hwave
  rcases hwave with ⟨hdisp_cd, hfJ, hode, hf_lim, hf'_lim, hf''_lim⟩
  have hf_cd3 : ContDiff ℝ (3 : ℕ) f := contDiff_const.add (hdisp_cd.deriv' (n := 3))
  have hε_mem : ∀ z, ε z ∈ S.range := fun z ↦ by
    rw [NormalizedStrain.range_def]; exact ⟨f z, hfJ z, rfl⟩
  have hε_cd3 : ContDiff ℝ (3 : ℕ) ε :=
    (S.contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top)).comp_contDiff hf_cd3 hfJ
  have hε_cd2 : ContDiff ℝ (2 : ℕ) ε := hε_cd3.of_le (by norm_num)
  have hε_tend : Tendsto ε (cocompact ℝ) (𝓝 0) := by
    have hc : ContinuousAt S.η 1 := S.continuousOn.continuousAt (S.isOpen_J.mem_nhds S.one_mem)
    simpa only [Function.comp_def, S.map_one] using hc.tendsto.comp hf_lim
  have hη'_tend : Tendsto (fun z ↦ deriv S.η (f z)) (cocompact ℝ) (𝓝 1) := by
    have hc : ContinuousAt (deriv S.η) 1 :=
      (S.contDiffOn.deriv_of_isOpen S.isOpen_J (m := (⊤ : ℕ∞))
        (by simp)).continuousOn.continuousAt (S.isOpen_J.mem_nhds S.one_mem)
    simpa only [Function.comp_def, S.deriv_one] using hc.tendsto.comp hf_lim
  have hε'_tend : Tendsto (deriv ε) (cocompact ℝ) (𝓝 0) :=
    (by simpa only [one_mul] using hη'_tend.mul hf'_lim :
      Tendsto (fun z ↦ deriv S.η (f z) * deriv f z) (cocompact ℝ) (𝓝 0)).congr fun z ↦
        (((S.hasDerivAt (hfJ z)).comp z (hf_cd3.differentiable (by simp) z).hasDerivAt).deriv).symm
  have hε''_tend : Tendsto (iteratedDeriv 2 ε) (cocompact ℝ) (𝓝 0) :=
    tendsto_iteratedDeriv_two_comp_zero S.isOpen_J S.one_mem S.contDiffOn
      (hf_cd3.of_le (by norm_num)) hfJ hf_lim hf'_lim hf''_lim
  let G : ℝ → ℝ := fun z ↦
    deriv S.η (f z) * (deriv U (ε z) - κ * iteratedDeriv 2 ε z) - ρ₀ * c ^ 2 * (f z - 1)
  have hT_eq : (fun y ↦ matchedPiolaForce κ S.η U f y -
      deriv (matchedPiolaDoubleForce κ S.η f) y) =
      fun y ↦ deriv S.η (f y) * (deriv U (ε y) - κ * iteratedDeriv 2 ε y) := funext fun y ↦
    matched_effective_tension S κ ((hf_cd3.of_le (by norm_num)).contDiffAt) (hfJ y)
  have hT_diff : Differentiable ℝ
      (fun z ↦ deriv S.η (f z) * (deriv U (ε z) - κ * iteratedDeriv 2 ε z)) := by
    have hη'f : Differentiable ℝ (fun z ↦ deriv S.η (f z)) :=
      ((S.contDiffOn.deriv_of_isOpen S.isOpen_J (m := (⊤ : ℕ∞)) (by simp)).of_le
        (WithTop.coe_le_coe.mpr le_top)).comp_contDiff
        (hf_cd3.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ (3 : ℕ))) hfJ |>.differentiable (by simp)
    have hU'ε : Differentiable ℝ (fun z ↦ deriv U (ε z)) :=
      (hU_cd.deriv_of_isOpen S.isOpen_range (m := 1) (by norm_num)).comp_contDiff
        (hε_cd3.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ (3 : ℕ))) hε_mem |>.differentiable (by simp)
    have hε''_diff : Differentiable ℝ (iteratedDeriv 2 ε) := by
      have heq : iteratedDeriv 2 ε = deriv (deriv ε) := by
        ext x; rw [iteratedDeriv_succ, iteratedDeriv_one]
      rw [heq]
      exact ((hε_cd3.deriv' (n := 2)).deriv' (n := 1)).differentiable (by simp)
    exact hη'f.mul (hU'ε.sub (hε''_diff.const_mul κ))
  have hG_diff : Differentiable ℝ G :=
    hT_diff.sub (((hf_cd3.differentiable (by simp)).sub_const 1).const_mul (ρ₀ * c ^ 2))
  have hG_deriv : ∀ z, deriv G z = 0 := fun z ↦ by
    have hlin : HasDerivAt (fun y ↦ ρ₀ * c ^ 2 * (f y - 1)) (ρ₀ * c ^ 2 * deriv f z) z :=
      ((hf_cd3.differentiable (by simp) z).hasDerivAt.sub_const 1).const_mul (ρ₀ * c ^ 2)
    have hode_z := hode z
    rw [hT_eq] at hode_z
    change deriv (fun y ↦ deriv S.η (f y) * (deriv U (ε y) - κ * iteratedDeriv 2 ε y) -
      ρ₀ * c ^ 2 * (f y - 1)) z = 0
    rw [((hT_diff z).hasDerivAt.fun_sub hlin).deriv]
    linarith
  have hG_const := is_const_of_deriv_eq_zero hG_diff hG_deriv
  have hG_lim : Tendsto G atTop (𝓝 0) := by
    have hU'_cont : ContinuousAt (deriv U) 0 :=
      (hU_cd.deriv_of_isOpen S.isOpen_range (m := 1) (by norm_num)).continuousOn.continuousAt
        (S.isOpen_range.mem_nhds S.zero_mem_range)
    have hU'_tend : Tendsto (fun z ↦ deriv U (ε z)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, hU'0] using
        hU'_cont.tendsto.comp (hε_tend.mono_left atTop_le_cocompact)
    simpa only [G, mul_zero, sub_self, mul_one] using
      ((hη'_tend.mono_left atTop_le_cocompact).mul
        (hU'_tend.sub ((hε''_tend.mono_left atTop_le_cocompact).const_mul κ))).sub
        (((hf_lim.mono_left atTop_le_cocompact).sub (tendsto_const_nhds (x := (1 : ℝ)))).const_mul
          (ρ₀ * c ^ 2))
  have htension : ∀ z, deriv S.η (f z) * (deriv U (ε z) - κ * iteratedDeriv 2 ε z) =
      ρ₀ * c ^ 2 * (f z - 1) := fun z ↦ by
    have hGz : G z = 0 :=
      tendsto_nhds_unique (tendsto_const_nhds.congr fun x ↦ (hG_const x z).symm) hG_lim
    dsimp only [G] at hGz; linarith
  have hode_ε : ∀ z, κ * iteratedDeriv 2 ε z =
      deriv (effectivePotential S U ρ₀ c) (ε z) := fun z ↦ by
    have hU_diff : DifferentiableAt ℝ U (ε z) :=
      (hU_cd.contDiffAt (S.isOpen_range.mem_nhds (hε_mem z))).differentiableAt (by simp)
    rw [deriv_effectivePotential_eq_div S ρ₀ c (hε_mem z) hU_diff, S.inv_apply (hfJ z)]
    have hη'_ne : deriv S.η (f z) ≠ 0 := (S.deriv_pos (f z) (hfJ z)).ne'
    have ht := htension z; dsimp only [f] at hη'_ne ht ⊢; field_simp [hη'_ne]; linarith
  have hQ_cd2 : ContDiffOn ℝ (2 : ℕ) (effectivePotential S U ρ₀ c) S.range := by
    rw [funext (effectivePotential_def S U ρ₀ c)]
    exact hU_cd.sub (contDiffOn_const.mul
      (((S.contDiffOn_inv.of_le (WithTop.coe_le_coe.mpr le_top)).sub contDiffOn_const).pow 2))
  let E : ℝ → ℝ := fun z ↦ κ / 2 * (deriv ε z) ^ 2 - effectivePotential S U ρ₀ c (ε z)
  have hE_deriv : ∀ z, HasDerivAt E 0 z := fun z ↦ by
    have hε1 : HasDerivAt ε (deriv ε z) z := (hε_cd2.differentiable (by simp) z).hasDerivAt
    have hε2 : HasDerivAt (deriv ε) (iteratedDeriv 2 ε z) z := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact ((hε_cd2.deriv' (n := 1)).differentiable (by simp) z).hasDerivAt
    have hQ_comp : HasDerivAt (fun x ↦ effectivePotential S U ρ₀ c (ε x))
        (deriv (effectivePotential S U ρ₀ c) (ε z) * deriv ε z) z := by
      simpa only [Function.comp_def] using
        (((hQ_cd2.contDiffAt (S.isOpen_range.mem_nhds (hε_mem z))).differentiableAt
          (by simp)).hasDerivAt).comp z hε1
    have hsub := ((hε2.fun_pow 2).const_mul (κ / 2)).fun_sub hQ_comp
    have hzero : κ / 2 * (2 * (deriv ε z) ^ (2 - 1) * iteratedDeriv 2 ε z) -
        deriv (effectivePotential S U ρ₀ c) (ε z) * deriv ε z = 0 := by
      have ho := hode_ε z; norm_num; linear_combination deriv ε z * ho
    rw [Nat.cast_ofNat] at hsub
    rwa [hzero] at hsub
  have hE_const := is_const_of_deriv_eq_zero (fun z ↦ (hE_deriv z).differentiableAt)
    (fun z ↦ (hE_deriv z).deriv)
  have hE_lim : Tendsto E atTop (𝓝 0) := by
    have hQ_cont0 := hQ_cd2.continuousOn.continuousAt (S.isOpen_range.mem_nhds S.zero_mem_range)
    have hQ_tend : Tendsto (fun z ↦ effectivePotential S U ρ₀ c (ε z)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, effectivePotential_zero S ρ₀ c hU0] using
        hQ_cont0.tendsto.comp (hε_tend.mono_left atTop_le_cocompact)
    simpa only [E, zero_pow two_ne_zero, mul_zero, sub_self] using
      (((hε'_tend.mono_left atTop_le_cocompact).pow 2).const_mul (κ / 2)).sub hQ_tend
  have hfi : ∀ z, κ / 2 * (deriv ε z) ^ 2 = effectivePotential S U ρ₀ c (ε z) := fun z ↦ by
    have hEz : E z = 0 :=
      tendsto_nhds_unique (tendsto_const_nhds.congr fun x ↦ (hE_const x z).symm) hE_lim
    dsimp only [E] at hEz; linarith
  exact ⟨htension, hode_ε, hfi⟩

/-! ### Appendix A Part 2: Quadrature Logarithmic Expansion and Exponential Tails -/

/-- Pointwise rationalization bound for `\sqrt{\kappa / (2 q(t))} - (\lambda t)^{-1}` near `0`. -/
private lemma inv_sqrt_q_sub_inv_le {κ μc C₁ t qt : ℝ}
    (hμc : 0 < μc) (hC₁ : 0 < C₁) (ht : 0 < t) (hqt : 0 < qt)
    (hdiff : |qt - μc / 2 * t ^ 2| ≤ C₁ * t ^ 3) (hq_lb : μc / 4 * t ^ 2 ≤ qt) :
    |Real.sqrt (κ / 2) * (Real.sqrt qt)⁻¹ - (Real.sqrt (μc / κ) * t)⁻¹| ≤
      Real.sqrt (κ / 2) * (C₁ / (Real.sqrt (μc / 4) * (μc / 2))) := by
  have ha_pos : 0 < Real.sqrt qt := Real.sqrt_pos.mpr hqt
  have hb_pos : 0 < Real.sqrt (μc / 2) * t := mul_pos (Real.sqrt_pos.mpr (half_pos hμc)) ht
  have hsqrt_qt : Real.sqrt (μc / 4) * t ≤ Real.sqrt qt := by
    rw [← Real.sqrt_sq ht.le, ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt hq_lb
  have hlam_eq : (Real.sqrt (μc / κ) * t)⁻¹ = Real.sqrt (κ / 2) * (Real.sqrt (μc / 2) * t)⁻¹ := by
    have h1 : Real.sqrt (μc / κ) = Real.sqrt (μc / 2) / Real.sqrt (κ / 2) := by
      rw [← Real.sqrt_div (half_pos hμc).le, div_div_div_cancel_right₀ two_ne_zero]
    rw [h1, mul_inv, inv_div, div_eq_mul_inv, mul_inv, mul_assoc]
  have hrat : (Real.sqrt qt)⁻¹ - (Real.sqrt (μc / 2) * t)⁻¹ =
      (μc / 2 * t ^ 2 - qt) /
        (Real.sqrt qt * (Real.sqrt (μc / 2) * t) * (Real.sqrt qt + Real.sqrt (μc / 2) * t)) := by
    have hsum_pos : 0 < Real.sqrt qt + Real.sqrt (μc / 2) * t := add_pos ha_pos hb_pos
    field_simp [ha_pos.ne', hb_pos.ne', hsum_pos.ne']
    have h1 : (Real.sqrt (μc / 2) * t - Real.sqrt qt) *
        (Real.sqrt qt + Real.sqrt (μc / 2) * t) =
        (Real.sqrt (μc / 2) * t) ^ 2 - (Real.sqrt qt) ^ 2 := by ring
    rw [mul_pow, Real.sq_sqrt (half_pos hμc).le, Real.sq_sqrt hqt.le] at h1
    linarith
  have hden_lb : Real.sqrt (μc / 4) * (μc / 2) * t ^ 3 ≤
      Real.sqrt qt * (Real.sqrt (μc / 2) * t) * (Real.sqrt qt + Real.sqrt (μc / 2) * t) := by
    have h1 : Real.sqrt (μc / 2) * t ≤ Real.sqrt qt + Real.sqrt (μc / 2) * t := by linarith
    have h2 : (Real.sqrt (μc / 4) * t) * (Real.sqrt (μc / 2) * t) * (Real.sqrt (μc / 2) * t) ≤
        Real.sqrt qt * (Real.sqrt (μc / 2) * t) * (Real.sqrt qt + Real.sqrt (μc / 2) * t) := by
      gcongr
    have h3 : (Real.sqrt (μc / 4) * t) * (Real.sqrt (μc / 2) * t) * (Real.sqrt (μc / 2) * t) =
        Real.sqrt (μc / 4) * (μc / 2) * t ^ 3 := by
      linear_combination (Real.sqrt (μc / 4) * t ^ 3) * Real.sq_sqrt (half_pos hμc).le
    linarith
  have hden_pos : 0 < Real.sqrt qt * (Real.sqrt (μc / 2) * t) *
      (Real.sqrt qt + Real.sqrt (μc / 2) * t) :=
    mul_pos (mul_pos ha_pos hb_pos) (add_pos ha_pos hb_pos)
  have hden_lb_pos : 0 < Real.sqrt (μc / 4) * (μc / 2) * t ^ 3 :=
    mul_pos (mul_pos (Real.sqrt_pos.mpr (by positivity)) (half_pos hμc)) (pow_pos ht 3)
  rw [hlam_eq, ← mul_sub, hrat, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_div,
    abs_sub_comm, abs_of_pos hden_pos]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  calc |qt - μc / 2 * t ^ 2| / _
      ≤ (C₁ * t ^ 3) / (Real.sqrt (μc / 4) * (μc / 2) * t ^ 3) :=
        div_le_div₀ (mul_nonneg hC₁.le (pow_nonneg ht.le 3)) hdiff hden_lb_pos hden_lb
    _ = C₁ / (Real.sqrt (μc / 4) * (μc / 2)) := mul_div_mul_right _ _ (pow_pos ht 3).ne'

/-- Logarithmic expansion of the quadrature map near the reference state `s = 0`:
if `q(s) = \frac{\mu_c}{2} s^2 + O(s^3)` with `\mu_c > 0`, `q > 0` on `(0, A)`, and `q(A) = 0`,
`q'(A) < 0`, then with `\lambda = \sqrt{\mu_c / \kappa}` there exists `B \in \mathbb{R}` such that
`Z(s) = -(1 / \lambda) \log s + B + O(s)` as `s \to 0^+`. -/
theorem quadratureZ_log_expansion {κ μc : ℝ} {q : ℝ → ℝ} {A : ℝ}
    (hκ : 0 < κ) (hμc : 0 < μc) (hA : 0 < A)
    (hq_cont : ContinuousOn q (Icc 0 A)) (hq_cd0 : ContDiffAt ℝ (3 : ℕ) q 0)
    (hq_diffA : DifferentiableAt ℝ q A) (hq0 : q 0 = 0) (hq'0 : deriv q 0 = 0)
    (hq''0 : iteratedDeriv 2 q 0 = μc) (hq_pos : ∀ t ∈ Ioo 0 A, 0 < q t)
    (hq_A : q A = 0) (hq'_A : deriv q A < 0) :
    ∃ B : ℝ,
      (fun s ↦ quadratureZ κ q A s - (-(1 / Real.sqrt (μc / κ)) * Real.log s + B))
        =O[𝓝[>] 0] (fun s ↦ s) := by
  let lam : ℝ := Real.sqrt (μc / κ)
  have hlam : 0 < lam := Real.sqrt_pos.mpr (div_pos hμc hκ)
  let g : ℝ → ℝ := fun t ↦ Real.sqrt (κ / 2) * (Real.sqrt (q t))⁻¹ - (lam * t)⁻¹
  have hbig : (fun t : ℝ ↦ q t - μc / 2 * t ^ 2) =O[𝓝 0] (fun t : ℝ ↦ t ^ 3) := by
    refine (isBigO_taylor_sub_of_contDiffAt (n := 2) hq_cd0).congr'
      (Eventually.of_forall fun t ↦ ?_) (Eventually.of_forall fun t ↦ by simp)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      iteratedDeriv_zero, iteratedDeriv_one, hq0, hq'0, hq''0, Nat.factorial, Nat.cast_one,
      Nat.cast_mul, sub_zero]
    ring
  rcases Asymptotics.isBigO_iff.mp hbig with ⟨C, hC⟩
  rcases Metric.eventually_nhds_iff.mp hC with ⟨r, hr, hball⟩
  let C₁ : ℝ := |C| + 1
  have hC₁ : 0 < C₁ := by positivity
  let δ : ℝ := min (A / 2) (min (r / 2) (μc / (4 * C₁)))
  have hδ_pos : 0 < δ := lt_min (half_pos hA) (lt_min (half_pos hr) (div_pos hμc (by positivity)))
  have hδ_lt_A : δ < A := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hA)
  have hδ_lt_r : δ < r :=
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hr)
  have hδ_le_μc : δ ≤ μc / (4 * C₁) := (min_le_right _ _).trans (min_le_right _ _)
  let M₀ : ℝ := Real.sqrt (κ / 2) * (C₁ / (Real.sqrt (μc / 4) * (μc / 2)))
  have hg_bound : ∀ t ∈ Ioo 0 δ, |g t| ≤ M₀ := fun t ht ↦ by
    have hbt := hball (by rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact lt_trans ht.2 hδ_lt_r)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_of_pos ht.1] at hbt
    have hdiff : |q t - μc / 2 * t ^ 2| ≤ C₁ * t ^ 3 :=
      hbt.trans (mul_le_mul_of_nonneg_right ((le_abs_self C).trans (by linarith))
        (pow_nonneg ht.1.le 3))
    have hCt : C₁ * t ≤ μc / 4 := by
      have hmul := mul_le_mul_of_nonneg_left (ht.2.le.trans hδ_le_μc) hC₁.le
      have hcancel : C₁ * (μc / (4 * C₁)) = μc / 4 := by field_simp [hC₁.ne']
      linarith
    have hq_lb : μc / 4 * t ^ 2 ≤ q t := by
      have h1 : -(C₁ * t ^ 3) ≤ q t - μc / 2 * t ^ 2 := (abs_le.mp hdiff).1
      have h2 : C₁ * t ^ 3 ≤ μc / 4 * t ^ 2 := by
        calc C₁ * t ^ 3 = (C₁ * t) * t ^ 2 := by ring
          _ ≤ (μc / 4) * t ^ 2 := mul_le_mul_of_nonneg_right hCt (sq_nonneg t)
      linarith
    exact inv_sqrt_q_sub_inv_le hμc hC₁ ht.1 (hq_pos t ⟨ht.1, lt_trans ht.2 hδ_lt_A⟩) hdiff hq_lb
  have hg_cont_Ioo : ContinuousOn g (Ioo 0 A) :=
    (continuousOn_const.mul ((hq_cont.mono Ioo_subset_Icc_self).sqrt.inv₀ fun t ht ↦
      (Real.sqrt_pos.mpr (hq_pos t ht)).ne')).sub
      ((continuousOn_const.mul continuousOn_id).inv₀ fun t ht ↦ (mul_pos hlam ht.1).ne')
  have hg_int_0δ : IntervalIntegrable g volume 0 δ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hδ_pos.le]
    have hmeas : AEStronglyMeasurable g (volume.restrict (Ioc 0 δ)) := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact (hg_cont_Ioo.mono (Ioo_subset_Ioo_right hδ_lt_A.le)).aestronglyMeasurable
        measurableSet_Ioo
    refine (integrableOn_const (C := M₀) (hs := measure_Ioc_lt_top.ne)).mono' hmeas ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    have hneδ : ∀ᵐ t ∂volume, t ≠ δ := by rw [ae_iff]; simp [measure_singleton]
    filter_upwards [hneδ] with t ht_ne ht_Ioc
    rw [Real.norm_eq_abs]
    exact hg_bound t ⟨ht_Ioc.1, lt_of_le_of_ne ht_Ioc.2 ht_ne⟩
  have hg_int_δA : IntervalIntegrable g volume δ A := by
    refine ((integrableOn_inv_sqrt_q hq_cont hq_diffA hq_pos hq_A hq'_A δ
      ⟨hδ_pos, hδ_lt_A⟩).const_mul (Real.sqrt (κ / 2))).sub (ContinuousOn.intervalIntegrable ?_)
    rw [uIcc_of_le hδ_lt_A.le]
    exact (continuousOn_const.mul continuousOn_id).inv₀ fun t ht ↦
      (mul_pos hlam (lt_of_lt_of_le hδ_pos ht.1)).ne'
  have hg_int_0A : IntervalIntegrable g volume 0 A := hg_int_0δ.trans hg_int_δA
  refine ⟨(1 / lam) * Real.log A + ∫ t in (0 : ℝ)..A, g t, ?_⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨M₀, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hδ_pos] with s hs
  have hs_lt_A : s < A := lt_trans hs.2 hδ_lt_A
  have hg_int_0s : IntervalIntegrable g volume 0 s :=
    hg_int_0δ.mono_set (uIcc_subset_uIcc_left
      (by rw [uIcc_of_le hδ_pos.le]; exact ⟨hs.1.le, hs.2.le⟩))
  have hg_int_sA : IntervalIntegrable g volume s A :=
    hg_int_0A.mono_set (uIcc_subset_uIcc_right
      (by rw [uIcc_of_le hA.le]; exact ⟨hs.1.le, hs_lt_A.le⟩))
  have hlog_int : IntervalIntegrable (fun t ↦ (lam * t)⁻¹) volume s A := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hs_lt_A.le]
    exact (continuousOn_const.mul continuousOn_id).inv₀ fun t ht ↦
      (mul_pos hlam (lt_of_lt_of_le hs.1 ht.1)).ne'
  have hlog_val : ∫ t in s..A, (lam * t)⁻¹ = (1 / lam) * Real.log A - (1 / lam) * Real.log s := by
    have hfun : (fun t : ℝ ↦ (lam * t)⁻¹) = fun t ↦ lam⁻¹ * t⁻¹ := funext fun t ↦ mul_inv lam t
    rw [hfun, intervalIntegral.integral_const_mul, integral_inv_of_pos hs.1 hA,
      Real.log_div hA.ne' hs.1.ne', one_div]
    ring
  have hZ_split : quadratureZ κ q A s = (∫ t in s..A, g t) + ∫ t in s..A, (lam * t)⁻¹ := by
    rw [quadratureZ_def, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hg_int_sA hlog_int]
    exact intervalIntegral.integral_congr fun t _ ↦ by dsimp only [g]; ring
  have hsplit_g := intervalIntegral.integral_add_adjacent_intervals hg_int_0s hg_int_sA
  have herr_eq : quadratureZ κ q A s -
      (-(1 / lam) * Real.log s + ((1 / lam) * Real.log A + ∫ t in (0 : ℝ)..A, g t)) =
      -(∫ t in (0 : ℝ)..s, g t) := by rw [hZ_split, hlog_val]; linarith
  rw [herr_eq, Real.norm_eq_abs, abs_neg, Real.norm_eq_abs]
  have hnorm_le : ‖∫ t in (0 : ℝ)..s, g t‖ ≤ M₀ * |s - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const_ae ?_
    have hnes : ∀ᵐ t ∂volume, t ≠ s := by rw [ae_iff]; simp [measure_singleton]
    filter_upwards [hnes] with t ht_ne ht_uIoc
    rw [uIoc_of_le hs.1.le] at ht_uIoc
    rw [Real.norm_eq_abs]
    exact hg_bound t ⟨ht_uIoc.1, lt_trans (lt_of_le_of_ne ht_uIoc.2 ht_ne) hs.2⟩
  simpa only [Real.norm_eq_abs, sub_zero] using hnorm_le

/-- Centered stretch profile `f(z) = \eta^{-1}(\varepsilon(z))` associated with the centered
homoclinic strain profile. -/
noncomputable def centeredStretchProfile (S : NormalizedStrain) (U : ℝ → ℝ)
    (ρ₀ c κ σ A z : ℝ) : ℝ :=
  S.inv (centeredStrainProfile σ κ (fun s ↦ effectivePotential S U ρ₀ c (σ * s)) A z)

lemma centeredStretchProfile_def (S : NormalizedStrain) (U : ℝ → ℝ)
    (ρ₀ c κ σ A z : ℝ) :
    centeredStretchProfile S U ρ₀ c κ σ A z =
      S.inv (centeredStrainProfile σ κ (fun s ↦ effectivePotential S U ρ₀ c (σ * s)) A z) := by
  rfl

/-- Even symmetry `f(-z) = f(z)` of the centered stretch profile. -/
lemma centeredStretchProfile_neg (S : NormalizedStrain) (U : ℝ → ℝ)
    (ρ₀ c κ σ A z : ℝ) :
    centeredStretchProfile S U ρ₀ c κ σ A (-z) =
      centeredStretchProfile S U ρ₀ c κ σ A z := by
  rw [centeredStretchProfile_def, centeredStretchProfile_def, centeredStrainProfile_neg]

/-- Centered displacement profile reconstructed from the stretch profile with left asymptotic
value `u_0`: `\mathcal{U}(z) = u_0 + \int_{-\infty}^z (f(y) - 1)\,dy`. -/
noncomputable def centeredDisplacementProfile (S : NormalizedStrain) (U : ℝ → ℝ)
    (ρ₀ c κ σ A u₀ z : ℝ) : ℝ :=
  u₀ + ∫ y in Iic z, (centeredStretchProfile S U ρ₀ c κ σ A y - 1)

lemma centeredDisplacementProfile_def (S : NormalizedStrain) (U : ℝ → ℝ)
    (ρ₀ c κ σ A u₀ z : ℝ) :
    centeredDisplacementProfile S U ρ₀ c κ σ A u₀ z =
      u₀ + ∫ y in Iic z, (centeredStretchProfile S U ρ₀ c κ σ A y - 1) := by
  rfl

section TurningPointWave

variable (S : NormalizedStrain) {U : ℝ → ℝ} {ρ₀ c μ κ σ A : ℝ}
  (hκ : 0 < κ) (hμc : 0 < μ - ρ₀ * c ^ 2)
  (hU_cd : ContDiffOn ℝ (⊤ : ℕ∞) U S.range)
  (hU0 : U 0 = 0) (hU'0 : deriv U 0 = 0) (hU''0 : iteratedDeriv 2 U 0 = μ)
  (hσ : σ = 1 ∨ σ = -1) (hA : 0 < A) (hseg : uIcc 0 (σ * A) ⊆ S.range)
  (hq_pos : ∀ s ∈ Ioo 0 A, 0 < effectivePotential S U ρ₀ c (σ * s))
  (hq_A : effectivePotential S U ρ₀ c (σ * A) = 0)
  (hq'_A : deriv (fun s ↦ effectivePotential S U ρ₀ c (σ * s)) A < 0)

include hκ hμc hU_cd hU0 hU'0 hU''0 hσ hA hseg hq_pos hq_A hq'_A

private lemma centeredStrainProfile_mem_range :
    ∀ z, centeredStrainProfile σ κ (fun s ↦ effectivePotential S U ρ₀ c (σ * s)) A z ∈ S.range := by
  have hσ_sq : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨-, -, -, hε_bounds, -, -, -, -, -⟩ :=
    centeredStrainProfile_spec S hκ hμc hU_cd hU0 hU'0 hU''0 hσ hA hseg hq_pos hq_A hq'_A
  intro z
  have h1 : σ * (σ * centeredStrainProfile σ κ (fun s ↦ effectivePotential S U ρ₀ c (σ * s)) A z) =
      centeredStrainProfile σ κ (fun s ↦ effectivePotential S U ρ₀ c (σ * s)) A z := by
    rw [← mul_assoc, hσ_sq, one_mul]
  rw [← h1]
  exact strain_mem_range_of_uIcc S hσ hA hseg ⟨(hε_bounds z).1.le, (hε_bounds z).2⟩

/-- Smoothness, admissibility, positivity, inversion, and strict signed increment of the centered
stretch profile `f = \eta^{-1} \circ \varepsilon`. -/
theorem centeredStretchProfile_spec :
    let q : ℝ → ℝ := fun s ↦ effectivePotential S U ρ₀ c (σ * s)
    let ε : ℝ → ℝ := centeredStrainProfile σ κ q A
    let f : ℝ → ℝ := centeredStretchProfile S U ρ₀ c κ σ A
    ContDiff ℝ (⊤ : ℕ∞) f ∧
    (∀ z, f z ∈ S.J) ∧
    (∀ z, 0 < f z) ∧
    (∀ z, S.η (f z) = ε z) ∧
    (∀ z, 0 < σ * (f z - 1)) := by
  intro q ε f
  obtain ⟨hε_cd, -, -, hε_bounds, -, -, -, -, -⟩ :=
    centeredStrainProfile_spec S hκ hμc hU_cd hU0 hU'0 hU''0 hσ hA hseg hq_pos hq_A hq'_A
  have hε_mem : ∀ z, ε z ∈ S.range :=
    centeredStrainProfile_mem_range S hκ hμc hU_cd hU0 hU'0 hU''0 hσ hA hseg hq_pos hq_A hq'_A
  have hf_eq : f = fun z ↦ S.inv (ε z) := funext (centeredStretchProfile_def S U ρ₀ c κ σ A)
  have hf_cd : ContDiff ℝ (⊤ : ℕ∞) f := by
    rw [hf_eq]; exact S.contDiffOn_inv.comp_contDiff hε_cd hε_mem
  have hfJ : ∀ z, f z ∈ S.J := fun z ↦ by
    dsimp only [f]; rw [centeredStretchProfile_def]; exact S.inv_mem_J (hε_mem z)
  have hηf : ∀ z, S.η (f z) = ε z := fun z ↦ by
    dsimp only [f]; rw [centeredStretchProfile_def]; exact S.apply_inv (hε_mem z)
  have hf_sign : ∀ z, 0 < σ * (f z - 1) := fun z ↦ by
    have hb := (hε_bounds z).1
    dsimp only [f]; rw [centeredStretchProfile_def]
    rcases hσ with rfl | rfl
    · rw [one_mul] at hb ⊢
      have hlt := S.inv_strictMonoOn S.zero_mem_range (hε_mem z) hb
      rw [S.inv_zero] at hlt; linarith
    · rw [neg_one_mul] at hb ⊢
      have hlt := S.inv_strictMonoOn (hε_mem z) S.zero_mem_range (by linarith)
      rw [S.inv_zero] at hlt; linarith
  exact ⟨hf_cd, hfJ, fun z ↦ S.pos_of_mem_J (hfJ z), hηf, hf_sign⟩

/-- Right-tail exponential expansion of the centered half-profile `s(z)` obtained by inverting
the logarithmic quadrature expansion. -/
private lemma centeredHalfProfile_exp_tail :
    let q : ℝ → ℝ := fun s ↦ effectivePotential S U ρ₀ c (σ * s)
    let s : ℝ → ℝ := centeredHalfProfile κ q A
    let lam : ℝ := Real.sqrt ((μ - ρ₀ * c ^ 2) / κ)
    ∃ C > 0, (fun z ↦ s z - C * Real.exp (-lam * |z|)) =O[cocompact ℝ]
      (fun z ↦ Real.exp (-2 * lam * |z|)) := by
  intro q s lam
  have hlam : 0 < lam := Real.sqrt_pos.mpr (div_pos hμc hκ)
  let V : Set ℝ := (fun u : ℝ ↦ σ * u) ⁻¹' S.range
  have hV_open : IsOpen V := S.isOpen_range.preimage (continuous_const.mul continuous_id)
  have hIcc_V : Icc 0 A ⊆ V := fun u hu ↦ strain_mem_range_of_uIcc S hσ hA hseg hu
  have hq_cd : ContDiffOn ℝ (⊤ : ℕ∞) q V :=
    (contDiffOn_effectivePotential S ρ₀ c hU_cd).comp (contDiffOn_const.mul contDiffOn_id)
      fun _ hu ↦ hu
  obtain ⟨hq0, hq'0, hq''0, -⟩ :=
    effectivePotential_taylor S (ρ₀ := ρ₀) (c := c) hU_cd hU0 hU'0 hU''0 hσ
  have hq_cont : ContinuousOn q (Icc 0 A) := hq_cd.continuousOn.mono hIcc_V
  have hq_cd0 : ContDiffAt ℝ (3 : ℕ) q 0 :=
    (hq_cd.contDiffAt (hV_open.mem_nhds (hIcc_V ⟨le_rfl, hA.le⟩))).of_le
      (WithTop.coe_le_coe.mpr le_top)
  have hq_diffA : DifferentiableAt ℝ q A :=
    (hq_cd.contDiffAt (hV_open.mem_nhds (hIcc_V ⟨hA.le, le_rfl⟩))).differentiableAt (by simp)
  obtain ⟨B, hZ_log⟩ :=
    quadratureZ_log_expansion hκ hμc hA hq_cont hq_cd0 hq_diffA hq0 hq'0 hq''0 hq_pos hq_A hq'_A
  obtain ⟨-, hs_even, -, hs_bounds, -, -, -, hs_quad, hs_tend⟩ :=
    centeredHalfProfile_spec hκ hμc hA hV_open hIcc_V hq_cd hq0 hq'0 hq''0 hq_pos hq_A hq'_A
  let C : ℝ := Real.exp (lam * B)
  have hC_pos : 0 < C := Real.exp_pos _
  have hs_tend_gt : Tendsto s atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within s
      (hs_tend.mono_left atTop_le_cocompact) (Eventually.of_forall fun z ↦ (hs_bounds z).1)
  let r : ℝ → ℝ := fun z ↦ z - (-(1 / lam) * Real.log (s z) + B)
  have hr_bigO_s : r =O[atTop] s := by
    refine (hZ_log.comp_tendsto hs_tend_gt).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
    dsimp only [Function.comp_apply, r, lam]; rw [hs_quad z hz]
  have hr_tend : Tendsto r atTop (𝓝 0) :=
    hr_bigO_s.trans_tendsto (hs_tend.mono_left atTop_le_cocompact)
  have hs_formula : ∀ z, s z = C * Real.exp (-lam * z) * Real.exp (lam * r z) := fun z ↦ by
    have hlog : Real.log (s z) = lam * B + -lam * z + lam * r z := by
      dsimp only [r]; field_simp [hlam.ne']; ring
    calc s z = Real.exp (Real.log (s z)) := (Real.exp_log (hs_bounds z).1).symm
      _ = Real.exp (lam * B + -lam * z + lam * r z) := by rw [hlog]
      _ = C * Real.exp (-lam * z) * Real.exp (lam * r z) := by rw [Real.exp_add, Real.exp_add]
  have hexp_r_tend : Tendsto (fun z ↦ Real.exp (lam * r z)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun z ↦ lam * r z) atTop (𝓝 0) := by
      simpa only [mul_zero] using hr_tend.const_mul lam
    simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp h1
  have hs_bigO_exp_top : s =O[atTop] (fun z ↦ Real.exp (-lam * z)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨2 * C, ?_⟩
    filter_upwards [hexp_r_tend.eventually (Ioo_mem_nhds zero_lt_one one_lt_two)] with z hz
    rw [hs_formula z, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      abs_of_pos (mul_pos (mul_pos hC_pos (Real.exp_pos _)) (Real.exp_pos _))]
    nlinarith [hz.2.le, mul_pos hC_pos (Real.exp_pos (-lam * z))]
  have hexp_sub_one : (fun x : ℝ ↦ Real.exp x - 1) =O[𝓝 0] (fun x : ℝ ↦ x) :=
    (isBigO_taylor_sub_of_contDiffAt (n := 0) (Real.contDiff_exp.contDiffAt (x := 0))).congr'
      (Eventually.of_forall fun x ↦ by simp) (Eventually.of_forall fun x ↦ by simp)
  have hexp_r_sub : (fun z ↦ Real.exp (lam * r z) - 1) =O[atTop]
      (fun z ↦ Real.exp (-lam * z)) := by
    have hlam_r : Tendsto (fun z ↦ lam * r z) atTop (𝓝 0) := by
      simpa only [mul_zero] using hr_tend.const_mul lam
    exact (hexp_sub_one.comp_tendsto hlam_r).trans
      ((hr_bigO_s.trans hs_bigO_exp_top).const_mul_left lam)
  have htop : (fun z ↦ s z - C * Real.exp (-lam * |z|)) =O[atTop]
      (fun z ↦ Real.exp (-2 * lam * |z|)) := by
    have hprod := ((isBigO_refl (fun z : ℝ ↦ Real.exp (-lam * z)) atTop).const_mul_left C).mul
      hexp_r_sub
    refine hprod.congr' ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with z hz
      rw [abs_of_nonneg hz, hs_formula z]; ring
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with z hz
      rw [abs_of_nonneg hz, ← Real.exp_add]; congr 1; ring
  exact ⟨C, hC_pos, isBigO_even_cocompact
    (fun z ↦ by dsimp only [s]; rw [hs_even, abs_neg]) (fun z ↦ by rw [abs_neg]) htop⟩

/-- Exact exponential tail asymptotics and solitary-wave limits for the centered strain and stretch
profiles: with `\lambda = \sqrt{(\mu - \rho_0 c^2) / \kappa}`, there exists `C > 0` such that
`\varepsilon(z) = \sigma C e^{-\lambda |z|} + O(e^{-2\lambda |z|})`,
`f(z) - 1 = \sigma C e^{-\lambda |z|} + O(e^{-2\lambda |z|})`,
`\varepsilon'(z), f'(z) = O(e^{-\lambda |z|})`, and `f(z) \to 1`, `f'(z) \to 0`, `f''(z) \to 0`
as `|z| \to \infty`. -/
theorem centeredStrainProfile_exp_tails :
    let q : ℝ → ℝ := fun s ↦ effectivePotential S U ρ₀ c (σ * s)
    let ε : ℝ → ℝ := centeredStrainProfile σ κ q A
    let f : ℝ → ℝ := centeredStretchProfile S U ρ₀ c κ σ A
    let lam : ℝ := Real.sqrt ((μ - ρ₀ * c ^ 2) / κ)
    ∃ C > 0,
      (fun z ↦ ε z - σ * C * Real.exp (-lam * |z|))
        =O[cocompact ℝ] (fun z ↦ Real.exp (-2 * lam * |z|)) ∧
      (fun z ↦ f z - 1 - σ * C * Real.exp (-lam * |z|))
        =O[cocompact ℝ] (fun z ↦ Real.exp (-2 * lam * |z|)) ∧
      (fun z ↦ deriv ε z) =O[cocompact ℝ] (fun z ↦ Real.exp (-lam * |z|)) ∧
      (fun z ↦ deriv f z) =O[cocompact ℝ] (fun z ↦ Real.exp (-lam * |z|)) ∧
      Tendsto f (cocompact ℝ) (𝓝 1) ∧
      Tendsto (deriv f) (cocompact ℝ) (𝓝 0) ∧
      Tendsto (iteratedDeriv 2 f) (cocompact ℝ) (𝓝 0) := by
  intro q ε f lam
  have hlam : 0 < lam := Real.sqrt_pos.mpr (div_pos hμc hκ)
  let s : ℝ → ℝ := centeredHalfProfile κ q A
  obtain ⟨C, hC_pos, hs_tail⟩ :=
    centeredHalfProfile_exp_tail S hκ hμc hU_cd hU0 hU'0 hU''0 hσ hA hseg hq_pos hq_A hq'_A
  obtain ⟨-, -, -, hq_taylor⟩ :=
    effectivePotential_taylor S (ρ₀ := ρ₀) (c := c) hU_cd hU0 hU'0 hU''0 hσ
  obtain ⟨hε_cd, -, -, -, -, hε_fi, hε_ode, -, hε_tend⟩ :=
    centeredStrainProfile_spec S hκ hμc hU_cd hU0 hU'0 hU''0 hσ hA hseg hq_pos hq_A hq'_A
  have hε_mem : ∀ z, ε z ∈ S.range :=
    centeredStrainProfile_mem_range S hκ hμc hU_cd hU0 hU'0 hU''0 hσ hA hseg hq_pos hq_A hq'_A
  have hε_tail : (fun z ↦ ε z - σ * C * Real.exp (-lam * |z|)) =O[cocompact ℝ]
      (fun z ↦ Real.exp (-2 * lam * |z|)) :=
    (hs_tail.const_mul_left σ).congr'
      (Eventually.of_forall fun z ↦ by dsimp only [ε, s]; rw [centeredStrainProfile_def]; ring)
      (Eventually.of_forall fun _ ↦ rfl)
  have hs_bigO : s =O[cocompact ℝ] (fun z ↦ Real.exp (-lam * |z|)) :=
    isBigO_of_sub_exp_two hlam hs_tail
  have hε_bigO : ε =O[cocompact ℝ] (fun z ↦ Real.exp (-lam * |z|)) :=
    isBigO_of_sub_exp_two hlam hε_tail
  have hε_sq_bigO : (fun z ↦ (ε z) ^ 2) =O[cocompact ℝ] (fun z ↦ Real.exp (-2 * lam * |z|)) :=
    (hε_bigO.pow 2).congr' (Eventually.of_forall fun _ ↦ rfl)
      (Eventually.of_forall fun z ↦ exp_neg_mul_abs_sq lam z)
  have hinv_taylor : (fun u : ℝ ↦ S.inv u - 1 - u) =O[𝓝 0] (fun u : ℝ ↦ u ^ 2) := by
    have hcd2 : ContDiffAt ℝ (2 : ℕ) S.inv 0 :=
      (S.contDiffOn_inv.contDiffAt (S.isOpen_range.mem_nhds S.zero_mem_range)).of_le
        (WithTop.coe_le_coe.mpr le_top)
    refine (isBigO_taylor_sub_of_contDiffAt (n := 1) hcd2).congr'
      (Eventually.of_forall fun u ↦ ?_) (Eventually.of_forall fun u ↦ by simp)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      iteratedDeriv_zero, iteratedDeriv_one, S.inv_zero, S.deriv_inv_zero, Nat.factorial,
      Nat.cast_one]
    ring
  have hf_tail : (fun z ↦ f z - 1 - σ * C * Real.exp (-lam * |z|)) =O[cocompact ℝ]
      (fun z ↦ Real.exp (-2 * lam * |z|)) := by
    have hcomp : (fun z ↦ f z - 1 - ε z) =O[cocompact ℝ] (fun z ↦ (ε z) ^ 2) :=
      (hinv_taylor.comp_tendsto hε_tend).congr'
        (Eventually.of_forall fun z ↦ by dsimp only [f, ε]; rw [centeredStretchProfile_def]; rfl)
        (Eventually.of_forall fun _ ↦ rfl)
    exact ((hcomp.trans hε_sq_bigO).add hε_tail).congr'
      (Eventually.of_forall fun z ↦ by ring) (Eventually.of_forall fun _ ↦ rfl)
  have hq_bigO_sq : q =O[𝓝 0] (fun u : ℝ ↦ u ^ 2) := by
    have hcube : (fun u : ℝ ↦ u ^ 3) =O[𝓝 0] (fun u : ℝ ↦ u ^ 2) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨1, ?_⟩
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with u hu
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hu
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow, one_mul, pow_succ]
      exact mul_le_of_le_one_right (sq_nonneg |u|) hu.le
    refine ((hq_taylor.trans hcube).add
      ((isBigO_refl (fun u : ℝ ↦ u ^ 2) (𝓝 0)).const_mul_left ((μ - ρ₀ * c ^ 2) / 2))).congr'
      (Eventually.of_forall fun u ↦ by dsimp only [q]; ring) (Eventually.of_forall fun _ ↦ rfl)
  have hε'_bigO : (fun z ↦ deriv ε z) =O[cocompact ℝ] (fun z ↦ Real.exp (-lam * |z|)) := by
    have hs_tend : Tendsto s (cocompact ℝ) (𝓝 0) :=
      hs_bigO.trans_tendsto (tendsto_exp_neg_mul_abs_zero hlam)
    have hqs : (fun z ↦ q (s z)) =O[cocompact ℝ] (fun z ↦ Real.exp (-2 * lam * |z|)) :=
      (hq_bigO_sq.comp_tendsto hs_tend).trans ((hs_bigO.pow 2).congr'
        (Eventually.of_forall fun _ ↦ rfl) (Eventually.of_forall fun z ↦ exp_neg_mul_abs_sq lam z))
    rcases Asymptotics.isBigO_iff.mp hqs with ⟨M, hM⟩
    rw [Asymptotics.isBigO_iff]
    refine ⟨Real.sqrt (2 * |M| / κ), ?_⟩
    filter_upwards [hM] with z hz
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hz ⊢
    have hfi_eq : (deriv ε z) ^ 2 = 2 / κ * q (s z) := by
      have h1 := hε_fi z
      have hq_eq : effectivePotential S U ρ₀ c (ε z) = q (s z) := by
        dsimp only [q, ε, s]; rw [centeredStrainProfile_def]
      rw [hq_eq] at h1; field_simp [hκ.ne']; linarith
    have hq_le : q (s z) ≤ |M| * Real.exp (-2 * lam * |z|) :=
      (le_abs_self _).trans (hz.trans (mul_le_mul_of_nonneg_right (le_abs_self M)
        (Real.exp_pos _).le))
    have hsq_le : (deriv ε z) ^ 2 ≤ (2 * |M| / κ) * Real.exp (-2 * lam * |z|) := by
      rw [hfi_eq]
      have hmul := mul_le_mul_of_nonneg_left hq_le (div_nonneg two_pos.le hκ.le)
      have hrew : 2 / κ * (|M| * Real.exp (-2 * lam * |z|)) =
          2 * |M| / κ * Real.exp (-2 * lam * |z|) := by ring
      linarith
    have hrt := Real.sqrt_le_sqrt hsq_le
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (by positivity)] at hrt
    have hexp_rt : Real.sqrt (Real.exp (-2 * lam * |z|)) = Real.exp (-lam * |z|) := by
      rw [← Real.exp_half]; congr 1; ring
    rwa [hexp_rt] at hrt
  have hf_deriv_eq : ∀ z, deriv f z = deriv S.inv (ε z) * deriv ε z := fun z ↦ by
    dsimp only [f]; rw [funext (centeredStretchProfile_def S U ρ₀ c κ σ A)]
    have hd1 : HasDerivAt S.inv (deriv S.inv (ε z)) (ε z) := by
      rw [S.deriv_inv (hε_mem z)]; exact S.hasDerivAt_inv (hε_mem z)
    exact (hd1.comp z (hε_cd.differentiable (by simp) z).hasDerivAt).deriv
  have hinv'_tend : Tendsto (fun z ↦ deriv S.inv (ε z)) (cocompact ℝ) (𝓝 1) := by
    have hc : ContinuousAt (deriv S.inv) 0 :=
      (S.contDiffOn_inv.deriv_of_isOpen S.isOpen_range (m := (⊤ : ℕ∞))
        (by simp)).continuousOn.continuousAt (S.isOpen_range.mem_nhds S.zero_mem_range)
    simpa only [Function.comp_def, S.deriv_inv_zero] using hc.tendsto.comp hε_tend
  have hf'_bigO : (fun z ↦ deriv f z) =O[cocompact ℝ] (fun z ↦ Real.exp (-lam * |z|)) := by
    have hbdd : (fun z ↦ deriv S.inv (ε z)) =O[cocompact ℝ] (fun _ : ℝ ↦ (1 : ℝ)) := by
      rw [Asymptotics.isBigO_iff]; refine ⟨2, ?_⟩
      filter_upwards [hinv'_tend.eventually (Ioo_mem_nhds zero_lt_one one_lt_two)] with z hz
      rw [Real.norm_eq_abs, abs_of_pos hz.1, norm_one, mul_one]; exact hz.2.le
    exact (hbdd.mul hε'_bigO).congr' (Eventually.of_forall fun z ↦ (hf_deriv_eq z).symm)
      (Eventually.of_forall fun z ↦ one_mul _)
  have hf_tend : Tendsto f (cocompact ℝ) (𝓝 1) := by
    have hc := S.continuousOn_inv.continuousAt (S.isOpen_range.mem_nhds S.zero_mem_range)
    exact (by simpa only [Function.comp_def, S.inv_zero] using hc.tendsto.comp hε_tend :
      Tendsto (fun z ↦ S.inv (ε z)) (cocompact ℝ) (𝓝 1)).congr fun z ↦
        (centeredStretchProfile_def S U ρ₀ c κ σ A z).symm
  have hexp_tend0 := tendsto_exp_neg_mul_abs_zero hlam
  have hε'_tend0 : Tendsto (deriv ε) (cocompact ℝ) (𝓝 0) := hε'_bigO.trans_tendsto hexp_tend0
  have hf'_tend0 : Tendsto (deriv f) (cocompact ℝ) (𝓝 0) := hf'_bigO.trans_tendsto hexp_tend0
  have hε''_tend0 : Tendsto (iteratedDeriv 2 ε) (cocompact ℝ) (𝓝 0) := by
    have hQ'_cont : ContinuousAt (deriv (effectivePotential S U ρ₀ c)) 0 :=
      ((contDiffOn_effectivePotential S ρ₀ c hU_cd).deriv_of_isOpen S.isOpen_range
        (m := (⊤ : ℕ∞)) (by simp)).continuousOn.continuousAt
        (S.isOpen_range.mem_nhds S.zero_mem_range)
    have hU_diff0 : DifferentiableAt ℝ U 0 :=
      (hU_cd.contDiffAt (S.isOpen_range.mem_nhds S.zero_mem_range)).differentiableAt (by simp)
    have hQ'0 := effectivePotential_deriv_zero S ρ₀ c hU_diff0 hU'0
    have ht : Tendsto (fun z ↦ deriv (effectivePotential S U ρ₀ c) (ε z) / κ)
        (cocompact ℝ) (𝓝 0) := by
      simpa only [Function.comp_def, hQ'0, zero_div] using
        (hQ'_cont.tendsto.comp hε_tend).div_const κ
    exact ht.congr fun z ↦ by have ho := hε_ode z; field_simp [hκ.ne']; linarith
  have hf''_tend0 : Tendsto (iteratedDeriv 2 f) (cocompact ℝ) (𝓝 0) := by
    have hf_eq : f = fun z ↦ S.inv (ε z) := funext (centeredStretchProfile_def S U ρ₀ c κ σ A)
    rw [hf_eq]
    exact tendsto_iteratedDeriv_two_comp_zero S.isOpen_range S.zero_mem_range S.contDiffOn_inv
      (hε_cd.of_le (WithTop.coe_le_coe.mpr le_top)) hε_mem hε_tend hε'_tend0 hε''_tend0
  exact ⟨C, hC_pos, hε_tail, hf_tail, hε'_bigO, hf'_bigO, hf_tend, hf'_tend0, hf''_tend0⟩

/-! ### Appendix A Part 2: Displacement Reconstruction, PDE, Bijection, Offset, and Energy -/

/-- The stretch increment `f(y) - 1` of the centered solitary-wave profile is globally Lebesgue
integrable on `\mathbb{R}`. -/
theorem centeredStretchProfile_sub_one_integrable :
    Integrable (fun y ↦ centeredStretchProfile S U ρ₀ c κ σ A y - 1) volume := by
  let lam : ℝ := Real.sqrt ((μ - ρ₀ * c ^ 2) / κ)
  have hlam : 0 < lam := Real.sqrt_pos.mpr (div_pos hμc hκ)
  obtain ⟨hf_cd, -, -, -, -⟩ :=
    centeredStretchProfile_spec S hκ hμc hU_cd hU0 hU'0 hU''0 hσ hA hseg hq_pos hq_A hq'_A
  obtain ⟨C, -, -, hf_tail, -, -, -, -, -⟩ :=
    centeredStrainProfile_exp_tails S hκ hμc hU_cd hU0 hU'0 hU''0 hσ hA hseg hq_pos hq_A hq'_A
  exact integrable_of_continuous_of_isBigO_exp_neg_abs hlam
    (hf_cd.continuous.sub continuous_const) (isBigO_of_sub_exp_two hlam hf_tail)

/-- Derivative and smoothness of the centered displacement profile: `\mathcal{U}'(z) = f(z) - 1`,
`1 + \mathcal{U}'(z) = f(z)`, and `\mathcal{U} \in C^\infty(\mathbb{R})`. -/
theorem centeredDisplacementProfile_hasDerivAt (u₀ : ℝ) :
    let f : ℝ → ℝ := centeredStretchProfile S U ρ₀ c κ σ A
    let disp : ℝ → ℝ := centeredDisplacementProfile S U ρ₀ c κ σ A u₀
    (∀ z, HasDerivAt disp (f z - 1) z) ∧
    (∀ z, 1 + deriv disp z = f z) ∧
    ContDiff ℝ (⊤ : ℕ∞) disp := by
  intro f disp
  obtain ⟨hf_cd, -, -, -, -⟩ :=
    centeredStretchProfile_spec S hκ hμc hU_cd hU0 hU'0 hU''0 hσ hA hseg hq_pos hq_A hq'_A
  have hg_int : Integrable (fun y ↦ f y - 1) volume :=
    centeredStretchProfile_sub_one_integrable S hκ hμc hU_cd hU0 hU'0 hU''0 hσ hA hseg
      hq_pos hq_A hq'_A
  have hdisp_shift : ∀ z x, disp x = disp z + ∫ y in z..x, (f y - 1) := by
    intro z x
    dsimp only [disp]
    rw [centeredDisplacementProfile_def, centeredDisplacementProfile_def]
    rcases le_total z x with hzx | hxz
    · rw [(Iic_union_Ioc_eq_Iic hzx).symm, setIntegral_union (Iic_disjoint_Ioc le_rfl)
        measurableSet_Ioc hg_int.integrableOn hg_int.integrableOn,
        intervalIntegral.integral_of_le hzx]
      ring
    · have h1 : ∫ y in Iic z, (f y - 1) =
          (∫ y in Iic x, (f y - 1)) + ∫ y in x..z, (f y - 1) := by
        rw [(Iic_union_Ioc_eq_Iic hxz).symm, setIntegral_union (Iic_disjoint_Ioc le_rfl)
          measurableSet_Ioc hg_int.integrableOn hg_int.integrableOn,
          intervalIntegral.integral_of_le hxz]
      rw [intervalIntegral.integral_symm x z]; linarith
  have hderiv : ∀ z, HasDerivAt disp (f z - 1) z := fun z ↦ by
    rw [funext (hdisp_shift z)]
    have hg_cont : Continuous (fun y ↦ f y - 1) := hf_cd.continuous.sub continuous_const
    exact (intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable z z)
      (hg_cont.stronglyMeasurableAtFilter volume (𝓝 z)) hg_cont.continuousAt).const_add (disp z)
  have hdisp_cd : ContDiff ℝ (⊤ : ℕ∞) disp := by
    rw [contDiff_infty]
    intro n
    cases n with
    | zero =>
      rw [Nat.cast_zero, contDiff_zero]
      exact continuous_iff_continuousAt.mpr fun z ↦ (hderiv z).continuousAt
    | succ n =>
      have hsucc : ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 := by simp
      rw [hsucc, contDiff_succ_iff_deriv]
      refine ⟨fun z ↦ (hderiv z).differentiableAt, by simp, ?_⟩
      have hdeq : deriv disp = fun z ↦ f z - 1 := funext fun z ↦ (hderiv z).deriv
      rw [hdeq]
      exact (hf_cd.of_le (WithTop.coe_le_coe.mpr le_top)).sub contDiff_const
  exact ⟨hderiv, fun z ↦ by rw [(hderiv z).deriv]; ring, hdisp_cd⟩

/-- The reconstructed centered displacement profile is a nonconstant classical traveling solitary
wave solving the unforced matched second-gradient dynamic PDE. -/
theorem centeredDisplacementProfile_solves_pde (u₀ : ℝ) :
    let disp : ℝ → ℝ := centeredDisplacementProfile S U ρ₀ c κ σ A u₀
    IsMatchedTravelingSolitaryWave S U ρ₀ c κ disp ∧
    ¬ ∃ C : ℝ, ∀ z, disp z = C := by
  intro disp
  let q : ℝ → ℝ := fun s ↦ effectivePotential S U ρ₀ c (σ * s)
  let ε : ℝ → ℝ := centeredStrainProfile σ κ q A
  let f : ℝ → ℝ := centeredStretchProfile S U ρ₀ c κ σ A
  obtain ⟨-, -, hε0, -, -, -, hε_ode, -, -⟩ :=
    centeredStrainProfile_spec S hκ hμc hU_cd hU0 hU'0 hU''0 hσ hA hseg hq_pos hq_A hq'_A
  obtain ⟨hf_cd, hfJ, -, hηf, -⟩ :=
    centeredStretchProfile_spec S hκ hμc hU_cd hU0 hU'0 hU''0 hσ hA hseg hq_pos hq_A hq'_A
  obtain ⟨_, -, -, -, -, -, hf_lim, hf'_lim, hf''_lim⟩ :=
    centeredStrainProfile_exp_tails S hκ hμc hU_cd hU0 hU'0 hU''0 hσ hA hseg hq_pos hq_A hq'_A
  obtain ⟨-, h1add, hdisp_cd⟩ :=
    centeredDisplacementProfile_hasDerivAt S hκ hμc hU_cd hU0 hU'0 hU''0 hσ hA hseg
      hq_pos hq_A hq'_A u₀
  have hε_mem : ∀ z, ε z ∈ S.range :=
    centeredStrainProfile_mem_range S hκ hμc hU_cd hU0 hU'0 hU''0 hσ hA hseg hq_pos hq_A hq'_A
  have htension : ∀ y,
      matchedPiolaForce κ S.η U f y - deriv (matchedPiolaDoubleForce κ S.η f) y =
        ρ₀ * c ^ 2 * (f y - 1) := fun y ↦ by
    have hf_cd2 : ContDiffAt ℝ (2 : ℕ) f y :=
      (hf_cd.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
    rw [matched_effective_tension S κ hf_cd2 (hfJ y)]
    have hηf_fun : (fun x ↦ S.η (f x)) = ε := funext hηf
    rw [hηf_fun, hηf y, hε_ode y]
    have hU_diff : DifferentiableAt ℝ U (ε y) :=
      (hU_cd.contDiffAt (S.isOpen_range.mem_nhds (hε_mem y))).differentiableAt (by simp)
    rw [deriv_effectivePotential_eq_div S ρ₀ c (hε_mem y) hU_diff]
    have hinv_ε : S.inv (ε y) = f y := by
      dsimp only [ε, f]; rw [← hηf y, S.inv_apply (hfJ y)]
    rw [hinv_ε]
    have hη'_ne : deriv S.η (f y) ≠ 0 := (S.deriv_pos (f y) (hfJ y)).ne'
    field_simp [hη'_ne]; ring
  refine ⟨?_, ?_⟩
  · rw [isMatchedTravelingSolitaryWave_iff_profile_ode]
    dsimp only
    have hf_eq_1add : (fun z ↦ 1 + deriv disp z) = f := funext h1add
    rw [hf_eq_1add]
    refine ⟨hdisp_cd.of_le (by simp : ((4 : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞)),
      fun z ↦ by rw [h1add z]; exact hfJ z, fun z ↦ ?_, hf_lim, hf'_lim, hf''_lim⟩
    rw [funext htension]
    have hd := ((hf_cd.differentiable (by simp) z).hasDerivAt.sub_const 1).const_mul (ρ₀ * c ^ 2)
    exact hd.deriv.symm
  · rintro ⟨C, hC⟩
    have hd0 : deriv disp 0 = 0 := by rw [funext hC, deriv_const]
    have hf0 : f 0 = 1 := by linarith [h1add 0]
    have hε0_zero : ε 0 = 0 := by
      calc ε 0 = S.η (f 0) := (hηf 0).symm
        _ = 0 := by rw [hf0, S.map_one]
    have hσ_ne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
    exact mul_ne_zero hσ_ne hA.ne' (hε0.symm.trans hε0_zero)

/-- Asymptotic displacement limits and strict signed displacement offset:
`\mathcal{U}(z) \to u_0` as `z \to -\infty`,
`\mathcal{U}(z) \to u_0 + \int_{\mathbb{R}} (f(y) - 1)\,dy` as `z \to +\infty`,
and `\sigma \int_{\mathbb{R}} (f(y) - 1)\,dy > 0`. -/
theorem centeredDisplacementProfile_limits_and_offset (u₀ : ℝ) :
    let f : ℝ → ℝ := centeredStretchProfile S U ρ₀ c κ σ A
    let disp : ℝ → ℝ := centeredDisplacementProfile S U ρ₀ c κ σ A u₀
    Tendsto disp atBot (𝓝 u₀) ∧
    Tendsto disp atTop (𝓝 (u₀ + ∫ y, (f y - 1))) ∧
    0 < σ * ∫ y, (f y - 1) := by
  intro f disp
  obtain ⟨-, -, -, -, hf_sign⟩ :=
    centeredStretchProfile_spec S hκ hμc hU_cd hU0 hU'0 hU''0 hσ hA hseg hq_pos hq_A hq'_A
  let g : ℝ → ℝ := fun y ↦ f y - 1
  have hg_int : Integrable g volume :=
    centeredStretchProfile_sub_one_integrable S hκ hμc hU_cd hU0 hU'0 hU''0 hσ hA hseg
      hq_pos hq_A hq'_A
  have hmeas_ind : ∀ z : ℝ, AEStronglyMeasurable ((Iic z).indicator g) volume := fun z ↦
    hg_int.aestronglyMeasurable.indicator measurableSet_Iic
  have hbound_ind : ∀ z : ℝ, ∀ᵐ y ∂volume, ‖(Iic z).indicator g y‖ ≤ ‖g y‖ := fun z ↦
    Eventually.of_forall fun y ↦ norm_indicator_le_norm_self g y
  have hbot_int : Tendsto (fun z ↦ ∫ y in Iic z, g y) atBot (𝓝 0) := by
    have ht := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (l := atBot) (f := fun _ ↦ (0 : ℝ)) (fun y ↦ ‖g y‖)
      (Eventually.of_forall hmeas_ind) (Eventually.of_forall hbound_ind) hg_int.norm
      (Eventually.of_forall fun y ↦ by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_lt_atBot y] with z hz
        exact (indicator_of_notMem (not_le.mpr hz) g).symm)
    simpa only [integral_indicator measurableSet_Iic, integral_zero] using ht
  have htop_int : Tendsto (fun z ↦ ∫ y in Iic z, g y) atTop (𝓝 (∫ y, g y)) := by
    have ht := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (l := atTop) (f := g) (fun y ↦ ‖g y‖)
      (Eventually.of_forall hmeas_ind) (Eventually.of_forall hbound_ind) hg_int.norm
      (Eventually.of_forall fun y ↦ by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop y] with z hz
        exact (indicator_of_mem hz g).symm)
    simpa only [integral_indicator measurableSet_Iic] using ht
  have hfun : disp = fun z ↦ u₀ + ∫ y in Iic z, g y :=
    funext (centeredDisplacementProfile_def S U ρ₀ c κ σ A u₀)
  refine ⟨by rw [hfun]; simpa only [add_zero] using tendsto_const_nhds.add hbot_int,
    by rw [hfun]; exact tendsto_const_nhds.add htop_int, ?_⟩
  rw [← integral_const_mul,
    integral_pos_iff_support_of_nonneg (fun y ↦ (hf_sign y).le) (hg_int.const_mul σ)]
  have hsupp : Function.support (fun y ↦ σ * g y) = univ := by
    ext y; simp only [Function.mem_support, mem_univ, iff_true]; exact (hf_sign y).ne'
  rw [hsupp, Real.volume_univ]
  exact ENNReal.zero_lt_top

/-- For every time `t \in \mathbb{R}`, the traveling placement map
`X \mapsto X + \mathcal{U}(X - ct)` is strictly increasing and bijective `\mathbb{R} \to \mathbb{R}`
(an orientation-preserving global bijection). -/
theorem centeredMotion_bijective (u₀ : ℝ) :
    let disp : ℝ → ℝ := centeredDisplacementProfile S U ρ₀ c κ σ A u₀
    ∀ t : ℝ, StrictMono (fun X ↦ X + disp (X - c * t)) ∧
      Function.Bijective (fun X ↦ X + disp (X - c * t)) := by
  intro disp t
  let f : ℝ → ℝ := centeredStretchProfile S U ρ₀ c κ σ A
  obtain ⟨-, -, hf_pos, -, -⟩ :=
    centeredStretchProfile_spec S hκ hμc hU_cd hU0 hU'0 hU''0 hσ hA hseg hq_pos hq_A hq'_A
  obtain ⟨hdisp_d, -, hdisp_cd⟩ :=
    centeredDisplacementProfile_hasDerivAt S hκ hμc hU_cd hU0 hU'0 hU''0 hσ hA hseg
      hq_pos hq_A hq'_A u₀
  obtain ⟨hbot, htop, -⟩ :=
    centeredDisplacementProfile_limits_and_offset S hκ hμc hU_cd hU0 hU'0 hU''0 hσ hA hseg
      hq_pos hq_A hq'_A u₀
  let χ : ℝ → ℝ := fun X ↦ X + disp (X - c * t)
  have hχ_deriv : ∀ X, HasDerivAt χ (f (X - c * t)) X := fun X ↦ by
    have hcomp : HasDerivAt (fun x ↦ disp (x - c * t)) (f (X - c * t) - 1) X := by
      simpa only [Function.comp_def, mul_one] using
        (hdisp_d (X - c * t)).comp X ((hasDerivAt_id' X).sub_const (c * t))
    have hadd := (hasDerivAt_id' X).fun_add hcomp
    have hval : 1 + (f (X - c * t) - 1) = f (X - c * t) := by ring
    rwa [hval] at hadd
  have hχ_cont : Continuous χ :=
    continuous_id.add (hdisp_cd.continuous.comp (continuous_id.sub continuous_const))
  have hχ_strict : StrictMono χ :=
    strictMono_of_deriv_pos fun X ↦ by rw [(hχ_deriv X).deriv]; exact hf_pos (X - c * t)
  have hχ_top : Tendsto χ atTop atTop := by
    have hshift : Tendsto (fun X : ℝ ↦ X - c * t) atTop atTop :=
      (tendsto_atTop_add_const_right atTop (-(c * t)) tendsto_id).congr fun X ↦ by
        simp only [id_eq]; ring
    set L := u₀ + ∫ y, (f y - 1)
    have hlb : ∀ᶠ X in atTop, X + (L - 1) ≤ χ X := by
      filter_upwards [(htop.comp hshift).eventually (Ioi_mem_nhds (by linarith : L - 1 < L))]
        with X hX
      dsimp only [χ, Function.comp_apply] at hX ⊢; linarith
    exact tendsto_atTop_mono' atTop hlb (tendsto_atTop_add_const_right atTop (L - 1) tendsto_id)
  have hχ_bot : Tendsto χ atBot atBot := by
    have hshift : Tendsto (fun X : ℝ ↦ X - c * t) atBot atBot :=
      (tendsto_atBot_add_const_right atBot (-(c * t)) tendsto_id).congr fun X ↦ by
        simp only [id_eq]; ring
    have hub : ∀ᶠ X in atBot, χ X ≤ X + (u₀ + 1) := by
      filter_upwards [(hbot.comp hshift).eventually (Iio_mem_nhds (by linarith : u₀ < u₀ + 1))]
        with X hX
      dsimp only [χ, Function.comp_apply] at hX ⊢; linarith
    exact tendsto_atBot_mono' atBot hub (tendsto_atBot_add_const_right atBot (u₀ + 1) tendsto_id)
  exact ⟨hχ_strict, hχ_strict.injective, hχ_cont.surjective hχ_top hχ_bot⟩

/-- Absolute integrability of the total mechanical energy density along the centered solitary wave,
together with exact identification of its stored-energy and kinetic-energy contributions. -/
theorem centeredWave_total_energy_integrable (u₀ : ℝ) :
    let q : ℝ → ℝ := fun s ↦ effectivePotential S U ρ₀ c (σ * s)
    let ε : ℝ → ℝ := centeredStrainProfile σ κ q A
    let f : ℝ → ℝ := centeredStretchProfile S U ρ₀ c κ σ A
    let disp : ℝ → ℝ := centeredDisplacementProfile S U ρ₀ c κ σ A u₀
    Integrable (fun z ↦ ρ₀ * c ^ 2 / 2 * (f z - 1) ^ 2 +
      κ / 2 * (deriv ε z) ^ 2 + U (ε z)) volume ∧
    (∀ z, κ / 2 * (deriv ε z) ^ 2 + U (ε z) = matchedEnergy κ S.η U (f z) (deriv f z)) ∧
    (∀ z, ρ₀ * c ^ 2 / 2 * (f z - 1) ^ 2 =
      ρ₀ / 2 * (deriv (fun t ↦ disp (z - c * t)) 0) ^ 2) := by
  intro q ε f disp
  let lam : ℝ := Real.sqrt ((μ - ρ₀ * c ^ 2) / κ)
  have hlam : 0 < lam := Real.sqrt_pos.mpr (div_pos hμc hκ)
  have h2lam : 0 < 2 * lam := by positivity
  obtain ⟨hε_cd, -, -, -, -, -, -, -, hε_tend⟩ :=
    centeredStrainProfile_spec S hκ hμc hU_cd hU0 hU'0 hU''0 hσ hA hseg hq_pos hq_A hq'_A
  obtain ⟨hf_cd, hfJ, -, hηf, -⟩ :=
    centeredStretchProfile_spec S hκ hμc hU_cd hU0 hU'0 hU''0 hσ hA hseg hq_pos hq_A hq'_A
  obtain ⟨C, -, hε_tail, hf_tail, hε'_bigO, -, -, -, -⟩ :=
    centeredStrainProfile_exp_tails S hκ hμc hU_cd hU0 hU'0 hU''0 hσ hA hseg hq_pos hq_A hq'_A
  obtain ⟨hdisp_d, -, -⟩ :=
    centeredDisplacementProfile_hasDerivAt S hκ hμc hU_cd hU0 hU'0 hU''0 hσ hA hseg
      hq_pos hq_A hq'_A u₀
  have hε_mem : ∀ z, ε z ∈ S.range :=
    centeredStrainProfile_mem_range S hκ hμc hU_cd hU0 hU'0 hU''0 hσ hA hseg hq_pos hq_A hq'_A
  have hf_sub_bigO : (fun z ↦ f z - 1) =O[cocompact ℝ] (fun z ↦ Real.exp (-lam * |z|)) :=
    isBigO_of_sub_exp_two hlam hf_tail
  have hε_bigO : ε =O[cocompact ℝ] (fun z ↦ Real.exp (-lam * |z|)) :=
    isBigO_of_sub_exp_two hlam hε_tail
  have hsq_exp : ∀ z, (Real.exp (-lam * |z|)) ^ 2 = Real.exp (-(2 * lam) * |z|) := fun z ↦ by
    rw [exp_neg_mul_abs_sq]; congr 1; ring
  have hkin_int : Integrable (fun z ↦ ρ₀ * c ^ 2 / 2 * (f z - 1) ^ 2) volume :=
    integrable_of_continuous_of_isBigO_exp_neg_abs h2lam
      (continuous_const.mul ((hf_cd.continuous.sub continuous_const).pow 2))
      (((hf_sub_bigO.pow 2).const_mul_left (ρ₀ * c ^ 2 / 2)).congr'
        (Eventually.of_forall fun _ ↦ rfl) (Eventually.of_forall hsq_exp))
  have hgrad_int : Integrable (fun z ↦ κ / 2 * (deriv ε z) ^ 2) volume := by
    have hε'_cont : Continuous (deriv ε) :=
      ((hε_cd.of_le (WithTop.coe_le_coe.mpr le_top)).deriv' (n := 1)).continuous
    exact integrable_of_continuous_of_isBigO_exp_neg_abs h2lam
      (continuous_const.mul (hε'_cont.pow 2))
      (((hε'_bigO.pow 2).const_mul_left (κ / 2)).congr'
        (Eventually.of_forall fun _ ↦ rfl) (Eventually.of_forall hsq_exp))
  have hU_int : Integrable (fun z ↦ U (ε z)) volume := by
    have hU_cd2 : ContDiffAt ℝ (2 : ℕ) U 0 :=
      (hU_cd.contDiffAt (S.isOpen_range.mem_nhds S.zero_mem_range)).of_le
        (WithTop.coe_le_coe.mpr le_top)
    have hU_bigO : U =O[𝓝 0] (fun u : ℝ ↦ u ^ 2) := by
      refine (isBigO_taylor_sub_of_contDiffAt (n := 1) hU_cd2).congr'
        (Eventually.of_forall fun u ↦ ?_) (Eventually.of_forall fun u ↦ by simp)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        iteratedDeriv_zero, iteratedDeriv_one, hU0, hU'0, Nat.factorial, Nat.cast_one]
      ring
    exact integrable_of_continuous_of_isBigO_exp_neg_abs h2lam
      (hU_cd.continuousOn.comp_continuous hε_cd.continuous hε_mem)
      (((hU_bigO.comp_tendsto hε_tend).trans (hε_bigO.pow 2)).congr'
        (Eventually.of_forall fun _ ↦ rfl) (Eventually.of_forall hsq_exp))
  refine ⟨(hkin_int.add hgrad_int).add hU_int, fun z ↦ ?_, fun z ↦ ?_⟩
  · have hε_eq : ε = fun x ↦ S.η (f x) := funext fun x ↦ (hηf x).symm
    have hε'_eq : deriv ε z = deriv S.η (f z) * deriv f z := by
      rw [hε_eq]
      exact ((S.hasDerivAt (hfJ z)).comp z (hf_cd.differentiable (by simp) z).hasDerivAt).deriv
    rw [matchedEnergy_def, hηf z, hε'_eq]
  · have hlin : HasDerivAt (fun t ↦ z - c * t) (-c) 0 := by
      simpa only [mul_one] using ((hasDerivAt_id' (0 : ℝ)).const_mul c).const_sub z
    have hcomp : HasDerivAt (fun t ↦ disp (z - c * t)) ((f (z - c * 0) - 1) * (-c)) 0 := by
      simpa only [Function.comp_def] using (hdisp_d (z - c * 0)).comp 0 hlin
    rw [hcomp.deriv, mul_zero, sub_zero]
    ring

/-! ### Appendix A Part 2: Global Crest ODE Uniqueness and Wave Uniqueness -/

/-- Global ODE uniqueness at the crest: any `C^2` strain profile `\varepsilon_2 : \mathbb{R} \to K`
solving `\kappa \varepsilon_2'' = Q_c'(\varepsilon_2)` with crest data `\varepsilon_2(0) = \sigma A`
and `\varepsilon_2'(0) = 0` coincides everywhere with `centeredStrainProfile \sigma \kappa q A`. -/
theorem centeredStrainProfile_eq_of_first_integral
    {ε₂ : ℝ → ℝ} (hε₂_cd : ContDiff ℝ (2 : ℕ) ε₂)
    (hε₂_mem : ∀ z, ε₂ z ∈ S.range) (hε₂_0 : ε₂ 0 = σ * A) (hε₂'_0 : deriv ε₂ 0 = 0)
    (hε₂_ode : ∀ z, κ * iteratedDeriv 2 ε₂ z = deriv (effectivePotential S U ρ₀ c) (ε₂ z)) :
    ∀ z, ε₂ z = centeredStrainProfile σ κ (fun s ↦ effectivePotential S U ρ₀ c (σ * s)) A z := by
  let q : ℝ → ℝ := fun s ↦ effectivePotential S U ρ₀ c (σ * s)
  let ε : ℝ → ℝ := centeredStrainProfile σ κ q A
  obtain ⟨hε_cd, hε_even, hε0, -, -, -, hε_ode, -, -⟩ :=
    centeredStrainProfile_spec S hκ hμc hU_cd hU0 hU'0 hU''0 hσ hA hseg hq_pos hq_A hq'_A
  have hε_mem : ∀ z, ε z ∈ S.range :=
    centeredStrainProfile_mem_range S hκ hμc hU_cd hU0 hU'0 hU''0 hσ hA hseg hq_pos hq_A hq'_A
  have hε'_0 : deriv ε 0 = 0 := by
    have h0 : HasDerivAt ε (deriv ε (-(0 : ℝ))) (-(0 : ℝ)) :=
      (hε_cd.differentiable (by simp) (-(0 : ℝ))).hasDerivAt
    have hd : HasDerivAt (fun x ↦ ε (-x)) (-deriv ε 0) 0 := by
      simpa only [Function.comp_def, neg_zero, mul_neg_one] using h0.comp 0 (hasDerivAt_neg (0 : ℝ))
    have hfun : (fun x ↦ ε (-x)) = ε := funext hε_even
    rw [hfun] at hd
    linarith [hd.deriv]
  have hQ_cd2 : ContDiffOn ℝ 2 (effectivePotential S U ρ₀ c) S.range :=
    (contDiffOn_effectivePotential S ρ₀ c hU_cd).of_le (WithTop.coe_le_coe.mpr le_top)
  exact second_order_ode_unique_on_univ hκ.ne' S.isOpen_range hQ_cd2 hε₂_mem hε_mem
    (hε₂_cd.differentiable (by simp)) (hε_cd.differentiable (by simp))
    ((hε₂_cd.deriv' (n := 1)).differentiable (by simp))
    (((hε_cd.of_le (WithTop.coe_le_coe.mpr le_top)).deriv' (n := 1)).differentiable (by simp))
    hε₂_ode hε_ode (hε₂_0.trans hε0.symm) (hε₂'_0.trans hε'_0.symm)

/-- Uniqueness up to spatial translation and additive displacement constant: any nonconstant
classical traveling solitary wave whose strain takes values in the closed segment joining `0` and
`\sigma A` is a translate of the centered profile plus an additive displacement constant. -/
theorem matched_solitary_wave_unique
    {disp₂ : ℝ → ℝ} (hwave : IsMatchedTravelingSolitaryWave S U ρ₀ c κ disp₂)
    (hnc : ¬ ∃ C : ℝ, ∀ z, disp₂ z = C)
    (hseg₂ : ∀ z, S.η (1 + deriv disp₂ z) ∈ uIcc 0 (σ * A)) :
    let q : ℝ → ℝ := fun s ↦ effectivePotential S U ρ₀ c (σ * s)
    ∃ z₀ C₀ : ℝ,
      (∀ z, disp₂ (z + z₀) = centeredDisplacementProfile S U ρ₀ c κ σ A 0 z + C₀) ∧
      (∀ z, 1 + deriv disp₂ (z + z₀) = centeredStretchProfile S U ρ₀ c κ σ A z) ∧
      (∀ z, S.η (1 + deriv disp₂ (z + z₀)) = centeredStrainProfile σ κ q A z) := by
  intro q
  let f₂ : ℝ → ℝ := fun z ↦ 1 + deriv disp₂ z
  let ε₂ : ℝ → ℝ := fun z ↦ S.η (f₂ z)
  have hσ_sq : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ_ne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨-, hode₂, hfi₂⟩ :=
    matched_solitary_wave_first_integral_of_pde S (hU_cd.of_le (WithTop.coe_le_coe.mpr le_top))
      hU0 hU'0 hwave
  rw [isMatchedTravelingSolitaryWave_iff_profile_ode] at hwave
  rcases hwave with ⟨hdisp₂_cd, hf₂J, -, hf₂_lim, -, -⟩
  have hf₂_cd3 : ContDiff ℝ (3 : ℕ) f₂ := contDiff_const.add (hdisp₂_cd.deriv' (n := 3))
  have hε₂_cd2 : ContDiff ℝ (2 : ℕ) ε₂ :=
    (S.contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top)).comp_contDiff
      (hf₂_cd3.of_le (by norm_num)) hf₂J
  have hε₂_tend : Tendsto ε₂ (cocompact ℝ) (𝓝 0) := by
    have hc : ContinuousAt S.η 1 := S.continuousOn.continuousAt (S.isOpen_J.mem_nhds S.one_mem)
    simpa only [Function.comp_def, S.map_one] using hc.tendsto.comp hf₂_lim
  have hε₂_ne_zero : ∃ z₁, ε₂ z₁ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hd0 : ∀ z, deriv disp₂ z = 0 := fun z ↦ by
      have hf1 : f₂ z = 1 := S.injOn (hf₂J z) S.one_mem ((hall z).trans S.map_one.symm)
      linarith [hf1]
    exact hnc ⟨disp₂ 0, fun z ↦ is_const_of_deriv_eq_zero (hdisp₂_cd.differentiable (by simp))
      hd0 z 0⟩
  rcases hε₂_ne_zero with ⟨z₁, hz₁⟩
  let s₂ : ℝ → ℝ := fun z ↦ σ * ε₂ z
  have hs₂_bounds : ∀ z, 0 ≤ s₂ z ∧ s₂ z ≤ A := fun z ↦
    mul_mem_Icc_of_mem_uIcc hσ hA (hseg₂ z)
  have hs₂_pos₁ : 0 < s₂ z₁ := lt_of_le_of_ne (hs₂_bounds z₁).1 (mul_ne_zero hσ_ne hz₁).symm
  have hs₂_tend : Tendsto s₂ (cocompact ℝ) (𝓝 0) := by
    simpa only [mul_zero] using hε₂_tend.const_mul σ
  have hev : {z : ℝ | s₂ z < s₂ z₁} ∈ cocompact ℝ := hs₂_tend.eventually (Iio_mem_nhds hs₂_pos₁)
  rw [Filter.mem_cocompact] at hev
  obtain ⟨K, hK_c, hK_sub⟩ := hev
  rcases hK_c.isBounded.subset_closedBall (0 : ℝ) with ⟨R, hR⟩
  let M : ℝ := max (max R |z₁|) 1
  have hz₁_mem : z₁ ∈ Icc (-M) M := abs_le.mp (le_trans (le_max_right _ _) (le_max_left _ _))
  have hK_Icc : K ⊆ Icc (-M) M := fun x hx ↦ by
    have hb : |x| ≤ R := by simpa [Metric.mem_closedBall, Real.dist_eq] using hR hx
    exact abs_le.mp (hb.trans (le_trans (le_max_left _ _) (le_max_left _ _)))
  obtain ⟨z₀, -, hmax_on⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨z₁, hz₁_mem⟩
      (continuous_const.mul hε₂_cd2.continuous).continuousOn
  have hmax_all : ∀ z : ℝ, s₂ z ≤ s₂ z₀ := fun z ↦ by
    by_cases hz : z ∈ Icc (-M) M
    · exact hmax_on hz
    · exact le_trans (le_of_lt (hK_sub fun h ↦ hz (hK_Icc h))) (hmax_on hz₁_mem)
  have hs₂_max_pos : 0 < s₂ z₀ := lt_of_lt_of_le hs₂_pos₁ (hmax_on hz₁_mem)
  have hderiv_s₂ : deriv s₂ z₀ = 0 :=
    (IsMaxOn.isLocalMax (fun z _ ↦ hmax_all z) univ_mem).deriv_eq_zero
  have hε₂'_z₀ : deriv ε₂ z₀ = 0 := by
    rw [deriv_const_mul σ (hε₂_cd2.differentiable (by simp) z₀)] at hderiv_s₂
    exact (mul_eq_zero.mp hderiv_s₂).resolve_left hσ_ne
  have hs₂_z₀_eq_A : s₂ z₀ = A := by
    have hq0 : q (s₂ z₀) = 0 := by
      have h1 : σ * s₂ z₀ = ε₂ z₀ := by dsimp only [s₂]; rw [← mul_assoc, hσ_sq, one_mul]
      dsimp only [q]
      rw [h1, ← hfi₂ z₀, hε₂'_z₀, zero_pow two_ne_zero, mul_zero]
    rcases eq_or_lt_of_le (hs₂_bounds z₀).2 with heq | hlt
    · exact heq
    · exact absurd hq0 (hq_pos (s₂ z₀) ⟨hs₂_max_pos, hlt⟩).ne'
  have hε₂_z₀ : ε₂ z₀ = σ * A := by
    calc ε₂ z₀ = σ * s₂ z₀ := by dsimp only [s₂]; rw [← mul_assoc, hσ_sq, one_mul]
      _ = σ * A := by rw [hs₂_z₀_eq_A]
  have hε_eq : ∀ z, ε₂ (z + z₀) = centeredStrainProfile σ κ q A z :=
    centeredStrainProfile_eq_of_first_integral S hκ hμc hU_cd hU0 hU'0 hU''0 hσ hA hseg
      hq_pos hq_A hq'_A (hε₂_cd2.comp (contDiff_id.add contDiff_const))
      (fun z ↦ hseg (hseg₂ (z + z₀))) (by simp only [zero_add, hε₂_z₀])
      (by rw [deriv_comp_add_const, zero_add, hε₂'_z₀])
      (fun z ↦ by rw [iteratedDeriv_comp_add_const]; exact hode₂ (z + z₀))
  have hf_eq : ∀ z, f₂ (z + z₀) = centeredStretchProfile S U ρ₀ c κ σ A z := fun z ↦ by
    rw [centeredStretchProfile_def, ← hε_eq z]
    exact (S.inv_apply (hf₂J (z + z₀))).symm
  let disp₁ : ℝ → ℝ := centeredDisplacementProfile S U ρ₀ c κ σ A 0
  obtain ⟨hdisp₁_d, -, -⟩ :=
    centeredDisplacementProfile_hasDerivAt S hκ hμc hU_cd hU0 hU'0 hU''0 hσ hA hseg
      hq_pos hq_A hq'_A 0
  have hdiff_d : ∀ z, HasDerivAt (fun x ↦ disp₂ (x + z₀) - disp₁ x) 0 z := fun z ↦ by
    have h1 : HasDerivAt (fun x ↦ disp₂ (x + z₀)) (deriv disp₂ (z + z₀)) z := by
      simpa only [Function.comp_def, mul_one] using
        ((hdisp₂_cd.differentiable (by simp) (z + z₀)).hasDerivAt).comp z
          ((hasDerivAt_id' z).add_const z₀)
    have hsub := h1.fun_sub (hdisp₁_d z)
    have hval : deriv disp₂ (z + z₀) - (centeredStretchProfile S U ρ₀ c κ σ A z - 1) = 0 := by
      have hf_z := hf_eq z; dsimp only [f₂] at hf_z; linarith
    rwa [hval] at hsub
  have hconst := is_const_of_deriv_eq_zero (fun z ↦ (hdiff_d z).differentiableAt)
    (fun z ↦ (hdiff_d z).deriv)
  refine ⟨z₀, disp₂ z₀ - disp₁ 0, fun z ↦ ?_, hf_eq, hε_eq⟩
  have hz := hconst z 0
  simp only [zero_add] at hz
  linarith

/-! ### Section 4.1: Main Existence and Uniqueness Criterion -/

/-- General existence, asymptotic decay, finite mechanical energy, signed displacement offset,
and uniqueness criterion for finite-strain solitary waves of matched pantograph-inspired
second-gradient energies: under subsonic speed `\mu_c = \mu - \rho_0 c^2 > 0` and a simple
admissible turning point `A > 0` of `q(s) = Q_c(\sigma s)` (`\sigma \in \{-1, 1\}`), there exists
a smooth nonconstant traveling solitary wave with strictly positive stretch profile `f = \eta^{-1}
\circ \varepsilon`, orientation-preserving bijective motion `\chi(X, t) = X + \mathcal{U}(X - ct)`,
even signed strain `\varepsilon` decreasing strictly in magnitude for `z > 0`, exact exponential
tails `O(e^{-2\lambda|z|})`, absolutely integrable total mechanical energy, finite asymptotic
displacement limits with nonzero offset of sign `\sigma`, and uniqueness up to spatial translation
and additive displacement constant among nonconstant classical solitary waves taking strain values
in the closed segment joining `0` and `\sigma A`. -/
theorem proposition_general_solitary_wave :
    let q : ℝ → ℝ := fun s ↦ effectivePotential S U ρ₀ c (σ * s)
    let ε : ℝ → ℝ := centeredStrainProfile σ κ q A
    let f : ℝ → ℝ := centeredStretchProfile S U ρ₀ c κ σ A
    let disp : ℝ → ℝ := centeredDisplacementProfile S U ρ₀ c κ σ A 0
    let lam : ℝ := Real.sqrt ((μ - ρ₀ * c ^ 2) / κ)
    IsMatchedTravelingSolitaryWave S U ρ₀ c κ disp ∧
    ContDiff ℝ (⊤ : ℕ∞) disp ∧
    (¬ ∃ C : ℝ, ∀ z, disp z = C) ∧
    (∀ z, 1 + deriv disp z = f z) ∧
    (∀ z, 0 < f z) ∧
    (∀ z, S.η (f z) = ε z) ∧
    (∀ t : ℝ, StrictMono (fun X ↦ X + disp (X - c * t)) ∧
      Function.Bijective (fun X ↦ X + disp (X - c * t))) ∧
    (∀ z, ε (-z) = ε z) ∧
    ε 0 = σ * A ∧
    (∀ z, 0 < σ * ε z ∧ σ * ε z ≤ A) ∧
    StrictAntiOn (fun z ↦ |ε z|) (Ici 0) ∧
    (∀ z, κ / 2 * (deriv ε z) ^ 2 = effectivePotential S U ρ₀ c (ε z)) ∧
    Tendsto f (cocompact ℝ) (𝓝 1) ∧
    Tendsto (deriv f) (cocompact ℝ) (𝓝 0) ∧
    Tendsto (iteratedDeriv 2 f) (cocompact ℝ) (𝓝 0) ∧
    (∃ C > 0,
      (fun z ↦ ε z - σ * C * Real.exp (-lam * |z|))
        =O[cocompact ℝ] (fun z ↦ Real.exp (-2 * lam * |z|)) ∧
      (fun z ↦ f z - 1 - σ * C * Real.exp (-lam * |z|))
        =O[cocompact ℝ] (fun z ↦ Real.exp (-2 * lam * |z|))) ∧
    Integrable (fun z ↦ ρ₀ * c ^ 2 / 2 * (f z - 1) ^ 2 +
      κ / 2 * (deriv ε z) ^ 2 + U (ε z)) volume ∧
    Tendsto disp atBot (𝓝 0) ∧
    Tendsto disp atTop (𝓝 (∫ y, (f y - 1))) ∧
    0 < σ * ∫ y, (f y - 1) ∧
    (∀ disp₂ : ℝ → ℝ,
      IsMatchedTravelingSolitaryWave S U ρ₀ c κ disp₂ →
      (¬ ∃ C : ℝ, ∀ z, disp₂ z = C) →
      (∀ z, S.η (1 + deriv disp₂ z) ∈ uIcc 0 (σ * A)) →
      ∃ z₀ C₀ : ℝ, ∀ z, disp₂ (z + z₀) = disp z + C₀) := by
  intro q ε f disp lam
  obtain ⟨-, hε_even, hε0, hε_bounds, hε_anti, hε_fi, -, -, -⟩ :=
    centeredStrainProfile_spec S hκ hμc hU_cd hU0 hU'0 hU''0 hσ hA hseg hq_pos hq_A hq'_A
  obtain ⟨-, -, hf_pos, hηf, -⟩ :=
    centeredStretchProfile_spec S hκ hμc hU_cd hU0 hU'0 hU''0 hσ hA hseg hq_pos hq_A hq'_A
  obtain ⟨C, hC_pos, hε_tail, hf_tail, -, -, hf_lim, hf'_lim, hf''_lim⟩ :=
    centeredStrainProfile_exp_tails S hκ hμc hU_cd hU0 hU'0 hU''0 hσ hA hseg hq_pos hq_A hq'_A
  obtain ⟨-, h1add, hdisp_cd⟩ :=
    centeredDisplacementProfile_hasDerivAt S hκ hμc hU_cd hU0 hU'0 hU''0 hσ hA hseg
      hq_pos hq_A hq'_A 0
  obtain ⟨hwave, hnc⟩ :=
    centeredDisplacementProfile_solves_pde S hκ hμc hU_cd hU0 hU'0 hU''0 hσ hA hseg
      hq_pos hq_A hq'_A 0
  obtain ⟨hbot, htop, hoff⟩ :=
    centeredDisplacementProfile_limits_and_offset S hκ hμc hU_cd hU0 hU'0 hU''0 hσ hA hseg
      hq_pos hq_A hq'_A 0
  have hbij :=
    centeredMotion_bijective S hκ hμc hU_cd hU0 hU'0 hU''0 hσ hA hseg hq_pos hq_A hq'_A 0
  obtain ⟨henergy, -, -⟩ :=
    centeredWave_total_energy_integrable S hκ hμc hU_cd hU0 hU'0 hU''0 hσ hA hseg
      hq_pos hq_A hq'_A 0
  rw [zero_add] at htop
  refine ⟨hwave, hdisp_cd, hnc, h1add, hf_pos, hηf, hbij, hε_even, hε0, hε_bounds, hε_anti,
    hε_fi, hf_lim, hf'_lim, hf''_lim, ⟨C, hC_pos, hε_tail, hf_tail⟩, henergy, hbot, htop, hoff,
    fun disp₂ hwave₂ hnc₂ hseg₂ ↦ ?_⟩
  obtain ⟨z₀, C₀, hdisp_eq, -, -⟩ :=
    matched_solitary_wave_unique S hκ hμc hU_cd hU0 hU'0 hU''0 hσ hA hseg hq_pos hq_A hq'_A
      hwave₂ hnc₂ hseg₂
  exact ⟨z₀, C₀, hdisp_eq⟩

end TurningPointWave

end Papers.arxiv_2610_36198
