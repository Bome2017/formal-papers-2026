module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pradip Das, Nabadwip Sarkar, "Radii of
   Concavity for Subclasses of Univalent Functions Associated with the Exponential Mapping",
   arXiv:2609.26154, https://arxiv.org/abs/2609.26154. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnivalentFunctions.Dieudonne
public import PaperLib.Analysis.UnivalentFunctions.LogarithmicCoeff
public import PaperLib.Analysis.UnivalentFunctions.Starlike

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Complex.Conformal.LocalDegree

/-!
# Exponential Subclasses, Avkhadiev–Wirths Concavity, and Boundary Thresholds

Foundations for the radii of concavity of the exponential Ma–Minda starlike and convex subclasses
of normalized univalent functions (`arXiv:2609.26154`):
(1) the exponential image domain $\Omega_e = \exp(B(0, 1))$, univalence of `Complex.exp` on
`Metric.ball (0 : ℂ) 1`, and the subclasses $\mathcal{S}_e^*$ (`Complex.IsExpStarlike`) and
$\mathcal{C}_e$ (`Complex.IsExpConvex`) with differential subordination bridges and witnesses;
(2) the Avkhadiev–Wirths operator $T_f(z)$ (`Complex.avkhadievWirthsOp`), the analytic concave
class $\mathcal{C}_c(A)$ (`Complex.IsConcaveAnalytic`), and the radius of concavity
(`Complex.IsConcavityRadius`, `Complex.radiusOfConcavity`);
(3) modulus/real-part estimates for `Complex.exp ∘ ω` and Dieudonné inequalities for Schwarz maps;
(4) the transcendental boundary functions $\Phi_1$ (`Complex.expStarlikePhi`) and $\Phi_2$
(`Complex.expConvexPhi`), strict monotonicity, unique roots in $(0, 1)$, and the explicit concavity
thresholds `Complex.expStarlikeConcavityRadius` and `Complex.expConvexConcavityRadius`.

## Main declarations

- `Complex.expUnitBallDomain`, `Complex.injOn_exp_ball`, `Complex.mem_expUnitBallDomain_iff`,
  `Complex.IsExpStarlike`, `Complex.isExpStarlike_iff_isMaMindaStarlike`,
  `Complex.isExpStarlike_iff_mem_expUnitBallDomain`, `Complex.IsExpStarlike.exists_isSchwarzMap`,
  `Complex.IsExpStarlike.one_add_mul_deriv_deriv_div_eq`, `Complex.IsExpConvex`,
  `Complex.isExpConvex_iff_isMaMindaConvex`, `Complex.IsExpConvex.exists_isSchwarzMap`:
  exponential domain and exponential starlike and convex univalent classes.
- `Complex.avkhadievWirthsOp`, `Complex.IsConcaveAnalytic`, `Complex.concaveRadiusAdmissible`,
  `Complex.IsConcavityRadius`, `Complex.radiusOfConcavity`: Avkhadiev–Wirths operator, concave
  class $\mathcal{C}_c(A)$, and concavity radius.
- `Complex.exp_schwarz_norm_bounds`, `Complex.re_exp_schwarz_ge`, `Complex.dieudonne_norm_le`,
  `Complex.dieudonne_norm_re_im_le`: exponential Schwarz and Dieudonné inequalities.
- `Complex.expStarlikePhi`, `Complex.expConvexPhi`, `Complex.existsUnique_root_expStarlikePhi`,
  `Complex.existsUnique_root_expConvexPhi`, `Complex.expStarlikeConcavityRadius`,
  `Complex.expConvexConcavityRadius`: boundary equations and unique concavity radii in $(0, 1)$.

## Source correspondence

In `final__1_.tex` (`arXiv:2609.26154`):
- `\label{def1}`: `Complex.expUnitBallDomain`, `Complex.injOn_exp_ball`,
  `Complex.mem_expUnitBallDomain_iff`, `Complex.IsExpStarlike`,
  `Complex.isExpStarlike_iff_isMaMindaStarlike`, `Complex.isExpStarlike_iff_mem_expUnitBallDomain`,
  `Complex.isExpStarlike_id`, `Complex.not_isExpStarlike_const`,
  `Complex.not_isExpStarlike_koebeFun`.
- `\label{def2}`: `Complex.IsExpConvex`, `Complex.isExpConvex_iff_isMaMindaConvex`,
  `Complex.isExpConvex_id`, `Complex.not_isExpConvex_const`.
- `\label{pm1}`: `Complex.avkhadievWirthsOp`, `Complex.re_avkhadievWirthsOp_eq`,
  `Complex.IsConcaveAnalytic`, `Complex.isConcaveAnalytic_div_one_sub`,
  `Complex.isConcaveAnalytic_koebeFun`, `Complex.not_isConcaveAnalytic_id`.
- `\label{pm2}`: `Complex.concaveRadiusAdmissible`, `Complex.IsConcavityRadius`,
  `Complex.radiusOfConcavity`, `Complex.IsConcavityRadius.radiusOfConcavity_eq`,
  `Complex.IsConcavityRadius.mem_Ioc`.
- `\label{L2}`: `Complex.exp_schwarz_norm_bounds`, `Complex.re_exp_schwarz_ge`.
- `\label{L3}`, `\label{eq:Dieudonn\'e2}`: `Complex.dieudonne_norm_le`,
  `Complex.dieudonne_norm_re_im_le`.
- `\label{pm3}`, `\label{pm_phi_prime}`: `Complex.expStarlikePhi`,
  `Complex.hasDerivAt_expStarlikePhi`, `Complex.existsUnique_root_expStarlikePhi`,
  `Complex.expStarlikeConcavityRadius`.
- `\label{pm4}`, `\label{pm5}`: `Complex.IsExpStarlike.exists_isSchwarzMap`,
  `Complex.IsExpStarlike.one_add_mul_deriv_deriv_div_eq`.
- `\label{pm15}`, `\label{eq:phi2_prime}`: `Complex.expConvexPhi`,
  `Complex.hasDerivAt_expConvexPhi`, `Complex.existsUnique_root_expConvexPhi`,
  `Complex.expConvexConcavityRadius`.
- `\label{pm16}`: `Complex.IsExpConvex.exists_isSchwarzMap`.

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology
open scoped Real

namespace Complex

/-! ### Exponential image domain and classes $\mathcal{S}_e^*$ and $\mathcal{C}_e$ -/

section ExponentialClasses

/-- The exponential image domain $\Omega_e = \exp(B(0, 1))$ in `ℂ`. -/
noncomputable def expUnitBallDomain : Set ℂ := Complex.exp '' Metric.ball (0 : ℂ) 1

/-- Definitional formula for `Complex.expUnitBallDomain`. -/
theorem expUnitBallDomain_def :
    expUnitBallDomain = Complex.exp '' Metric.ball (0 : ℂ) 1 := by rw [expUnitBallDomain]

/-- Pointwise membership characterization of `Complex.expUnitBallDomain`. -/
@[simp, grind =]
theorem mem_expUnitBallDomain_iff_exists {w : ℂ} :
    w ∈ expUnitBallDomain ↔ ∃ z ∈ Metric.ball (0 : ℂ) 1, Complex.exp z = w := by
  rw [expUnitBallDomain_def]; rfl

/-- The complex exponential `Complex.exp` is injective on `Metric.ball (0 : ℂ) 1`. -/
theorem injOn_exp_ball : Set.InjOn Complex.exp (Metric.ball (0 : ℂ) 1) := by
  intro z₁ hz₁ z₂ hz₂ hexp
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have hdiff : z₁ - z₂ = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hk]
    ring
  have hnorm_lt : ‖z₁ - z₂‖ < 2 := by
    have h1 : ‖z₁‖ < 1 := mem_ball_zero_iff.mp hz₁
    have h2 : ‖z₂‖ < 1 := mem_ball_zero_iff.mp hz₂
    exact (norm_sub_le z₁ z₂).trans_lt (by linarith)
  have hnorm_eq : ‖z₁ - z₂‖ = |(k : ℝ)| * (2 * Real.pi) := by
    rw [hdiff, norm_mul, norm_intCast, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg Real.pi_pos.le]
  have hk_abs : |(k : ℝ)| < 1 := by
    have hpi : (2 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    nlinarith [abs_nonneg (k : ℝ), Real.two_le_pi]
  have hk0 : k = 0 := by
    have hk_int : |k| < 1 := by exact_mod_cast hk_abs
    rw [abs_lt] at hk_int
    omega
  rw [hk, hk0]
  simp

/-- Analytic characterization of the exponential image domain: `w ∈ expUnitBallDomain` if and only
if `w ≠ 0` and `‖Complex.log w‖ < 1`. -/
theorem mem_expUnitBallDomain_iff {w : ℂ} :
    w ∈ expUnitBallDomain ↔ w ≠ 0 ∧ ‖Complex.log w‖ < 1 := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have him : |z.im| < Real.pi :=
      (Complex.abs_im_le_norm z).trans_lt (hz1.trans_le (by linarith [Real.two_le_pi]))
    obtain ⟨hlo, hhi⟩ := abs_lt.mp him
    refine ⟨Complex.exp_ne_zero z, ?_⟩
    rwa [Complex.log_exp hlo hhi.le]
  · rintro ⟨hw0, hlog⟩
    exact ⟨Complex.log w, mem_ball_zero_iff.mpr hlog, Complex.exp_log hw0⟩

private lemma dslope_eqOn_of_eqOn_ball {f₁ f₂ : ℂ → ℂ}
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) :
    Set.EqOn (dslope f₁ 0) (dslope f₂ 0) (Metric.ball 0 1) := fun z hz ↦ by
  by_cases hz0 : z = 0
  · subst hz0
    rw [dslope_same, dslope_same,
      (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))).deriv_eq]
  · rw [dslope_of_ne _ hz0, dslope_of_ne _ hz0, slope_def_field, slope_def_field,
      heq hz, heq (mem_ball_self one_pos)]

private lemma logDerivNormalized_eqOn_of_eqOn_ball {f₁ f₂ : ℂ → ℂ}
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) :
    Set.EqOn (logDerivNormalized f₁) (logDerivNormalized f₂) (Metric.ball 0 1) := fun z hz ↦ by
  have hd := dslope_eqOn_of_eqOn_ball heq
  rw [logDerivNormalized_def, logDerivNormalized_def, hd hz,
    (hd.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq]

private lemma deriv_eqOn_of_eqOn_ball {f₁ f₂ : ℂ → ℂ}
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) :
    Set.EqOn (deriv f₁) (deriv f₂) (Metric.ball 0 1) :=
  fun _ hz ↦ (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq

/-- The exponential Ma–Minda starlike class $\mathcal{S}_e^*$: functions `f ∈ Complex.IsSchlicht`
whose normalized logarithmic derivative `Complex.logDerivNormalized f` is subordinate to
`Complex.exp`. -/
def IsExpStarlike (f : ℂ → ℂ) : Prop :=
  IsSchlicht f ∧ IsSubordinate (logDerivNormalized f) Complex.exp

/-- Definitional characterization of `Complex.IsExpStarlike`. -/
@[simp, grind =]
theorem isExpStarlike_iff {f : ℂ → ℂ} :
    IsExpStarlike f ↔ IsSchlicht f ∧ IsSubordinate (logDerivNormalized f) Complex.exp := Iff.rfl

/-- Every function in `Complex.IsExpStarlike` belongs to `Complex.IsSchlicht`. -/
theorem IsExpStarlike.isSchlicht {f : ℂ → ℂ} (hf : IsExpStarlike f) : IsSchlicht f := hf.1

/-- Every function in `Complex.IsExpStarlike` belongs to `Complex.IsNormalizedAnalytic`. -/
theorem IsExpStarlike.isNormalizedAnalytic {f : ℂ → ℂ} (hf : IsExpStarlike f) :
    IsNormalizedAnalytic f :=
  hf.isSchlicht.isNormalizedAnalytic

/-- Every function in `Complex.IsExpStarlike` has nonvanishing difference quotient `dslope f 0`
on `Metric.ball (0 : ℂ) 1`. -/
theorem IsExpStarlike.dslope_ne_zero {f : ℂ → ℂ} (hf : IsExpStarlike f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : dslope f 0 z ≠ 0 :=
  hf.isSchlicht.dslope_ne_zero hz

/-- Every function in `Complex.IsExpStarlike` satisfies
`IsSubordinate (logDerivNormalized f) Complex.exp`. -/
theorem IsExpStarlike.isSubordinate {f : ℂ → ℂ} (hf : IsExpStarlike f) :
    IsSubordinate (logDerivNormalized f) Complex.exp := hf.2

/-- Membership in `Complex.IsExpStarlike` is preserved by agreement on `Metric.ball (0 : ℂ) 1`. -/
theorem IsExpStarlike.congr {f₁ f₂ : ℂ → ℂ} (hf : IsExpStarlike f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsExpStarlike f₂ :=
  ⟨hf.isSchlicht.congr heq,
    hf.isSubordinate.congr_left (logDerivNormalized_eqOn_of_eqOn_ball heq)⟩

/-- Equivalence between `Complex.IsExpStarlike` and the Ma–Minda starlike class
`Complex.IsMaMindaStarlike Complex.exp`. -/
theorem isExpStarlike_iff_isMaMindaStarlike {f : ℂ → ℂ} :
    IsExpStarlike f ↔ IsMaMindaStarlike Complex.exp f := by
  constructor
  · intro hf
    exact isMaMindaStarlike_iff.mpr
      ⟨hf.isNormalizedAnalytic, fun _ hz ↦ hf.dslope_ne_zero hz, hf.isSubordinate⟩
  · intro hf
    exact ⟨hf.isSchlicht isNormalizedCaratheodory_exp, hf.isSubordinate⟩

/-- Every function in `Complex.IsExpStarlike` has nonvanishing derivative throughout
`Metric.ball (0 : ℂ) 1`. -/
theorem IsExpStarlike.deriv_ne_zero {f : ℂ → ℂ} (hf : IsExpStarlike f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : deriv f z ≠ 0 :=
  (isExpStarlike_iff_isMaMindaStarlike.mp hf).deriv_ne_zero isNormalizedCaratheodory_exp hz

/-- Image-membership characterization of `Complex.IsExpStarlike`: `f` belongs to
$\mathcal{S}_e^*$ if and only if `f ∈ Complex.IsSchlicht` and `logDerivNormalized f` maps
`Metric.ball (0 : ℂ) 1` into `Complex.expUnitBallDomain`. -/
theorem isExpStarlike_iff_mem_expUnitBallDomain {f : ℂ → ℂ} :
    IsExpStarlike f ↔
      IsSchlicht f ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, logDerivNormalized f z ∈ expUnitBallDomain := by
  constructor
  · intro hf
    refine ⟨hf.isSchlicht, fun z hz ↦ ?_⟩
    exact hf.isSubordinate.image_subset ⟨z, hz, rfl⟩
  · rintro ⟨hfS, hmem⟩
    refine ⟨hfS, ?_⟩
    have hlog_diff : DifferentiableOn ℂ (logDerivNormalized f) (Metric.ball 0 1) :=
      differentiableOn_logDerivNormalized isOpen_ball (mem_ball_self one_pos)
        hfS.differentiableOn fun _ hz ↦ hfS.dslope_ne_zero hz
    refine (isSubordinate_iff_of_injOn hlog_diff Complex.differentiable_exp.differentiableOn
      injOn_exp_ball).mpr ⟨by simp, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hmem z hz

/-- Schwarz-function representation for `Complex.IsExpStarlike`: there exists a Schwarz map
`ω` such that `logDerivNormalized f z = Complex.exp (ω z)` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsExpStarlike.exists_isSchwarzMap {f : ℂ → ℂ} (hf : IsExpStarlike f) :
    ∃ ω : ℂ → ℂ, IsSchwarzMap ω ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, logDerivNormalized f z = Complex.exp (ω z) := by
  obtain ⟨ω, hω, hsub⟩ := isSubordinate_iff.mp hf.isSubordinate
  exact ⟨ω, hω, fun z hz ↦ hsub hz⟩

/-- Logarithmic-derivative identity for `Complex.IsExpStarlike`: whenever
`logDerivNormalized f z = Complex.exp (ω z)` on `Metric.ball (0 : ℂ) 1` with `ω` holomorphic on
`Metric.ball (0 : ℂ) 1`, every `z ∈ Metric.ball (0 : ℂ) 1` satisfies
`1 + z * deriv (deriv f) z / deriv f z = Complex.exp (ω z) + z * deriv ω z`. -/
theorem IsExpStarlike.one_add_mul_deriv_deriv_div_eq {f ω : ℂ → ℂ} (hf : IsExpStarlike f)
    (hω : DifferentiableOn ℂ ω (Metric.ball 0 1))
    (hsub : ∀ z ∈ Metric.ball (0 : ℂ) 1, logDerivNormalized f z = Complex.exp (ω z)) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1,
      1 + z * deriv (deriv f) z / deriv f z = Complex.exp (ω z) + z * deriv ω z := by
  intro z hz
  have hmul : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      w * deriv f w = f w * Complex.exp (ω w) := fun w hw ↦ by
    have hlog := hf.isSchlicht.logDerivNormalized_eq_deriv_div_dslope hw
    have hd_ne : dslope f 0 w ≠ 0 := hf.dslope_ne_zero hw
    have hdf_eq : deriv f w = dslope f 0 w * Complex.exp (ω w) := by
      rw [← hsub w hw, hlog, mul_div_cancel₀ _ hd_ne]
    rw [hdf_eq, hf.isNormalizedAnalytic.eq_mul_dslope w]
    ring
  have hev : (fun w ↦ w * deriv f w) =ᶠ[𝓝 z] fun w ↦ f w * Complex.exp (ω w) :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) hmul
  have hd_f : HasDerivAt f (deriv f z) z :=
    (hf.isNormalizedAnalytic.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hd_f' : HasDerivAt (deriv f) (deriv (deriv f) z) z :=
    ((hf.isNormalizedAnalytic.differentiableOn.deriv isOpen_ball).differentiableAt
      (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hd_ω : HasDerivAt ω (deriv ω z) z :=
    (hω.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hd_lhs : HasDerivAt (fun w ↦ w * deriv f w) (deriv f z + z * deriv (deriv f) z) z := by
    simpa [one_mul] using (hasDerivAt_id' z).fun_mul hd_f'
  have hd_rhs : HasDerivAt (fun w ↦ f w * Complex.exp (ω w))
      (deriv f z * Complex.exp (ω z) + f z * (Complex.exp (ω z) * deriv ω z)) z :=
    hd_f.fun_mul hd_ω.cexp
  have hderiv_eq : deriv f z + z * deriv (deriv f) z =
      deriv f z * Complex.exp (ω z) + f z * Complex.exp (ω z) * deriv ω z := by
    have h := hd_lhs.deriv.symm.trans (hev.deriv_eq.trans hd_rhs.deriv)
    linear_combination h
  rw [← hmul z hz] at hderiv_eq
  have hdfz : deriv f z ≠ 0 := hf.deriv_ne_zero hz
  field_simp [hdfz]
  linear_combination hderiv_eq

/-- Positive witness: the identity map belongs to `Complex.IsExpStarlike`. -/
theorem isExpStarlike_id : IsExpStarlike id :=
  isExpStarlike_iff_isMaMindaStarlike.mpr (isMaMindaStarlike_id_of_map_zero_eq_one Complex.exp_zero)

/-- Negative witness: no constant function belongs to `Complex.IsExpStarlike`. -/
theorem not_isExpStarlike_const (c : ℂ) : ¬ IsExpStarlike (fun _ ↦ c) := fun hf ↦
  not_isNormalizedAnalytic_const c hf.isNormalizedAnalytic

/-- Negative witness: the Koebe function `Complex.koebeFun` does not belong to
`Complex.IsExpStarlike`. -/
theorem not_isExpStarlike_koebeFun : ¬ IsExpStarlike koebeFun := by
  intro hf
  have hhalf : (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    norm_num
  have hhalf_ne : (1 / 2 : ℂ) ≠ 0 := by norm_num
  have hd_koebe : HasDerivAt koebeFun 12 (1 / 2 : ℂ) := by
    have dlin : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) (1 / 2 : ℂ) := by
      simpa using (hasDerivAt_id' (1 / 2 : ℂ)).const_sub (1 : ℂ)
    have hq := (hasDerivAt_id' (1 / 2 : ℂ)).fun_div (dlin.fun_pow 2) (by norm_num)
    rw [← koebeFun_def] at hq
    refine hq.congr_deriv ?_
    norm_num
  have hlog_val : logDerivNormalized koebeFun (1 / 2 : ℂ) = 3 := by
    rw [hf.isSchlicht.logDerivNormalized_eq_mul_deriv_div hhalf hhalf_ne, hd_koebe.deriv,
      koebeFun_apply]
    norm_num
  have hmem : (3 : ℂ) ∈ expUnitBallDomain := by
    rw [← hlog_val]
    exact (isExpStarlike_iff_mem_expUnitBallDomain.mp hf).2 (1 / 2 : ℂ) hhalf
  have hlt : ‖Complex.log 3‖ < 1 := (mem_expUnitBallDomain_iff.mp hmem).2
  have hlog3 : Complex.log (3 : ℂ) = ((Real.log 3 : ℝ) : ℂ) := by
    simp [Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 3)]
  have hreal : Real.log 3 < 1 := by
    rw [hlog3, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg (by norm_num))] at hlt
    exact hlt
  have hexp : (3 : ℝ) < Real.exp 1 := (Real.log_lt_iff_lt_exp (by norm_num)).mp hreal
  linarith [Real.exp_one_lt_d9]

/-- The exponential Ma–Minda convex class $\mathcal{C}_e$: functions `f ∈ Complex.IsSchlicht`
whose curvature expression `z ↦ 1 + z * deriv (deriv f) z / deriv f z` is subordinate to
`Complex.exp`. -/
def IsExpConvex (f : ℂ → ℂ) : Prop :=
  IsSchlicht f ∧ IsSubordinate (fun z ↦ 1 + z * deriv (deriv f) z / deriv f z) Complex.exp

/-- Definitional characterization of `Complex.IsExpConvex`. -/
@[simp, grind =]
theorem isExpConvex_iff {f : ℂ → ℂ} :
    IsExpConvex f ↔
      IsSchlicht f ∧ IsSubordinate (fun z ↦ 1 + z * deriv (deriv f) z / deriv f z) Complex.exp :=
  Iff.rfl

/-- Every function in `Complex.IsExpConvex` belongs to `Complex.IsSchlicht`. -/
theorem IsExpConvex.isSchlicht {f : ℂ → ℂ} (hf : IsExpConvex f) : IsSchlicht f := hf.1

/-- Every function in `Complex.IsExpConvex` belongs to `Complex.IsNormalizedAnalytic`. -/
theorem IsExpConvex.isNormalizedAnalytic {f : ℂ → ℂ} (hf : IsExpConvex f) :
    IsNormalizedAnalytic f :=
  hf.isSchlicht.isNormalizedAnalytic

/-- Every function in `Complex.IsExpConvex` has nonvanishing derivative throughout
`Metric.ball (0 : ℂ) 1`. -/
theorem IsExpConvex.deriv_ne_zero {f : ℂ → ℂ} (hf : IsExpConvex f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : deriv f z ≠ 0 :=
  TauCeti.deriv_ne_zero_of_injOn hf.isSchlicht.differentiableOn isOpen_ball hf.isSchlicht.injOn hz

/-- Every function in `Complex.IsExpConvex` satisfies
`IsSubordinate (fun z ↦ 1 + z * deriv (deriv f) z / deriv f z) Complex.exp`. -/
theorem IsExpConvex.isSubordinate {f : ℂ → ℂ} (hf : IsExpConvex f) :
    IsSubordinate (fun z ↦ 1 + z * deriv (deriv f) z / deriv f z) Complex.exp := hf.2

/-- Membership in `Complex.IsExpConvex` is preserved by agreement on `Metric.ball (0 : ℂ) 1`. -/
theorem IsExpConvex.congr {f₁ f₂ : ℂ → ℂ} (hf : IsExpConvex f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsExpConvex f₂ := by
  have hd1 := deriv_eqOn_of_eqOn_ball heq
  have hd2 := deriv_eqOn_of_eqOn_ball hd1
  exact ⟨hf.isSchlicht.congr heq,
    hf.isSubordinate.congr_left fun z hz ↦ by dsimp only; rw [hd1 hz, hd2 hz]⟩

/-- Equivalence between `Complex.IsExpConvex` and the Ma–Minda convex class
`Complex.IsMaMindaConvex Complex.exp`. -/
theorem isExpConvex_iff_isMaMindaConvex {f : ℂ → ℂ} :
    IsExpConvex f ↔ IsMaMindaConvex Complex.exp f := by
  constructor
  · intro hf
    exact isMaMindaConvex_iff.mpr
      ⟨hf.isNormalizedAnalytic, fun _ hz ↦ hf.deriv_ne_zero hz, hf.isSubordinate⟩
  · intro hf
    exact ⟨hf.isSchlicht isNormalizedCaratheodory_exp, hf.isSubordinate⟩

/-- Schwarz-function representation for `Complex.IsExpConvex`: there exists a Schwarz map `ω`
such that `1 + z * deriv (deriv f) z / deriv f z = Complex.exp (ω z)` on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsExpConvex.exists_isSchwarzMap {f : ℂ → ℂ} (hf : IsExpConvex f) :
    ∃ ω : ℂ → ℂ, IsSchwarzMap ω ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        1 + z * deriv (deriv f) z / deriv f z = Complex.exp (ω z) := by
  obtain ⟨ω, hω, hsub⟩ := isSubordinate_iff.mp hf.isSubordinate
  exact ⟨ω, hω, fun z hz ↦ hsub hz⟩

/-- Positive witness: the identity map belongs to `Complex.IsExpConvex`. -/
theorem isExpConvex_id : IsExpConvex id :=
  isExpConvex_iff_isMaMindaConvex.mpr (isMaMindaConvex_id_of_map_zero_eq_one Complex.exp_zero)

/-- Negative witness: no constant function belongs to `Complex.IsExpConvex`. -/
theorem not_isExpConvex_const (c : ℂ) : ¬ IsExpConvex (fun _ ↦ c) := fun hf ↦
  not_isNormalizedAnalytic_const c hf.isNormalizedAnalytic

end ExponentialClasses

/-! ### Avkhadiev–Wirths operator, concave class $\mathcal{C}_c(A)$, and concavity radius -/

section ConcaveClass

/-- The Avkhadiev–Wirths concavity operator
$T_f(z) = \frac{2}{A - 1} \left[ \frac{A + 1}{2} \frac{1 + z}{1 - z} - 1 -
\frac{z f''(z)}{f'(z)} \right]$. -/
noncomputable def avkhadievWirthsOp (A : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (2 / ((A - 1 : ℝ) : ℂ)) *
    (((A + 1 : ℝ) / 2 : ℂ) * ((1 + z) / (1 - z)) - 1 - z * deriv (deriv f) z / deriv f z)

/-- Definitional formula for `Complex.avkhadievWirthsOp` as a function `ℂ → ℂ`. -/
theorem avkhadievWirthsOp_def (A : ℝ) (f : ℂ → ℂ) :
    avkhadievWirthsOp A f = fun z ↦
      (2 / ((A - 1 : ℝ) : ℂ)) *
        (((A + 1 : ℝ) / 2 : ℂ) * ((1 + z) / (1 - z)) - 1 - z * deriv (deriv f) z / deriv f z) :=
  by ext z; rw [avkhadievWirthsOp]

/-- Pointwise evaluation formula for `Complex.avkhadievWirthsOp`. -/
@[simp, grind =]
theorem avkhadievWirthsOp_apply (A : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    avkhadievWirthsOp A f z =
      (2 / ((A - 1 : ℝ) : ℂ)) *
        (((A + 1 : ℝ) / 2 : ℂ) * ((1 + z) / (1 - z)) - 1 - z * deriv (deriv f) z / deriv f z) :=
  by rw [avkhadievWirthsOp_def]

/-- Normalization at the origin: for `A ≠ 1`, `avkhadievWirthsOp A f 0 = 1`. -/
theorem avkhadievWirthsOp_zero {A : ℝ} (hA : A ≠ 1) (f : ℂ → ℂ) :
    avkhadievWirthsOp A f 0 = 1 := by
  have hAne : (A : ℂ) - 1 ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hA
  rw [avkhadievWirthsOp_apply]
  simp only [add_zero, sub_zero, div_one, mul_one, zero_mul, zero_div]
  push_cast
  field_simp [hAne]
  ring

/-- Real-part decomposition of `Complex.avkhadievWirthsOp` for `1 < A`, `z ∈ Metric.ball (0 : ℂ) 1`,
and `deriv f z ≠ 0`. -/
theorem re_avkhadievWirthsOp_eq {A : ℝ} (hA : 1 < A) {f : ℂ → ℂ} {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hdf : deriv f z ≠ 0) :
    (avkhadievWirthsOp A f z).re =
      (2 / (A - 1)) *
        (((A + 1) / 2) * ((1 + z) / (1 - z)).re - (1 + z * deriv (deriv f) z / deriv f z).re) := by
  have hAne : (A : ℂ) - 1 ≠ 0 := by exact_mod_cast (sub_pos.mpr hA).ne'
  have h1z : 1 - z ≠ 0 := (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp hz)).ne_zero
  have hrew : avkhadievWirthsOp A f z =
      ((2 / (A - 1) : ℝ) : ℂ) *
        ((((A + 1) / 2 : ℝ) : ℂ) * ((1 + z) / (1 - z)) -
          (1 + z * deriv (deriv f) z / deriv f z)) := by
    rw [avkhadievWirthsOp_apply]
    push_cast
    field_simp [hAne, h1z, hdf]
    ring
  rw [hrew, Complex.re_ofReal_mul, Complex.sub_re, Complex.re_ofReal_mul]

/-- The analytic concave univalent class $\mathcal{C}_c(A)$ for $A \in (1, 2]$: normalized
analytic functions with nonvanishing derivative on `Metric.ball (0 : ℂ) 1` such that
`0 < (avkhadievWirthsOp A f z).re` throughout `Metric.ball (0 : ℂ) 1`. -/
def IsConcaveAnalytic (A : ℝ) (f : ℂ → ℂ) : Prop :=
  1 < A ∧ A ≤ 2 ∧ IsNormalizedAnalytic f ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (avkhadievWirthsOp A f z).re

/-- Definitional characterization of `Complex.IsConcaveAnalytic`. -/
@[simp, grind =]
theorem isConcaveAnalytic_iff {A : ℝ} {f : ℂ → ℂ} :
    IsConcaveAnalytic A f ↔
      1 < A ∧ A ≤ 2 ∧ IsNormalizedAnalytic f ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (avkhadievWirthsOp A f z).re := Iff.rfl

/-- Parameter lower bound `1 < A` for `Complex.IsConcaveAnalytic A`. -/
theorem IsConcaveAnalytic.one_lt {A : ℝ} {f : ℂ → ℂ} (hf : IsConcaveAnalytic A f) : 1 < A :=
  hf.1

/-- Parameter upper bound `A ≤ 2` for `Complex.IsConcaveAnalytic A`. -/
theorem IsConcaveAnalytic.le_two {A : ℝ} {f : ℂ → ℂ} (hf : IsConcaveAnalytic A f) : A ≤ 2 :=
  hf.2.1

/-- Every function in `Complex.IsConcaveAnalytic A` belongs to `Complex.IsNormalizedAnalytic`. -/
theorem IsConcaveAnalytic.isNormalizedAnalytic {A : ℝ} {f : ℂ → ℂ}
    (hf : IsConcaveAnalytic A f) : IsNormalizedAnalytic f :=
  hf.2.2.1

/-- Every function in `Complex.IsConcaveAnalytic A` has nonvanishing derivative on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsConcaveAnalytic.deriv_ne_zero {A : ℝ} {f : ℂ → ℂ} (hf : IsConcaveAnalytic A f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : deriv f z ≠ 0 :=
  hf.2.2.2.1 z hz

/-- Every function in `Complex.IsConcaveAnalytic A` satisfies `0 < (avkhadievWirthsOp A f z).re`
throughout `Metric.ball (0 : ℂ) 1`. -/
theorem IsConcaveAnalytic.re_avkhadievWirthsOp_pos {A : ℝ} {f : ℂ → ℂ}
    (hf : IsConcaveAnalytic A f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    0 < (avkhadievWirthsOp A f z).re :=
  hf.2.2.2.2 z hz

/-- Membership in `Complex.IsConcaveAnalytic A` is preserved by agreement on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsConcaveAnalytic.congr {A : ℝ} {f₁ f₂ : ℂ → ℂ} (hf : IsConcaveAnalytic A f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsConcaveAnalytic A f₂ := by
  have hd1 := deriv_eqOn_of_eqOn_ball heq
  have hd2 := deriv_eqOn_of_eqOn_ball hd1
  refine ⟨hf.one_lt, hf.le_two, hf.isNormalizedAnalytic.congr heq,
    fun z hz ↦ by rw [← hd1 hz]; exact hf.deriv_ne_zero hz, fun z hz ↦ ?_⟩
  rw [avkhadievWirthsOp_apply, ← hd1 hz, ← hd2 hz]
  exact hf.re_avkhadievWirthsOp_pos hz

/-- Non-degenerate positive witness: for every `A ∈ (1, 2]`, the half-plane conformal map
`z ↦ z / (1 - z)` belongs to `Complex.IsConcaveAnalytic A`. -/
theorem isConcaveAnalytic_div_one_sub {A : ℝ} (hA1 : 1 < A) (hA2 : A ≤ 2) :
    IsConcaveAnalytic A (fun z ↦ z / (1 - z)) := by
  let g : ℂ → ℂ := fun z ↦ z / (1 - z)
  have h1z : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - z ≠ 0 := fun z hz ↦
    (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp hz)).ne_zero
  have hd1 : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt g ((1 - z) ^ 2)⁻¹ z := fun z hz ↦ by
    have dlin : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
      simpa using (hasDerivAt_id' z).const_sub (1 : ℂ)
    refine ((hasDerivAt_id' z).fun_div dlin (h1z z hz)).congr_deriv ?_
    have hne := h1z z hz
    field_simp [hne]
    ring
  have hd1_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv g z = ((1 - z) ^ 2)⁻¹ := fun z hz ↦
    (hd1 z hz).deriv
  have hd2 : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv (deriv g) z = 2 / (1 - z) ^ 3 := fun z hz ↦ by
    have hev : deriv g =ᶠ[𝓝 z] fun w ↦ ((1 - w) ^ 2)⁻¹ :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) hd1_eq
    have dlin : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
      simpa using (hasDerivAt_id' z).const_sub (1 : ℂ)
    have hpow := dlin.fun_pow 2
    have hinv := hpow.fun_inv (pow_ne_zero 2 (h1z z hz))
    rw [hev.deriv_eq, hinv.deriv]
    have hne := h1z z hz
    simp only [Nat.cast_ofNat]
    field_simp [hne]
    ring
  have hnorm : IsNormalizedAnalytic g :=
    isNormalizedAnalytic_iff.mpr
      ⟨fun z hz ↦ (hd1 z hz).differentiableAt.differentiableWithinAt,
        by simp [g], by simpa using (hd1 0 (mem_ball_self one_pos)).deriv⟩
  refine ⟨hA1, hA2, hnorm,
    fun z hz ↦ by rw [hd1_eq z hz]; exact inv_ne_zero (pow_ne_zero 2 (h1z z hz)), fun z hz ↦ ?_⟩
  have hAne : (A : ℂ) - 1 ≠ 0 := by exact_mod_cast (sub_pos.mpr hA1).ne'
  have hne := h1z z hz
  have htop : avkhadievWirthsOp A g z = (1 + z) / (1 - z) := by
    rw [avkhadievWirthsOp_apply, hd1_eq z hz, hd2 z hz]
    push_cast
    field_simp [hAne, hne]
    ring
  rw [htop]
  have hge := re_one_add_div_one_sub_ge hz
  have hpos : 0 < (1 - ‖z‖) / (1 + ‖z‖) :=
    div_pos (sub_pos.mpr (mem_ball_zero_iff.mp hz)) (by linarith [norm_nonneg z])
  exact hpos.trans_le hge

/-- Non-degenerate boundary witness at `A = 2`: the Koebe function `Complex.koebeFun` belongs to
`Complex.IsConcaveAnalytic 2`. -/
theorem isConcaveAnalytic_koebeFun : IsConcaveAnalytic 2 koebeFun := by
  have h1z : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - z ≠ 0 := fun z hz ↦
    (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp hz)).ne_zero
  have h1pz : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 + z ≠ 0 := fun z hz h0 ↦ by
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hzn : z = -1 := eq_neg_of_add_eq_zero_right h0
    rw [hzn, norm_neg, norm_one] at hz1
    exact lt_irrefl 1 hz1
  have hd1 : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt koebeFun ((1 + z) / (1 - z) ^ 3) z :=
    fun z hz ↦ by
      have dlin : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
        simpa using (hasDerivAt_id' z).const_sub (1 : ℂ)
      have hq := (hasDerivAt_id' z).fun_div (dlin.fun_pow 2) (pow_ne_zero 2 (h1z z hz))
      rw [← koebeFun_def] at hq
      refine hq.congr_deriv ?_
      have hne := h1z z hz
      simp only [Nat.cast_ofNat]
      field_simp [hne]
      ring
  have hd1_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv koebeFun z = (1 + z) / (1 - z) ^ 3 :=
    fun z hz ↦ (hd1 z hz).deriv
  have hd2 : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv (deriv koebeFun) z = (4 + 2 * z) / (1 - z) ^ 4 :=
    fun z hz ↦ by
      have hev : deriv koebeFun =ᶠ[𝓝 z] fun w ↦ (1 + w) / (1 - w) ^ 3 :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) hd1_eq
      have dnum : HasDerivAt (fun w : ℂ ↦ 1 + w) 1 z := by
        simpa using (hasDerivAt_id' z).const_add (1 : ℂ)
      have dlin : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
        simpa using (hasDerivAt_id' z).const_sub (1 : ℂ)
      have hq := dnum.fun_div (dlin.fun_pow 3) (pow_ne_zero 3 (h1z z hz))
      rw [hev.deriv_eq, hq.deriv]
      have hne := h1z z hz
      simp only [Nat.cast_ofNat]
      field_simp [hne]
      ring
  have hnorm : IsNormalizedAnalytic koebeFun :=
    isMaMindaStarlike_cayleyCaratheodoryKernel_koebeFun.isNormalizedAnalytic
  refine ⟨by norm_num, le_rfl, hnorm, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rw [hd1_eq z hz]
    exact div_ne_zero (h1pz z hz) (pow_ne_zero 3 (h1z z hz))
  · have htop : avkhadievWirthsOp 2 koebeFun z = (1 + (-z)) / (1 - (-z)) := by
      rw [avkhadievWirthsOp_apply, hd1_eq z hz, hd2 z hz]
      have hne := h1z z hz
      have hp := h1pz z hz
      push_cast
      field_simp [hne, hp]
      ring
    rw [htop]
    have hnz : -z ∈ Metric.ball (0 : ℂ) 1 := by simpa [mem_ball_zero_iff] using hz
    have hge := re_one_add_div_one_sub_ge hnz
    have hpos : 0 < (1 - ‖-z‖) / (1 + ‖-z‖) :=
      div_pos (sub_pos.mpr (mem_ball_zero_iff.mp hnz)) (by linarith [norm_nonneg (-z)])
    exact hpos.trans_le hge

/-- Negative witness: for every `A ∈ (1, 2]`, the identity map does not belong to
`Complex.IsConcaveAnalytic A`. -/
theorem not_isConcaveAnalytic_id {A : ℝ} (hA1 : 1 < A) (hA2 : A ≤ 2) :
    ¬ IsConcaveAnalytic A id := by
  intro hf
  have hmem : -(3 / 4 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    norm_num
  have hpos := hf.re_avkhadievWirthsOp_pos hmem
  have hd : deriv (id : ℂ → ℂ) = fun _ ↦ 1 := funext deriv_id
  have hAne : (A : ℂ) - 1 ≠ 0 := by exact_mod_cast (sub_pos.mpr hA1).ne'
  have hval : (avkhadievWirthsOp A id (-(3 / 4 : ℂ))).re = (A - 13) / (7 * (A - 1)) := by
    rw [avkhadievWirthsOp_apply, hd, deriv_const]
    simp only [mul_zero, zero_div, sub_zero]
    have hmob : (1 + -(3 / 4 : ℂ)) / (1 - -(3 / 4 : ℂ)) = ((1 / 7 : ℝ) : ℂ) := by norm_num
    rw [hmob]
    have hreal : (2 / ((A - 1 : ℝ) : ℂ)) * (((A + 1 : ℝ) / 2 : ℂ) * ((1 / 7 : ℝ) : ℂ) - 1) =
        (((A - 13) / (7 * (A - 1)) : ℝ) : ℂ) := by
      push_cast
      field_simp [hAne]
      ring
    rw [hreal, Complex.ofReal_re]
  rw [hval] at hpos
  have hnum : A - 13 < 0 := by linarith
  have hden : 0 < 7 * (A - 1) := by linarith
  linarith [div_neg_of_neg_of_pos hnum hden]

/-- The set of admissible concavity radii `r ∈ (0, 1]` for a family `F : Set (ℂ → ℂ)` with
respect to $\mathcal{C}_c(A)$. -/
def concaveRadiusAdmissible (A : ℝ) (F : Set (ℂ → ℂ)) : Set ℝ :=
  {r : ℝ | 0 < r ∧ r ≤ 1 ∧ ∀ f ∈ F, ∀ z ∈ Metric.ball (0 : ℂ) r,
    deriv f z ≠ 0 ∧ 0 < (avkhadievWirthsOp A f z).re}

/-- Definitional formula for `Complex.concaveRadiusAdmissible`. -/
theorem concaveRadiusAdmissible_def (A : ℝ) (F : Set (ℂ → ℂ)) :
    concaveRadiusAdmissible A F =
      {r : ℝ | 0 < r ∧ r ≤ 1 ∧ ∀ f ∈ F, ∀ z ∈ Metric.ball (0 : ℂ) r,
        deriv f z ≠ 0 ∧ 0 < (avkhadievWirthsOp A f z).re} := by rw [concaveRadiusAdmissible]

/-- Membership characterization for `Complex.concaveRadiusAdmissible`. -/
@[simp, grind =]
theorem mem_concaveRadiusAdmissible_iff {A : ℝ} {F : Set (ℂ → ℂ)} {r : ℝ} :
    r ∈ concaveRadiusAdmissible A F ↔
      0 < r ∧ r ≤ 1 ∧ ∀ f ∈ F, ∀ z ∈ Metric.ball (0 : ℂ) r,
        deriv f z ≠ 0 ∧ 0 < (avkhadievWirthsOp A f z).re := by
  rw [concaveRadiusAdmissible_def]; rfl

/-- Predicate expressing that `R` is the radius of concavity of a family `F : Set (ℂ → ℂ)` with
respect to $\mathcal{C}_c(A)$, namely the greatest element of `Complex.concaveRadiusAdmissible A F`.
-/
def IsConcavityRadius (A : ℝ) (F : Set (ℂ → ℂ)) (R : ℝ) : Prop :=
  IsGreatest (concaveRadiusAdmissible A F) R

/-- Definitional characterization of `Complex.IsConcavityRadius`. -/
theorem isConcavityRadius_def {A : ℝ} {F : Set (ℂ → ℂ)} {R : ℝ} :
    IsConcavityRadius A F R ↔ IsGreatest (concaveRadiusAdmissible A F) R := Iff.rfl

/-- Unpacked characterization of `Complex.IsConcavityRadius`. -/
@[simp, grind =]
theorem isConcavityRadius_iff {A : ℝ} {F : Set (ℂ → ℂ)} {R : ℝ} :
    IsConcavityRadius A F R ↔
      R ∈ concaveRadiusAdmissible A F ∧ ∀ r ∈ concaveRadiusAdmissible A F, r ≤ R := Iff.rfl

/-- The radius of concavity $R_{\mathcal{F}, \mathcal{C}_c(A)}$ defined as the supremum of
`Complex.concaveRadiusAdmissible A F`. -/
noncomputable def radiusOfConcavity (A : ℝ) (F : Set (ℂ → ℂ)) : ℝ :=
  sSup (concaveRadiusAdmissible A F)

/-- Definitional formula for `Complex.radiusOfConcavity`. -/
theorem radiusOfConcavity_def (A : ℝ) (F : Set (ℂ → ℂ)) :
    radiusOfConcavity A F = sSup (concaveRadiusAdmissible A F) := by rw [radiusOfConcavity]

/-- Whenever `R` satisfies `Complex.IsConcavityRadius A F R`, `radiusOfConcavity A F = R`. -/
theorem IsConcavityRadius.radiusOfConcavity_eq {A : ℝ} {F : Set (ℂ → ℂ)} {R : ℝ}
    (hR : IsConcavityRadius A F R) : radiusOfConcavity A F = R := by
  rw [radiusOfConcavity_def]; exact hR.csSup_eq

/-- Every radius of concavity `R` satisfying `Complex.IsConcavityRadius A F R` lies in `(0, 1]`. -/
theorem IsConcavityRadius.mem_Ioc {A : ℝ} {F : Set (ℂ → ℂ)} {R : ℝ}
    (hR : IsConcavityRadius A F R) : R ∈ Set.Ioc (0 : ℝ) 1 :=
  ⟨hR.1.1, hR.1.2.1⟩

end ConcaveClass

/-! ### Exponential Schwarz estimates and Dieudonné inequalities -/

section AuxiliaryEstimates

/-- Modulus bounds for `Complex.exp (ω z)` along a Schwarz map `ω`: for `r < 1` and `‖z‖ = r`,
`Real.exp (-r) ≤ ‖Complex.exp (ω z)‖ ≤ Real.exp r`. -/
theorem exp_schwarz_norm_bounds {ω : ℂ → ℂ} (hω : IsSchwarzMap ω) {r : ℝ} {z : ℂ}
    (hr : r < 1) (hz : ‖z‖ = r) :
    Real.exp (-r) ≤ ‖Complex.exp (ω z)‖ ∧ ‖Complex.exp (ω z)‖ ≤ Real.exp r := by
  rw [← hz]
  exact norm_exp_comp_schwarz_bounds hω (by rw [mem_ball_zero_iff, hz]; exact hr)

/-- Real-part lower bound for `Complex.exp (ω z)` along a Schwarz map `ω`: for `r < 1` and
`‖z‖ = r`, `Real.exp (-r) * Real.cos r ≤ (Complex.exp (ω z)).re`. -/
theorem re_exp_schwarz_ge {ω : ℂ → ℂ} (hω : IsSchwarzMap ω) {r : ℝ} {z : ℂ}
    (hr : r < 1) (hz : ‖z‖ = r) :
    Real.exp (-r) * Real.cos r ≤ (Complex.exp (ω z)).re := by
  rw [← hz]
  exact re_exp_comp_schwarz_ge hω (by rw [mem_ball_zero_iff, hz]; exact hr)

/-- Dieudonné's lemma for a Schwarz map `ω`: for `r < 1` and `‖z‖ = r`,
`‖z * deriv ω z - ω z‖ ≤ (r ^ 2 - ‖ω z‖ ^ 2) / (1 - r ^ 2)`. -/
theorem dieudonne_norm_le {ω : ℂ → ℂ} (hω : IsSchwarzMap ω) {r : ℝ} {z : ℂ}
    (hr : r < 1) (hz : ‖z‖ = r) :
    ‖z * deriv ω z - ω z‖ ≤ (r ^ 2 - ‖ω z‖ ^ 2) / (1 - r ^ 2) :=
  hω.norm_mul_deriv_sub_le_of_eq hr hz

/-- Coordinate form of Dieudonné's lemma for a Schwarz map `ω`: when `‖z‖ = r < 1` and
`ω z = u + v * I`, `‖z * deriv ω z - (u + v * I)‖ ≤ (r ^ 2 - (u ^ 2 + v ^ 2)) / (1 - r ^ 2)`. -/
theorem dieudonne_norm_re_im_le {ω : ℂ → ℂ} (hω : IsSchwarzMap ω) {r u v : ℝ} {z : ℂ}
    (hr : r < 1) (hz : ‖z‖ = r) (hu : (ω z).re = u) (hv : (ω z).im = v) :
    ‖z * deriv ω z - (u + v * I)‖ ≤ (r ^ 2 - (u ^ 2 + v ^ 2)) / (1 - r ^ 2) := by
  have hω_eq : (u : ℂ) + (v : ℂ) * I = ω z := by
    rw [← hu, ← hv, Complex.re_add_im]
  have hnorm_sq : ‖ω z‖ ^ 2 = u ^ 2 + v ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hu, hv, sq, sq]
  rw [hω_eq, ← hnorm_sq]
  exact dieudonne_norm_le hω hr hz

end AuxiliaryEstimates

/-! ### Transcendental boundary equations $\Phi_1, \Phi_2$ and unique concavity thresholds -/

section BoundaryEquations

/-- The boundary function $\Phi_1(r) = \frac{A + 1}{2} \frac{1 - r}{1 + r} - e^r - r$ whose
unique root in `(0, 1)` gives the concavity radius of $\mathcal{S}_e^*$ with respect to
$\mathcal{C}_c(A)$. -/
noncomputable def expStarlikePhi (A r : ℝ) : ℝ :=
  ((A + 1) / 2) * ((1 - r) / (1 + r)) - Real.exp r - r

/-- The boundary function $\Phi_2(r) = \frac{A + 1}{2} \frac{1 - r}{1 + r} - e^r$ whose unique
root in `(0, 1)` gives the concavity radius of $\mathcal{C}_e$ with respect to $\mathcal{C}_c(A)$.
-/
noncomputable def expConvexPhi (A r : ℝ) : ℝ :=
  ((A + 1) / 2) * ((1 - r) / (1 + r)) - Real.exp r

/-- Definitional formula for `Complex.expStarlikePhi`. -/
theorem expStarlikePhi_def (A r : ℝ) :
    expStarlikePhi A r = ((A + 1) / 2) * ((1 - r) / (1 + r)) - Real.exp r - r := by
  rw [expStarlikePhi]

/-- Definitional formula for `Complex.expConvexPhi`. -/
theorem expConvexPhi_def (A r : ℝ) :
    expConvexPhi A r = ((A + 1) / 2) * ((1 - r) / (1 + r)) - Real.exp r := by rw [expConvexPhi]

/-- Continuity of `Complex.expConvexPhi A` on `[0, ∞)`. -/
theorem continuousOn_expConvexPhi (A : ℝ) : ContinuousOn (expConvexPhi A) (Set.Ici 0) := by
  have hmob : ContinuousOn (fun r : ℝ ↦ (1 - r) / (1 + r)) (Set.Ici 0) :=
    (continuousOn_const.sub continuousOn_id).div (continuousOn_const.add continuousOn_id)
      fun r hr ↦ by linarith [Set.mem_Ici.mp hr]
  exact ((continuousOn_const.mul hmob).sub Real.continuous_exp.continuousOn).congr
    fun _ _ ↦ (expConvexPhi_def A _).symm

/-- Continuity of `Complex.expStarlikePhi A` on `[0, ∞)`. -/
theorem continuousOn_expStarlikePhi (A : ℝ) : ContinuousOn (expStarlikePhi A) (Set.Ici 0) :=
  ((continuousOn_expConvexPhi A).sub continuousOn_id).congr fun r _ ↦ by
    change expConvexPhi A r - r = expStarlikePhi A r
    rw [expStarlikePhi_def, expConvexPhi_def]

/-- Derivative of `Complex.expConvexPhi A` wherever `1 + r ≠ 0`:
$\Phi_2'(r) = -\frac{A + 1}{(1 + r)^2} - e^r$. -/
theorem hasDerivAt_expConvexPhi (A : ℝ) {r : ℝ} (hr : 1 + r ≠ 0) :
    HasDerivAt (expConvexPhi A) (-((A + 1) / (1 + r) ^ 2) - Real.exp r) r := by
  have hnum : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) r := by
    simpa using (hasDerivAt_id r).const_sub (1 : ℝ)
  have hden : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 r := by
    simpa using (hasDerivAt_id r).const_add (1 : ℝ)
  have hq : HasDerivAt (fun x : ℝ ↦ (1 - x) / (1 + x)) (-2 / (1 + r) ^ 2) r := by
    refine (hnum.div hden hr).congr_deriv ?_
    ring
  have hm := (hq.const_mul ((A + 1) / 2)).fun_sub (Real.hasDerivAt_exp r)
  refine (hm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦
    (expConvexPhi_def A x).symm)).congr_deriv ?_
  ring

/-- Derivative of `Complex.expStarlikePhi A` wherever `1 + r ≠ 0`:
$\Phi_1'(r) = -\frac{A + 1}{(1 + r)^2} - e^r - 1$. -/
theorem hasDerivAt_expStarlikePhi (A : ℝ) {r : ℝ} (hr : 1 + r ≠ 0) :
    HasDerivAt (expStarlikePhi A) (-((A + 1) / (1 + r) ^ 2) - Real.exp r - 1) r :=
  ((hasDerivAt_expConvexPhi A hr).fun_sub (hasDerivAt_id r)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ by
      change expConvexPhi A x - x = expStarlikePhi A x
      rw [expStarlikePhi_def, expConvexPhi_def])

/-- For `1 < A`, `Complex.expConvexPhi A` is strictly decreasing on `[0, ∞)`. -/
theorem strictAntiOn_expConvexPhi {A : ℝ} (hA : 1 < A) :
    StrictAntiOn (expConvexPhi A) (Set.Ici 0) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have h1r₁ : 0 < 1 + r₁ := by linarith [Set.mem_Ici.mp hr₁]
  have h1r₂ : 0 < 1 + r₂ := by linarith [Set.mem_Ici.mp hr₂]
  have hmob : (1 - r₂) / (1 + r₂) < (1 - r₁) / (1 + r₁) := by
    rw [div_lt_div_iff₀ h1r₂ h1r₁]
    linarith
  have hApos : 0 < (A + 1) / 2 := by linarith
  have hexp : Real.exp r₁ < Real.exp r₂ := Real.exp_lt_exp.mpr hlt
  rw [expConvexPhi_def, expConvexPhi_def]
  nlinarith

/-- For `1 < A`, `Complex.expStarlikePhi A` is strictly decreasing on `[0, ∞)`. -/
theorem strictAntiOn_expStarlikePhi {A : ℝ} (hA : 1 < A) :
    StrictAntiOn (expStarlikePhi A) (Set.Ici 0) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have hanti := strictAntiOn_expConvexPhi hA hr₁ hr₂ hlt
  rw [expStarlikePhi_def, expStarlikePhi_def]
  rw [expConvexPhi_def, expConvexPhi_def] at hanti
  linarith

/-- Evaluation of `Complex.expStarlikePhi A` at `0`: `expStarlikePhi A 0 = (A - 1) / 2`. -/
theorem expStarlikePhi_zero (A : ℝ) : expStarlikePhi A 0 = (A - 1) / 2 := by
  rw [expStarlikePhi_def]; norm_num; ring

/-- Evaluation of `Complex.expStarlikePhi A` at `1`: `expStarlikePhi A 1 = -(Real.exp 1 + 1)`. -/
theorem expStarlikePhi_one (A : ℝ) : expStarlikePhi A 1 = -(Real.exp 1 + 1) := by
  rw [expStarlikePhi_def]; ring

/-- For `A ≤ 2`, `Complex.expStarlikePhi A (1 / 4) < 0`. -/
theorem expStarlikePhi_quarter_neg {A : ℝ} (hA : A ≤ 2) : expStarlikePhi A (1 / 4) < 0 := by
  have hexp : (5 / 4 : ℝ) < Real.exp (1 / 4) := by
    linarith [Real.add_one_lt_exp (by norm_num : (1 / 4 : ℝ) ≠ 0)]
  rw [expStarlikePhi_def]
  have hlin : ((A + 1) / 2) * ((1 - 1 / 4) / (1 + 1 / 4)) ≤ 9 / 10 := by linarith
  linarith

/-- Evaluation of `Complex.expConvexPhi A` at `0`: `expConvexPhi A 0 = (A - 1) / 2`. -/
theorem expConvexPhi_zero (A : ℝ) : expConvexPhi A 0 = (A - 1) / 2 := by
  rw [expConvexPhi_def]; norm_num; ring

/-- Evaluation of `Complex.expConvexPhi A` at `1`: `expConvexPhi A 1 = -Real.exp 1`. -/
theorem expConvexPhi_one (A : ℝ) : expConvexPhi A 1 = -Real.exp 1 := by
  rw [expConvexPhi_def]; ring

/-- For `A ≤ 2`, `Complex.expConvexPhi A (1 / 4) < 0`. -/
theorem expConvexPhi_quarter_neg {A : ℝ} (hA : A ≤ 2) : expConvexPhi A (1 / 4) < 0 := by
  have hexp : (5 / 4 : ℝ) < Real.exp (1 / 4) := by
    linarith [Real.add_one_lt_exp (by norm_num : (1 / 4 : ℝ) ≠ 0)]
  rw [expConvexPhi_def]
  have hlin : ((A + 1) / 2) * ((1 - 1 / 4) / (1 + 1 / 4)) ≤ 9 / 10 := by linarith
  linarith

private lemma existsUnique_root_of_strictAntiOn {Φ : ℝ → ℝ} (hcont : ContinuousOn Φ (Set.Ici 0))
    (hanti : StrictAntiOn Φ (Set.Ici 0)) (h0 : 0 < Φ 0) (h1 : Φ 1 < 0) :
    ∃! r : ℝ, r ∈ Set.Ioo (0 : ℝ) 1 ∧ Φ r = 0 := by
  obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc' zero_le_one
    (hcont.mono Set.Icc_subset_Ici_self) ⟨h1.le, h0.le⟩
  have hr0 : r ≠ 0 := fun h ↦ by rw [h] at hr_eq; linarith
  have hr1 : r ≠ 1 := fun h ↦ by rw [h] at hr_eq; linarith
  refine ⟨r, ⟨⟨lt_of_le_of_ne hr_mem.1 (Ne.symm hr0), lt_of_le_of_ne hr_mem.2 hr1⟩, hr_eq⟩, ?_⟩
  rintro r' ⟨hr'_mem, hr'_eq⟩
  exact hanti.injOn hr'_mem.1.le hr_mem.1 (hr'_eq.trans hr_eq.symm)

/-- For every `1 < A`, `Complex.expStarlikePhi A` has a unique root in `(0, 1)`. -/
theorem existsUnique_root_expStarlikePhi {A : ℝ} (hA : 1 < A) :
    ∃! r : ℝ, r ∈ Set.Ioo (0 : ℝ) 1 ∧ expStarlikePhi A r = 0 :=
  existsUnique_root_of_strictAntiOn (continuousOn_expStarlikePhi A) (strictAntiOn_expStarlikePhi hA)
    (by rw [expStarlikePhi_zero]; linarith) (by rw [expStarlikePhi_one]; linarith [Real.exp_pos 1])

/-- For every `1 < A`, `Complex.expConvexPhi A` has a unique root in `(0, 1)`. -/
theorem existsUnique_root_expConvexPhi {A : ℝ} (hA : 1 < A) :
    ∃! r : ℝ, r ∈ Set.Ioo (0 : ℝ) 1 ∧ expConvexPhi A r = 0 :=
  existsUnique_root_of_strictAntiOn (continuousOn_expConvexPhi A) (strictAntiOn_expConvexPhi hA)
    (by rw [expConvexPhi_zero]; linarith) (by rw [expConvexPhi_one]; linarith [Real.exp_pos 1])

/-- The canonical concavity radius threshold for $\mathcal{S}_e^*$ with respect to
$\mathcal{C}_c(A)$, defined for `1 < A` as the unique root of `Complex.expStarlikePhi A` in
`(0, 1)` (and `0` otherwise). -/
noncomputable def expStarlikeConcavityRadius (A : ℝ) : ℝ := by
  classical
  exact if h : 1 < A then Classical.choose (existsUnique_root_expStarlikePhi h).exists else 0

/-- Definitional formula for `Complex.expStarlikeConcavityRadius`. -/
theorem expStarlikeConcavityRadius_def (A : ℝ) :
    expStarlikeConcavityRadius A =
      by classical exact if h : 1 < A then
        Classical.choose (existsUnique_root_expStarlikePhi h).exists else 0 := by
  rw [expStarlikeConcavityRadius]

private lemma expStarlikeConcavityRadius_spec {A : ℝ} (hA : 1 < A) :
    expStarlikeConcavityRadius A ∈ Set.Ioo (0 : ℝ) 1 ∧
      expStarlikePhi A (expStarlikeConcavityRadius A) = 0 := by
  classical
  have h := Classical.choose_spec (existsUnique_root_expStarlikePhi hA).exists
  simpa [expStarlikeConcavityRadius_def, hA] using h

/-- For `1 < A`, `Complex.expStarlikeConcavityRadius A` lies in `(0, 1)`. -/
theorem expStarlikeConcavityRadius_mem_Ioo {A : ℝ} (hA : 1 < A) :
    expStarlikeConcavityRadius A ∈ Set.Ioo (0 : ℝ) 1 := (expStarlikeConcavityRadius_spec hA).1

/-- For `1 < A`, `Complex.expStarlikeConcavityRadius A` is a root of `Complex.expStarlikePhi A`. -/
theorem expStarlikeConcavityRadius_phi_eq_zero {A : ℝ} (hA : 1 < A) :
    expStarlikePhi A (expStarlikeConcavityRadius A) = 0 := (expStarlikeConcavityRadius_spec hA).2

/-- Uniqueness characterization: for `1 < A`, any `0 ≤ r` satisfying `expStarlikePhi A r = 0`
equals `Complex.expStarlikeConcavityRadius A`. -/
theorem expStarlikeConcavityRadius_eq_of_eq_zero {A r : ℝ} (hA : 1 < A) (hr0 : 0 ≤ r)
    (hphi : expStarlikePhi A r = 0) : expStarlikeConcavityRadius A = r :=
  (strictAntiOn_expStarlikePhi hA).injOn (expStarlikeConcavityRadius_mem_Ioo hA).1.le hr0
    ((expStarlikeConcavityRadius_phi_eq_zero hA).trans hphi.symm)

/-- For `1 < A` and `0 ≤ r < expStarlikeConcavityRadius A`, `0 < expStarlikePhi A r`. -/
theorem expStarlikeConcavityRadius_pos_of_lt {A r : ℝ} (hA : 1 < A) (hr0 : 0 ≤ r)
    (hr : r < expStarlikeConcavityRadius A) : 0 < expStarlikePhi A r := by
  rw [← expStarlikeConcavityRadius_phi_eq_zero hA]
  exact strictAntiOn_expStarlikePhi hA hr0 (expStarlikeConcavityRadius_mem_Ioo hA).1.le hr

/-- For `1 < A` and `expStarlikeConcavityRadius A < r`, `expStarlikePhi A r < 0`. -/
theorem expStarlikeConcavityRadius_neg_of_gt {A r : ℝ} (hA : 1 < A)
    (hr : expStarlikeConcavityRadius A < r) : expStarlikePhi A r < 0 := by
  have hpos := (expStarlikeConcavityRadius_mem_Ioo hA).1
  rw [← expStarlikeConcavityRadius_phi_eq_zero hA]
  exact strictAntiOn_expStarlikePhi hA hpos.le (hpos.le.trans hr.le) hr

/-- For `1 < A ≤ 2`, `Complex.expStarlikeConcavityRadius A < 1 / 4`. -/
theorem expStarlikeConcavityRadius_lt_quarter {A : ℝ} (hA1 : 1 < A) (hA2 : A ≤ 2) :
    expStarlikeConcavityRadius A < 1 / 4 := by
  have hlt : expStarlikePhi A (1 / 4) < expStarlikePhi A (expStarlikeConcavityRadius A) := by
    rw [expStarlikeConcavityRadius_phi_eq_zero hA1]; exact expStarlikePhi_quarter_neg hA2
  exact ((strictAntiOn_expStarlikePhi hA1).lt_iff_gt (by norm_num)
    (expStarlikeConcavityRadius_mem_Ioo hA1).1.le).mp hlt

/-- The canonical concavity radius threshold for $\mathcal{C}_e$ with respect to $\mathcal{C}_c(A)$,
defined for `1 < A` as the unique root of `Complex.expConvexPhi A` in `(0, 1)` (and `0`
otherwise). -/
noncomputable def expConvexConcavityRadius (A : ℝ) : ℝ := by
  classical
  exact if h : 1 < A then Classical.choose (existsUnique_root_expConvexPhi h).exists else 0

/-- Definitional formula for `Complex.expConvexConcavityRadius`. -/
theorem expConvexConcavityRadius_def (A : ℝ) :
    expConvexConcavityRadius A =
      by classical exact if h : 1 < A then
        Classical.choose (existsUnique_root_expConvexPhi h).exists else 0 := by
  rw [expConvexConcavityRadius]

private lemma expConvexConcavityRadius_spec {A : ℝ} (hA : 1 < A) :
    expConvexConcavityRadius A ∈ Set.Ioo (0 : ℝ) 1 ∧
      expConvexPhi A (expConvexConcavityRadius A) = 0 := by
  classical
  have h := Classical.choose_spec (existsUnique_root_expConvexPhi hA).exists
  simpa [expConvexConcavityRadius_def, hA] using h

/-- For `1 < A`, `Complex.expConvexConcavityRadius A` lies in `(0, 1)`. -/
theorem expConvexConcavityRadius_mem_Ioo {A : ℝ} (hA : 1 < A) :
    expConvexConcavityRadius A ∈ Set.Ioo (0 : ℝ) 1 := (expConvexConcavityRadius_spec hA).1

/-- For `1 < A`, `Complex.expConvexConcavityRadius A` is a root of `Complex.expConvexPhi A`. -/
theorem expConvexConcavityRadius_phi_eq_zero {A : ℝ} (hA : 1 < A) :
    expConvexPhi A (expConvexConcavityRadius A) = 0 := (expConvexConcavityRadius_spec hA).2

/-- Uniqueness characterization: for `1 < A`, any `0 ≤ r` satisfying `expConvexPhi A r = 0`
equals `Complex.expConvexConcavityRadius A`. -/
theorem expConvexConcavityRadius_eq_of_eq_zero {A r : ℝ} (hA : 1 < A) (hr0 : 0 ≤ r)
    (hphi : expConvexPhi A r = 0) : expConvexConcavityRadius A = r :=
  (strictAntiOn_expConvexPhi hA).injOn (expConvexConcavityRadius_mem_Ioo hA).1.le hr0
    ((expConvexConcavityRadius_phi_eq_zero hA).trans hphi.symm)

/-- For `1 < A` and `0 ≤ r < expConvexConcavityRadius A`, `0 < expConvexPhi A r`. -/
theorem expConvexConcavityRadius_pos_of_lt {A r : ℝ} (hA : 1 < A) (hr0 : 0 ≤ r)
    (hr : r < expConvexConcavityRadius A) : 0 < expConvexPhi A r := by
  rw [← expConvexConcavityRadius_phi_eq_zero hA]
  exact strictAntiOn_expConvexPhi hA hr0 (expConvexConcavityRadius_mem_Ioo hA).1.le hr

/-- For `1 < A` and `expConvexConcavityRadius A < r`, `expConvexPhi A r < 0`. -/
theorem expConvexConcavityRadius_neg_of_gt {A r : ℝ} (hA : 1 < A)
    (hr : expConvexConcavityRadius A < r) : expConvexPhi A r < 0 := by
  have hpos := (expConvexConcavityRadius_mem_Ioo hA).1
  rw [← expConvexConcavityRadius_phi_eq_zero hA]
  exact strictAntiOn_expConvexPhi hA hpos.le (hpos.le.trans hr.le) hr

/-- For `1 < A ≤ 2`, `Complex.expConvexConcavityRadius A < 1 / 4`. -/
theorem expConvexConcavityRadius_lt_quarter {A : ℝ} (hA1 : 1 < A) (hA2 : A ≤ 2) :
    expConvexConcavityRadius A < 1 / 4 := by
  have hlt : expConvexPhi A (1 / 4) < expConvexPhi A (expConvexConcavityRadius A) := by
    rw [expConvexConcavityRadius_phi_eq_zero hA1]; exact expConvexPhi_quarter_neg hA2
  exact ((strictAntiOn_expConvexPhi hA1).lt_iff_gt (by norm_num)
    (expConvexConcavityRadius_mem_Ioo hA1).1.le).mp hlt

end BoundaryEquations

end Complex
