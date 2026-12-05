module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhittin Evren Aydin, Rafael Lopez,
   "Curvatures of curves in $\mathbb{R}^{2}$ endowed with a canonical linear connection",
   arXiv:2606.26864, https://arxiv.org/abs/2606.26864. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Connected.Basic
public import Papers.arxiv_2606_26864.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Tangential Curvature of Plane Curves

Formalization of Section 3 of Muhittin Evren Aydin and Rafael López, *Curvatures of curves in
$\mathbb{R}^{2}$ endowed with a canonical linear connection* (`arXiv:2606.26864`), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_26864.tangentialCurvature_eq_zero_iff_line_normal`: characterization of
  unit-speed curves with identically vanishing tangential curvature in the non-metric regime as
  straight lines normal to $W$, together with `prop31_single_sign_counterexample` showing both
  orientations $\pm s$ are required.
* `Papers.arxiv_2606_26864.tangentialCurvature_eq_integral_form`: necessary integral
  representation for unit-speed curves with prescribed tangential curvature $k$, together with
  `thm32_minus_first_coord_counterexample` showing the first coordinate requires a plus sign.
* `Papers.arxiv_2606_26864.existsUnique_local_curve_with_tangentialCurvature`: local existence and
  uniqueness via Picard–Lindelöf for general $C^1$ position-dependent connection coefficients
  $m, n$.
* `Papers.arxiv_2606_26864.exists_curve_with_tangentialCurvature_of_add_const`: global quadrature
  construction when $m + n = \lambda \neq 0$ is constant.
* `Papers.arxiv_2606_26864.const_tangentialCurvature_integral_form` and
  `const_tangentialCurvature_frenetCurvature_eq_zero_iff`: classification of curves with nonzero
  constant tangential curvature and equivalence of $\kappa = 0$ with constancy of $m + n$ along the
  curve.
* `Papers.arxiv_2606_26864.example34Curve`, `example34Curve_isUnitSpeedOn`,
  `example34Curve_tangentialCurvature`, and
  `example34Curve_rot_pi_div_four_not_const_tangentialCurvature`: explicit curve with $\kappa_t = 1$
  for $m + n = e^x$ and failure of rotational invariance under $R_{\pi/4}$.
* `Papers.arxiv_2606_26864.tangentialCurvature_eq_frenetCurvature_iff` and
  `tangentialCurvature_eq_frenetCurvature_angle_iff`: characterization of when tangential curvature
  coincides with Euclidean Frenet curvature.
* `Papers.arxiv_2606_26864.circle_const_tangentialCurvature_iff` and
  `circle_const_tangentialCurvature_sq_iff`: characterization of when a circle of radius $R > 0$
  has constant tangential curvature $\kappa_t = c \neq 0$.

## Source correspondence

* Proposition 3.1: `tangentialCurvature_eq_zero_iff_line_normal`,
  `prop31_single_sign_counterexample`.
* Theorem 3.2 (`\label{t32}`, `\eqref{e4}`): `tangentialCurvature_eq_integral_form`,
  `existsUnique_local_curve_with_tangentialCurvature`,
  `exists_curve_with_tangentialCurvature_of_add_const`, `thm32_minus_first_coord_counterexample`.
* Corollary 3.3 (`\label{co34}`, `\eqref{e10}`): `const_tangentialCurvature_integral_form`,
  `const_tangentialCurvature_frenetCurvature_eq_zero_iff`.
* Example 3.4 (`\label{ex34}`, `\eqref{constex}`) & Remark 3.5: `example34Curve`,
  `example34Curve_isUnitSpeedOn`, `example34Curve_tangentialCurvature`,
  `example34Curve_rot_pi_div_four_not_const_tangentialCurvature`.
* Corollary 3.6 (`\eqref{ii}`, `\eqref{ii2}`): `tangentialCurvature_eq_frenetCurvature_iff`,
  `tangentialCurvature_eq_frenetCurvature_angle_iff`.
* Proposition 3.7 (`\eqref{e11}`): `circle_const_tangentialCurvature_iff`,
  `circle_const_tangentialCurvature_sq_iff`.
-/

@[expose] public section

noncomputable section

open scoped Interval RealInnerProductSpace

namespace Papers.arxiv_2606_26864

/-! ### Frame and Continuity Helpers -/

private theorem rot2_vec2_eq_smul_add (θ₀ a b : ℝ) :
    rot2 θ₀ (vec2 a b) = a • dirVec θ₀ + b • rot90 (dirVec θ₀) := by
  ext i
  fin_cases i
  · simp
    ring
  · simp
    ring

private theorem inner_dirVec_rot2_vec2 (θ₀ a b : ℝ) :
    ⟪dirVec θ₀, rot2 θ₀ (vec2 a b)⟫ = a := by
  rw [rot2_vec2_eq_smul_add, inner_add_right, inner_smul_right, inner_smul_right,
    inner_dirVec_self, inner_self_rot90]
  ring

private theorem inner_rot90_dirVec_rot2_vec2 (θ₀ a b : ℝ) :
    ⟪rot90 (dirVec θ₀), rot2 θ₀ (vec2 a b)⟫ = b := by
  rw [rot2_vec2_eq_smul_add, inner_add_right, inner_smul_right, inner_smul_right,
    inner_rot90_self, inner_rot90_rot90, inner_dirVec_self]
  ring

private theorem inner_dirVec_rot90_rot2_vec2 (θ₀ a b : ℝ) :
    ⟪dirVec θ₀, rot90 (rot2 θ₀ (vec2 a b))⟫ = -b := by
  rw [rot2_vec2_eq_smul_add, rot90_add, rot90_smul, rot90_smul, rot90_rot90,
    inner_add_right, inner_smul_right, inner_smul_right, inner_self_rot90,
    inner_neg_right, inner_dirVec_self]
  ring

private theorem norm_rot2_vec2_unit {θ₀ a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    ‖rot2 θ₀ (vec2 a b)‖ = 1 := by
  rw [norm_rot2, norm_eq_one_iff_coord]
  simpa using hab

private def rot2CLM (θ₀ : ℝ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := rot2 θ₀
      map_add' := fun u v ↦ by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun c v ↦ by
        ext i
        fin_cases i <;> simp <;> ring }

@[simp]
private theorem rot2CLM_apply (θ₀ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    rot2CLM θ₀ v = rot2 θ₀ v := rfl

private theorem isConst_of_preconnected_sq_eq_one {I : Set ℝ} {g : ℝ → ℝ}
    (hI_conn : IsPreconnected I) (hg_cont : ContinuousOn g I)
    (hg_sq : ∀ s ∈ I, g s ^ 2 = 1) {s₀ s : ℝ} (hs₀ : s₀ ∈ I) (hs : s ∈ I) :
    g s = g s₀ := by
  have h0 : g s₀ = 1 ∨ g s₀ = -1 := sq_eq_one_iff.mp (hg_sq s₀ hs₀)
  have hs1 : g s = 1 ∨ g s = -1 := sq_eq_one_iff.mp (hg_sq s hs)
  rcases h0 with h0 | h0 <;> rcases hs1 with hs1 | hs1
  · rw [hs1, h0]
  · exfalso
    have h0_mem : (0 : ℝ) ∈ Set.Icc (g s) (g s₀) := by
      rw [hs1, h0]
      exact ⟨by norm_num, by norm_num⟩
    obtain ⟨s₁, hs₁I, hs₁0⟩ := hI_conn.intermediate_value hs hs₀ hg_cont h0_mem
    have hsq1 := hg_sq s₁ hs₁I
    rw [hs₁0] at hsq1
    norm_num at hsq1
  · exfalso
    have h0_mem : (0 : ℝ) ∈ Set.Icc (g s₀) (g s) := by
      rw [hs1, h0]
      exact ⟨by norm_num, by norm_num⟩
    obtain ⟨s₁, hs₁I, hs₁0⟩ := hI_conn.intermediate_value hs₀ hs hg_cont h0_mem
    have hsq1 := hg_sq s₁ hs₁I
    rw [hs₁0] at hsq1
    norm_num at hsq1
  · rw [hs1, h0]

private theorem continuousOn_unitTangent_of_contDiffOn {I : Set ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hI : IsOpen I) (hγ : ContDiffOn ℝ 1 γ I) :
    ContinuousOn (unitTangent γ) I :=
  (hγ.deriv_of_isOpen hI (show (0 : WithTop ℕ∞) + 1 ≤ 1 by norm_num)).continuousOn

private theorem differentiableOn_of_contDiffOn_one {I : Set ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : ContDiffOn ℝ 1 γ I) :
    DifferentiableOn ℝ γ I :=
  hγ.differentiableOn one_ne_zero

private theorem contDiffOn_one_of_hasDerivAt {I : Set ℝ}
    {γ g : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hI : IsOpen I) (hγ : ∀ t ∈ I, HasDerivAt γ (g t) t) (hg : ContinuousOn g I) :
    ContDiffOn ℝ 1 γ I := by
  have hlin_eq :
      (fun t ↦ ContinuousLinearMap.toSpanSingleton ℝ (g t)) =
        fun t ↦ ContinuousLinearMap.smulRightL ℝ ℝ (EuclideanSpace ℝ (Fin 2)) 1 (g t) := by
    ext t x
    simp
  have hfderiv_cont :
      ContinuousOn (fun t ↦ ContinuousLinearMap.toSpanSingleton ℝ (g t)) I := by
    rw [hlin_eq]
    exact (ContinuousLinearMap.smulRightL ℝ ℝ
      (EuclideanSpace ℝ (Fin 2)) 1).continuous.comp_continuousOn hg
  intro s hs
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num,
    contDiffWithinAt_succ_iff_hasFDerivWithinAt (by norm_num)]
  refine ⟨I, nhdsWithin_le_nhds (hI.mem_nhds hs), nofun,
    fun t ↦ ContinuousLinearMap.toSpanSingleton ℝ (g t),
    fun t ht ↦ (hγ t ht).hasFDerivAt.hasFDerivWithinAt,
    (contDiffWithinAt_zero hs).mpr
      ⟨I, self_mem_nhdsWithin, hfderiv_cont.mono Set.inter_subset_left⟩⟩

private theorem rot2_zero_vec (θ₀ : ℝ) : rot2 θ₀ 0 = 0 := by
  ext i
  fin_cases i <;> simp

private theorem real_sign_mul_abs (x : ℝ) : Real.sign x * |x| = x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx, abs_of_neg hx]
    ring
  · simp
  · rw [Real.sign_of_pos hx, abs_of_pos hx, one_mul]

/-! ### Curves with Vanishing Tangential Curvature -/

/-- In the non-metric case $(m + n)(\gamma(s)) \neq 0$ along a unit-speed curve $\gamma$ on a
connected open interval $I$, the tangential curvature $\kappa_t$ vanishes identically if and only if
$\gamma$ is a straight line orthogonal to $W = (\cos\theta_0, \sin\theta_0)$ with either
orientation $\pm s$. -/
theorem tangentialCurvature_eq_zero_iff_line_normal {θ₀ : ℝ}
    {m n : EuclideanSpace ℝ (Fin 2) → ℝ} {I : Set ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hI_open : IsOpen I) (hI_ne : I.Nonempty) (hI_conn : IsPreconnected I)
    (hγ : ContDiffOn ℝ 1 γ I) (hspeed : IsUnitSpeedOn γ I)
    (hmn : ∀ s ∈ I, (m + n) (γ s) ≠ 0) :
    (∀ s ∈ I, tangentialCurvature (CLConnection.ofAngle θ₀ m n) γ s = 0) ↔
      (∃ w, ∀ s ∈ I, γ s = s • rot90 (dirVec θ₀) + w) ∨
        (∃ w, ∀ s ∈ I, γ s = (-s) • rot90 (dirVec θ₀) + w) := by
  constructor
  · intro hkt
    have horth : ∀ s ∈ I, ⟪dirVec θ₀, unitTangent γ s⟫ = 0 := by
      intro s hs
      have h0 := hkt s hs
      rw [tangentialCurvature_def, CLConnection.ofAngle_W, CLConnection.ofAngle_m,
        CLConnection.ofAngle_n] at h0
      exact (mul_eq_zero.mp h0).resolve_left (hmn s hs)
    let g : ℝ → ℝ := fun s ↦ ⟪rot90 (dirVec θ₀), unitTangent γ s⟫
    have hg_cont : ContinuousOn g I :=
      continuousOn_const.inner (continuousOn_unitTangent_of_contDiffOn hI_open hγ)
    have hg_sq : ∀ s ∈ I, g s ^ 2 = 1 := by
      intro s hs
      have hpyth := inner_sq_add_inner_rot90_sq (norm_dirVec θ₀) (unitTangent γ s)
      rw [real_inner_comm (dirVec θ₀) (unitTangent γ s),
        real_inner_comm (rot90 (dirVec θ₀)) (unitTangent γ s), horth s hs,
        unitTangent_def, hspeed s hs, one_pow] at hpyth
      simpa [g, unitTangent_def] using hpyth
    have hT_eq : ∀ s ∈ I, unitTangent γ s = g s • rot90 (dirVec θ₀) := by
      intro s hs
      have hdec := vec_decomp_tangent_normal (norm_dirVec θ₀) (unitTangent γ s)
      rw [real_inner_comm (dirVec θ₀) (unitTangent γ s), horth s hs, zero_smul, zero_add,
        real_inner_comm (rot90 (dirVec θ₀)) (unitTangent γ s)] at hdec
      exact hdec
    obtain ⟨s₀, hs₀⟩ := hI_ne
    have hg_const : ∀ s ∈ I, g s = g s₀ := fun s hs ↦
      isConst_of_preconnected_sq_eq_one hI_conn hg_cont hg_sq hs₀ hs
    rcases sq_eq_one_iff.mp (hg_sq s₀ hs₀) with h1 | hm1
    · left
      refine ⟨γ s₀ - s₀ • rot90 (dirVec θ₀), fun s hs ↦ ?_⟩
      let h : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ γ t - t • rot90 (dirVec θ₀)
      have hh_diff : DifferentiableOn ℝ h I :=
        (differentiableOn_of_contDiffOn_one hγ).sub
          ((differentiableOn_id (𝕜 := ℝ)).smul_const (rot90 (dirVec θ₀)))
      have hconst := hI_open.is_const_of_fderiv_eq_zero hI_conn hh_diff
        (fun t ht ↦ by
          have hd1 : HasDerivAt γ (unitTangent γ t) t :=
            ((differentiableOn_of_contDiffOn_one hγ).differentiableAt
              (hI_open.mem_nhds ht)).hasDerivAt
          have hd2 : HasDerivAt (fun u : ℝ ↦ u • rot90 (dirVec θ₀))
              ((1 : ℝ) • rot90 (dirVec θ₀)) t :=
            (hasDerivAt_id t).smul_const _
          have hd : HasDerivAt h 0 t := by
            have hsub : HasDerivAt h (unitTangent γ t - (1 : ℝ) • rot90 (dirVec θ₀)) t :=
              hd1.sub hd2
            rwa [hT_eq t ht, hg_const t ht, h1, one_smul, sub_self] at hsub
          ext
          simp [hd.hasFDerivAt.fderiv]) hs hs₀
      dsimp only [h] at hconst
      exact (sub_eq_iff_eq_add.mp hconst).trans (add_comm _ _)
    · right
      refine ⟨γ s₀ - (-s₀) • rot90 (dirVec θ₀), fun s hs ↦ ?_⟩
      let h : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ γ t - (-t) • rot90 (dirVec θ₀)
      have hh_diff : DifferentiableOn ℝ h I :=
        (differentiableOn_of_contDiffOn_one hγ).sub
          ((differentiableOn_id (𝕜 := ℝ)).neg.smul_const (rot90 (dirVec θ₀)))
      have hconst := hI_open.is_const_of_fderiv_eq_zero hI_conn hh_diff
        (fun t ht ↦ by
          have hd1 : HasDerivAt γ (unitTangent γ t) t :=
            ((differentiableOn_of_contDiffOn_one hγ).differentiableAt
              (hI_open.mem_nhds ht)).hasDerivAt
          have hd2 : HasDerivAt (fun u : ℝ ↦ (-u) • rot90 (dirVec θ₀))
              ((-1 : ℝ) • rot90 (dirVec θ₀)) t :=
            (hasDerivAt_id t).neg.smul_const _
          have hd : HasDerivAt h 0 t := by
            have hsub : HasDerivAt h (unitTangent γ t - (-1 : ℝ) • rot90 (dirVec θ₀)) t :=
              hd1.sub hd2
            rwa [hT_eq t ht, hg_const t ht, hm1, sub_self] at hsub
          ext
          simp [hd.hasFDerivAt.fderiv]) hs hs₀
      dsimp only [h] at hconst
      exact (sub_eq_iff_eq_add.mp hconst).trans (add_comm _ _)
  · intro hline s hs
    rw [tangentialCurvature_def, CLConnection.ofAngle_W, unitTangent_def]
    rcases hline with ⟨w, hw⟩ | ⟨w, hw⟩
    · have hev : γ =ᶠ[nhds s] fun t ↦ t • rot90 (dirVec θ₀) + w :=
        Filter.eventuallyEq_of_mem (hI_open.mem_nhds hs) hw
      have hd : HasDerivAt (fun t : ℝ ↦ t • rot90 (dirVec θ₀) + w)
          ((1 : ℝ) • rot90 (dirVec θ₀)) s :=
        ((hasDerivAt_id s).smul_const _).add_const w
      rw [hev.deriv_eq, hd.deriv, one_smul, inner_self_rot90, mul_zero]
    · have hev : γ =ᶠ[nhds s] fun t ↦ (-t) • rot90 (dirVec θ₀) + w :=
        Filter.eventuallyEq_of_mem (hI_open.mem_nhds hs) hw
      have hd : HasDerivAt (fun t : ℝ ↦ (-t) • rot90 (dirVec θ₀) + w)
          ((-1 : ℝ) • rot90 (dirVec θ₀)) s :=
        ((hasDerivAt_id s).neg.smul_const _).add_const w
      rw [hev.deriv_eq, hd.deriv, inner_smul_right, inner_self_rot90, mul_zero, mul_zero]

/-- Counterexample showing that both orientations $\pm s$ are needed in the characterization of
curves with vanishing tangential curvature: $\gamma(s) = (-s) J(W)$ is unit-speed with
$\kappa_t \equiv 0$, yet cannot be written as $s J(W) + w$. -/
theorem prop31_single_sign_counterexample (θ₀ : ℝ)
    (m n : EuclideanSpace ℝ (Fin 2) → ℝ) :
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ (-s) • rot90 (dirVec θ₀)
    IsUnitSpeedOn γ Set.univ ∧
      (∀ s : ℝ, tangentialCurvature (CLConnection.ofAngle θ₀ m n) γ s = 0) ∧
      ¬ ∃ w, ∀ s : ℝ, γ s = s • rot90 (dirVec θ₀) + w := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro s _
    have hd : HasDerivAt (fun t : ℝ ↦ (-t) • rot90 (dirVec θ₀))
        ((-1 : ℝ) • rot90 (dirVec θ₀)) s :=
      (hasDerivAt_id s).neg.smul_const _
    rw [hd.deriv, norm_smul, Real.norm_eq_abs, abs_neg, abs_one, one_mul, norm_rot90,
      norm_dirVec]
  · intro s
    have hd : HasDerivAt (fun t : ℝ ↦ (-t) • rot90 (dirVec θ₀))
        ((-1 : ℝ) • rot90 (dirVec θ₀)) s :=
      (hasDerivAt_id s).neg.smul_const _
    rw [tangentialCurvature_def, CLConnection.ofAngle_W, unitTangent_def, hd.deriv,
      inner_smul_right, inner_self_rot90, mul_zero, mul_zero]
  · rintro ⟨w, hw⟩
    have h0 := hw 0
    simp only [neg_zero, zero_smul, zero_add] at h0
    have h1 := hw 1
    rw [← h0, add_zero] at h1
    have hvec : (2 : ℝ) • rot90 (dirVec θ₀) = 0 := by
      have hsub : (1 : ℝ) • rot90 (dirVec θ₀) - (-1 : ℝ) • rot90 (dirVec θ₀) = 0 := by
        rw [h1, sub_self]
      convert hsub using 1
      module
    have hn : ‖(2 : ℝ) • rot90 (dirVec θ₀)‖ = 0 := by rw [hvec, norm_zero]
    rw [norm_smul, Real.norm_ofNat, norm_rot90, norm_dirVec, mul_one] at hn
    norm_num at hn

/-! ### Existence, Uniqueness, and Quadrature for Prescribed Tangential Curvature -/

/-- Necessary integral representation for a unit-speed curve $\gamma$ on a connected open interval
$I$ whose tangential curvature equals $k$ with $(m + n)(\gamma(s)) \neq 0$ and
$|k(s) / (m + n)(\gamma(s))| < 1$. -/
theorem tangentialCurvature_eq_integral_form {θ₀ : ℝ}
    {m n : EuclideanSpace ℝ (Fin 2) → ℝ} {I : Set ℝ} {s₀ : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {k : ℝ → ℝ}
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I) (hs₀ : s₀ ∈ I)
    (hγ : ContDiffOn ℝ 1 γ I) (hspeed : IsUnitSpeedOn γ I)
    (hkt : ∀ s ∈ I, tangentialCurvature (CLConnection.ofAngle θ₀ m n) γ s = k s)
    (hmn : ∀ s ∈ I, (m + n) (γ s) ≠ 0)
    (hf_lt : ∀ s ∈ I, |k s / (m + n) (γ s)| < 1) :
    let f : ℝ → ℝ := fun s ↦ k s / (m + n) (γ s)
    ∃! ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ s ∈ I,
        γ s = γ s₀ +
          rot2 θ₀ (vec2 (∫ t in s₀..s, f t)
            (ε * ∫ t in s₀..s, Real.sqrt (1 - f t ^ 2))) := by
  dsimp only
  let f : ℝ → ℝ := fun s ↦ k s / (m + n) (γ s)
  have hf_eq : ∀ s ∈ I, f s = ⟪dirVec θ₀, unitTangent γ s⟫ := by
    intro s hs
    have h0 := hkt s hs
    rw [tangentialCurvature_def, CLConnection.ofAngle_W, CLConnection.ofAngle_m,
      CLConnection.ofAngle_n] at h0
    change (m + n) (γ s) * ⟪dirVec θ₀, unitTangent γ s⟫ = k s at h0
    dsimp only [f]
    rw [div_eq_iff (hmn s hs), mul_comm]
    exact h0.symm
  have hf_cont : ContinuousOn f I :=
    (continuousOn_const.inner (continuousOn_unitTangent_of_contDiffOn hI_open hγ)).congr
      (fun s hs ↦ hf_eq s hs)
  have hrad_pos : ∀ s ∈ I, 0 < 1 - f s ^ 2 := by
    intro s hs
    have h1 : |f s| < 1 := hf_lt s hs
    nlinarith [sq_abs (f s), abs_nonneg (f s)]
  have hsqrt_pos : ∀ s ∈ I, 0 < Real.sqrt (1 - f s ^ 2) :=
    fun s hs ↦ Real.sqrt_pos.mpr (hrad_pos s hs)
  have hsqrt_cont : ContinuousOn (fun s ↦ Real.sqrt (1 - f s ^ 2)) I :=
    (continuousOn_const.sub (hf_cont.pow 2)).sqrt
  let g : ℝ → ℝ := fun s ↦ ⟪rot90 (dirVec θ₀), unitTangent γ s⟫ / Real.sqrt (1 - f s ^ 2)
  have hg_cont : ContinuousOn g I :=
    (continuousOn_const.inner (continuousOn_unitTangent_of_contDiffOn hI_open hγ)).div
      hsqrt_cont (fun s hs ↦ (hsqrt_pos s hs).ne')
  have hg_sq : ∀ s ∈ I, g s ^ 2 = 1 := by
    intro s hs
    have hnorm_T : ‖unitTangent γ s‖ = 1 := by
      rw [unitTangent_def]
      exact hspeed s hs
    have hpyth := inner_sq_add_inner_rot90_sq (norm_dirVec θ₀) (unitTangent γ s)
    rw [real_inner_comm (dirVec θ₀) (unitTangent γ s),
      real_inner_comm (rot90 (dirVec θ₀)) (unitTangent γ s), ← hf_eq s hs,
      hnorm_T, one_pow] at hpyth
    have hnum : ⟪rot90 (dirVec θ₀), unitTangent γ s⟫ ^ 2 = 1 - f s ^ 2 := by linarith
    dsimp only [g]
    rw [div_pow, hnum, Real.sq_sqrt (hrad_pos s hs).le, div_self (hrad_pos s hs).ne']
  have hg_const : ∀ s ∈ I, g s = g s₀ := fun s hs ↦
    isConst_of_preconnected_sq_eq_one hI_conn hg_cont hg_sq hs₀ hs
  let ε₀ : ℝ := g s₀
  have hε₀_sign : ε₀ = 1 ∨ ε₀ = -1 := sq_eq_one_iff.mp (hg_sq s₀ hs₀)
  have hderiv_eq : ∀ t ∈ I,
      deriv γ t = rot2 θ₀ (vec2 (f t) (ε₀ * Real.sqrt (1 - f t ^ 2))) := by
    intro t ht
    have hrot := rot2_eq_inner_dirVec_add θ₀ (unitTangent γ t)
    have hgt : ⟪rot90 (dirVec θ₀), unitTangent γ t⟫ = ε₀ * Real.sqrt (1 - f t ^ 2) := by
      have hgt' : g t = ε₀ := hg_const t ht
      dsimp only [g] at hgt'
      exact (div_eq_iff (hsqrt_pos t ht).ne').mp hgt'
    rw [← hf_eq t ht, hgt] at hrot
    exact hrot.symm
  refine ⟨ε₀, ⟨hε₀_sign, ?_⟩, ?_⟩
  · intro s hs
    have hseg : Set.uIcc s₀ s ⊆ I := hI_conn.convex.ordConnected.uIcc_subset hs₀ hs
    have hγ_deriv : ∀ t ∈ Set.uIcc s₀ s,
        HasDerivAt γ (rot2 θ₀ (vec2 (f t) (ε₀ * Real.sqrt (1 - f t ^ 2)))) t := by
      intro t ht
      have hd : HasDerivAt γ (deriv γ t) t :=
        ((differentiableOn_of_contDiffOn_one hγ).differentiableAt
          (hI_open.mem_nhds (hseg ht))).hasDerivAt
      rwa [hderiv_eq t (hseg ht)] at hd
    have hf_int : IntervalIntegrable f MeasureTheory.volume s₀ s :=
      (hf_cont.mono hseg).intervalIntegrable
    have hsq_int : IntervalIntegrable (fun t ↦ Real.sqrt (1 - f t ^ 2)) MeasureTheory.volume s₀ s :=
      (hsqrt_cont.mono hseg).intervalIntegrable
    have h1_int : IntervalIntegrable (fun t ↦ f t • dirVec θ₀) MeasureTheory.volume s₀ s :=
      ((hf_cont.smul continuousOn_const).mono hseg).intervalIntegrable
    have h2_int : IntervalIntegrable
        (fun t ↦ (ε₀ * Real.sqrt (1 - f t ^ 2)) • rot90 (dirVec θ₀))
        MeasureTheory.volume s₀ s :=
      (((continuousOn_const.mul hsqrt_cont).smul continuousOn_const).mono hseg).intervalIntegrable
    have hvec_int : IntervalIntegrable
        (fun t ↦ rot2 θ₀ (vec2 (f t) (ε₀ * Real.sqrt (1 - f t ^ 2))))
        MeasureTheory.volume s₀ s := by
      simp_rw [rot2_vec2_eq_smul_add]
      exact h1_int.add h2_int
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hγ_deriv hvec_int
    have hint_eq :
        (∫ t in s₀..s, rot2 θ₀ (vec2 (f t) (ε₀ * Real.sqrt (1 - f t ^ 2)))) =
          rot2 θ₀ (vec2 (∫ t in s₀..s, f t)
            (ε₀ * ∫ t in s₀..s, Real.sqrt (1 - f t ^ 2))) := by
      simp_rw [rot2_vec2_eq_smul_add]
      rw [intervalIntegral.integral_add h1_int h2_int,
        intervalIntegral.integral_smul_const, intervalIntegral.integral_smul_const,
        intervalIntegral.integral_const_mul]
    rw [hint_eq] at hftc
    exact eq_add_of_sub_eq' hftc.symm
  · rintro ε ⟨_, hε_form⟩
    have hd_f : HasDerivAt (fun s ↦ ∫ t in s₀..s, f t) (f s₀) s₀ :=
      intervalIntegral.integral_hasDerivAt_right
        ((hf_cont.mono (hI_conn.convex.ordConnected.uIcc_subset hs₀ hs₀)).intervalIntegrable)
        ((hf_cont.stronglyMeasurableAtFilter hI_open) s₀ hs₀)
        (hf_cont.continuousAt (hI_open.mem_nhds hs₀))
    have hd_sq : HasDerivAt (fun s ↦ ∫ t in s₀..s, Real.sqrt (1 - f t ^ 2))
        (Real.sqrt (1 - f s₀ ^ 2)) s₀ :=
      intervalIntegral.integral_hasDerivAt_right
        ((hsqrt_cont.mono (hI_conn.convex.ordConnected.uIcc_subset hs₀ hs₀)).intervalIntegrable)
        ((hsqrt_cont.stronglyMeasurableAtFilter hI_open) s₀ hs₀)
        (hsqrt_cont.continuousAt (hI_open.mem_nhds hs₀))
    have hd_rhs : HasDerivAt
        (fun s ↦ γ s₀ +
          rot2 θ₀ (vec2 (∫ t in s₀..s, f t)
            (ε * ∫ t in s₀..s, Real.sqrt (1 - f t ^ 2))))
        (rot2 θ₀ (vec2 (f s₀) (ε * Real.sqrt (1 - f s₀ ^ 2)))) s₀ := by
      have hrew : (fun s ↦ γ s₀ +
          rot2 θ₀ (vec2 (∫ t in s₀..s, f t)
            (ε * ∫ t in s₀..s, Real.sqrt (1 - f t ^ 2)))) =
          fun s ↦ γ s₀ + ((∫ t in s₀..s, f t) • dirVec θ₀ +
            (ε * ∫ t in s₀..s, Real.sqrt (1 - f t ^ 2)) • rot90 (dirVec θ₀)) := by
        ext s
        rw [rot2_vec2_eq_smul_add]
      rw [hrew, rot2_vec2_eq_smul_add]
      exact ((hd_f.smul_const _).add ((hd_sq.const_mul ε).smul_const _)).const_add (γ s₀)
    have hev : γ =ᶠ[nhds s₀] fun s ↦ γ s₀ +
        rot2 θ₀ (vec2 (∫ t in s₀..s, f t)
          (ε * ∫ t in s₀..s, Real.sqrt (1 - f t ^ 2))) :=
      Filter.eventuallyEq_of_mem (hI_open.mem_nhds hs₀) hε_form
    have hd_lhs : HasDerivAt γ (rot2 θ₀ (vec2 (f s₀) (ε₀ * Real.sqrt (1 - f s₀ ^ 2)))) s₀ := by
      have hd0 : HasDerivAt γ (deriv γ s₀) s₀ :=
        ((differentiableOn_of_contDiffOn_one hγ).differentiableAt
          (hI_open.mem_nhds hs₀)).hasDerivAt
      rwa [hderiv_eq s₀ hs₀] at hd0
    have heq_vec :
        rot2 θ₀ (vec2 (f s₀) (ε * Real.sqrt (1 - f s₀ ^ 2))) =
          rot2 θ₀ (vec2 (f s₀) (ε₀ * Real.sqrt (1 - f s₀ ^ 2))) :=
      (hd_rhs.congr_of_eventuallyEq hev).unique hd_lhs
    have heq_coord : ε * Real.sqrt (1 - f s₀ ^ 2) = ε₀ * Real.sqrt (1 - f s₀ ^ 2) := by
      have h1 := congrArg (fun v ↦ ⟪rot90 (dirVec θ₀), v⟫) heq_vec
      rwa [inner_rot90_dirVec_rot2_vec2, inner_rot90_dirVec_rot2_vec2] at h1
    exact mul_right_cancel₀ (hsqrt_pos s₀ hs₀).ne' heq_coord

/-- Local existence and uniqueness of a unit-speed plane curve $\gamma$ with prescribed $C^1$
tangential curvature $k$ on an open interval around $s_0$, given $C^1$ connection functions
$m, n$, $(m + n)(p_0) \neq 0$, $|k(s_0)| < |(m + n)(p_0)|$, and an orientation sign
$\varepsilon \in \{1, -1\}$ fixing the sign of $\varepsilon \langle W, N(s_0) \rangle > 0$. -/
theorem existsUnique_local_curve_with_tangentialCurvature {θ₀ s₀ ε : ℝ}
    {m n : EuclideanSpace ℝ (Fin 2) → ℝ} {k : ℝ → ℝ}
    {p₀ : EuclideanSpace ℝ (Fin 2)}
    (hm : ContDiff ℝ 1 m) (hn : ContDiff ℝ 1 n) (hk : ContDiff ℝ 1 k)
    (hmn₀ : (m + n) p₀ ≠ 0) (hk₀ : |k s₀| < |(m + n) p₀|)
    (hε : ε = 1 ∨ ε = -1) :
    ∃ δ > 0, ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2),
      (ContDiffOn ℝ 1 γ (Set.Ioo (s₀ - δ) (s₀ + δ)) ∧
        IsUnitSpeedOn γ (Set.Ioo (s₀ - δ) (s₀ + δ)) ∧
        γ s₀ = p₀ ∧
        ε * ⟪dirVec θ₀, unitNormal γ s₀⟫ > 0 ∧
        ∀ s ∈ Set.Ioo (s₀ - δ) (s₀ + δ),
          tangentialCurvature (CLConnection.ofAngle θ₀ m n) γ s = k s) ∧
      ∀ γ' : ℝ → EuclideanSpace ℝ (Fin 2),
        ContDiffOn ℝ 1 γ' (Set.Ioo (s₀ - δ) (s₀ + δ)) →
        IsUnitSpeedOn γ' (Set.Ioo (s₀ - δ) (s₀ + δ)) →
        γ' s₀ = p₀ →
        ε * ⟪dirVec θ₀, unitNormal γ' s₀⟫ > 0 →
        (∀ s ∈ Set.Ioo (s₀ - δ) (s₀ + δ),
          tangentialCurvature (CLConnection.ofAngle θ₀ m n) γ' s = k s) →
        Set.EqOn γ' γ (Set.Ioo (s₀ - δ) (s₀ + δ)) := by
  have hε_sq : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hmn_c1 : ContDiff ℝ 1 (m + n) := hm.add hn
  let E := ℝ × EuclideanSpace ℝ (Fin 2)
  let x₀ : E := (s₀, p₀)
  let f : E → ℝ := fun x ↦ k x.1 / (m + n) x.2
  let V : E → E := fun x ↦
    (1, rot2 θ₀ (vec2 (f x) (-ε * Real.sqrt (1 - f x ^ 2))))
  have hf_x₀ : |f x₀| < 1 := by
    dsimp only [f, x₀]
    rwa [abs_div, div_lt_one (abs_pos.mpr hmn₀)]
  have hrad_x₀ : 0 < 1 - f x₀ ^ 2 := by
    nlinarith [sq_abs (f x₀), abs_nonneg (f x₀)]
  have hf_c1 : ContDiffAt ℝ 1 f x₀ :=
    (hk.comp contDiff_fst).contDiffAt.div (hmn_c1.comp contDiff_snd).contDiffAt hmn₀
  have hsqrt_c1 : ContDiffAt ℝ 1 (fun x : E ↦ Real.sqrt (1 - f x ^ 2)) x₀ :=
    (contDiffAt_const.sub (hf_c1.pow 2)).sqrt hrad_x₀.ne'
  have hV_c1 : ContDiffAt ℝ 1 V x₀ := by
    have hV_eq : V = fun x : E ↦
        ((1 : ℝ), f x • dirVec θ₀ + (-ε * Real.sqrt (1 - f x ^ 2)) • rot90 (dirVec θ₀)) := by
      funext x
      exact Prod.ext rfl (rot2_vec2_eq_smul_add θ₀ (f x) (-ε * Real.sqrt (1 - f x ^ 2)))
    rw [hV_eq]
    exact contDiffAt_const.prodMk
      ((hf_c1.smul contDiffAt_const).add
        ((contDiffAt_const.mul hsqrt_c1).smul contDiffAt_const))
  obtain ⟨K, sLip, hsLip_nhds, hVLip⟩ := hV_c1.exists_lipschitzOnWith
  obtain ⟨α, hα₀, δ₁, hδ₁_pos, hα_ode⟩ :=
    hV_c1.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ s₀
  have hopen_good : IsOpen {x : E | (m + n) x.2 ≠ 0 ∧ |f x| < 1} := by
    have hcont_mn : Continuous fun x : E ↦ (m + n) x.2 :=
      hmn_c1.continuous.comp continuous_snd
    have hcont_f : ContinuousOn f {x : E | (m + n) x.2 ≠ 0} :=
      (hk.continuous.comp continuous_fst).continuousOn.div hcont_mn.continuousOn
        (fun _ hx ↦ hx)
    have h1 : IsOpen {x : E | (m + n) x.2 ≠ 0} := isOpen_ne.preimage hcont_mn
    have hset : {x : E | (m + n) x.2 ≠ 0 ∧ |f x| < 1} =
        {x : E | (m + n) x.2 ≠ 0} ∩ f ⁻¹' Set.Ioo (-1) 1 := by
      ext x
      simp [abs_lt]
    rw [hset]
    exact hcont_f.isOpen_inter_preimage h1 isOpen_Ioo
  have hx₀_good : x₀ ∈ {x : E | (m + n) x.2 ≠ 0 ∧ |f x| < 1} := ⟨hmn₀, hf_x₀⟩
  obtain ⟨r_good, hr_good_pos, hr_good_sub⟩ :=
    Metric.mem_nhds_iff.mp (Filter.inter_mem hsLip_nhds (hopen_good.mem_nhds hx₀_good))
  let δ : ℝ := min δ₁ (r_good / 2)
  have hδ_pos : 0 < δ := lt_min hδ₁_pos (half_pos hr_good_pos)
  let I : Set ℝ := Set.Ioo (s₀ - δ) (s₀ + δ)
  have hs₀_mem_I : s₀ ∈ I := ⟨by linarith, by linarith⟩
  have hI_sub : I ⊆ Set.Ioo (s₀ - δ₁) (s₀ + δ₁) :=
    Set.Ioo_subset_Ioo (by linarith [min_le_left δ₁ (r_good / 2)])
      (by linarith [min_le_left δ₁ (r_good / 2)])
  have hα_fst : ∀ s ∈ I, (α s).1 = s := by
    intro s hs
    have hd_sub : ∀ t ∈ I, HasDerivAt (fun u ↦ (α u).1 - u) (1 - 1) t := by
      intro t ht
      have hd1 : HasDerivAt (fun u ↦ (α u).1) 1 t := (hα_ode t (hI_sub ht)).fst
      exact hd1.sub (hasDerivAt_id t)
    have hdiff1 : DifferentiableOn ℝ (fun t ↦ (α t).1 - t) I := fun t ht ↦
      (hd_sub t ht).differentiableAt.differentiableWithinAt
    have hconst := isOpen_Ioo.is_const_of_fderiv_eq_zero isPreconnected_Ioo hdiff1
      (fun t ht ↦ by
        ext
        simp [(hd_sub t ht).hasFDerivAt.fderiv])
      hs hs₀_mem_I
    have h0 : (α s₀).1 - s₀ = 0 := by simp [hα₀, x₀]
    linarith
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ (α s).2
  have hγ_deriv : ∀ s ∈ I,
      HasDerivAt γ (rot2 θ₀ (vec2 (f (s, γ s)) (-ε * Real.sqrt (1 - f (s, γ s) ^ 2)))) s := by
    intro s hs
    have hd := (hα_ode s (hI_sub hs)).snd
    have hα_eq : α s = (s, γ s) := Prod.ext (hα_fst s hs) rfl
    rw [hα_eq] at hd
    exact hd
  have hγ_s₀ : γ s₀ = p₀ := by simp [γ, hα₀, x₀]
  have hγ_ball : ∀ s ∈ I, (s, γ s) ∈ Metric.ball x₀ r_good := by
    intro s hs
    by_contra hnot
    rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnot
    let φ : ℝ → ℝ := fun t ↦ ‖(t, γ t) - x₀‖
    have hγ_cont : ContinuousOn γ I := fun t ht ↦ (hγ_deriv t ht).continuousAt.continuousWithinAt
    have hφ_cont : ContinuousOn φ I :=
      ((continuousOn_id.prodMk hγ_cont).sub continuousOn_const).norm
    have hseg_sub : Set.uIcc s₀ s ⊆ I :=
      (convex_Ioo (s₀ - δ) (s₀ + δ)).ordConnected.uIcc_subset hs₀_mem_I hs
    let F : Set ℝ := Set.uIcc s₀ s ∩ {t | r_good / 2 ≤ φ t}
    have hF_closed : IsClosed F :=
      (hφ_cont.mono hseg_sub).preimage_isClosed_of_isClosed isCompact_uIcc.isClosed isClosed_Ici
    have hF_comp : IsCompact F :=
      isCompact_uIcc.of_isClosed_subset hF_closed Set.inter_subset_left
    have hF_ne : F.Nonempty := by
      refine ⟨s, ⟨Set.right_mem_uIcc, ?_⟩⟩
      change r_good / 2 ≤ ‖(s, γ s) - x₀‖
      linarith
    obtain ⟨s₁, hs₁F, hs₁_min⟩ := hF_comp.exists_isMinOn hF_ne
      (continuous_id.sub continuous_const).abs.continuousOn
    have hs₁_uIcc : s₁ ∈ Set.uIcc s₀ s := hs₁F.1
    have hs₁_ge : r_good / 2 ≤ φ s₁ := hs₁F.2
    have hs₁_ne : s₁ ≠ s₀ := by
      intro heq
      have hφ0 : φ s₀ = 0 := by simp [φ, hγ_s₀, x₀]
      rw [heq, hφ0] at hs₁_ge
      linarith
    have hsub_lt : ∀ t ∈ Set.uIcc s₀ s₁, t ≠ s₁ → φ t < r_good / 2 := by
      intro t ht ht_ne
      by_contra hge
      push Not at hge
      have ht_uIcc : t ∈ Set.uIcc s₀ s := Set.uIcc_subset_uIcc_left hs₁_uIcc ht
      have hmin_t := hs₁_min ⟨ht_uIcc, hge⟩
      have hstrict : |t - s₀| < |s₁ - s₀| := by
        rcases le_total s₀ s₁ with hle | hle
        · rw [Set.uIcc_of_le hle] at ht
          rw [abs_of_nonneg (sub_nonneg.mpr ht.1), abs_of_nonneg (sub_nonneg.mpr hle)]
          exact sub_lt_sub_right (lt_of_le_of_ne ht.2 ht_ne) s₀
        · rw [Set.uIcc_of_ge hle] at ht
          rw [abs_of_nonpos (sub_nonpos.mpr ht.2), abs_of_nonpos (sub_nonpos.mpr hle)]
          have : s₁ < t := lt_of_le_of_ne ht.1 ht_ne.symm
          linarith
      exact not_lt_of_ge hmin_t hstrict
    have hsub_le : ∀ t ∈ Set.uIcc s₀ s₁, φ t ≤ r_good / 2 := by
      intro t ht
      by_cases ht_eq : t = s₁
      · subst ht_eq
        rcases lt_or_gt_of_ne hs₁_ne.symm with hlt | hgt
        · have hsub_I : Set.Ico s₀ t ⊆ I :=
            Set.Ico_subset_Icc_self.trans ((Set.uIcc_of_le hlt.le).symm ▸
              (Set.uIcc_subset_uIcc_left hs₁_uIcc).trans hseg_sub)
          have hlim : Filter.Tendsto φ (nhdsWithin t (Set.Ico s₀ t)) (nhds (φ t)) :=
            (hφ_cont t (hseg_sub hs₁_uIcc)).mono hsub_I
          have hne_bot : (nhdsWithin t (Set.Ico s₀ t)).NeBot := by
            rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico hlt.ne]
            exact Set.right_mem_Icc.mpr hlt.le
          exact le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun u hu ↦
            (hsub_lt u (Set.uIcc_of_le hlt.le ▸ Set.Ico_subset_Icc_self hu) hu.2.ne).le)
        · have hsub_I : Set.Ioc t s₀ ⊆ I :=
            Set.Ioc_subset_Icc_self.trans ((Set.uIcc_of_ge hgt.le).symm ▸
              (Set.uIcc_subset_uIcc_left hs₁_uIcc).trans hseg_sub)
          have hlim : Filter.Tendsto φ (nhdsWithin t (Set.Ioc t s₀)) (nhds (φ t)) :=
            (hφ_cont t (hseg_sub hs₁_uIcc)).mono hsub_I
          have hne_bot : (nhdsWithin t (Set.Ioc t s₀)).NeBot := by
            rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioc hgt.ne]
            exact Set.left_mem_Icc.mpr hgt.le
          exact le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun u hu ↦
            (hsub_lt u (Set.uIcc_of_ge hgt.le ▸ Set.Ioc_subset_Icc_self hu) hu.1.ne').le)
      · exact (hsub_lt t ht ht_eq).le
    have hseg1_sub : Set.uIcc s₀ s₁ ⊆ I := Set.uIcc_subset_uIcc_left hs₁_uIcc |>.trans hseg_sub
    have hnorm_le : ∀ t ∈ Set.uIcc s₀ s₁,
        ‖rot2 θ₀ (vec2 (f (t, γ t)) (-ε * Real.sqrt (1 - f (t, γ t) ^ 2)))‖ ≤ (1 : ℝ) := by
      intro t ht
      have hball_t : (t, γ t) ∈ Metric.ball x₀ r_good := by
        rw [Metric.mem_ball, dist_eq_norm]
        exact lt_of_le_of_lt (hsub_le t ht) (half_lt_self hr_good_pos)
      have hgood_t := (hr_good_sub hball_t).2
      have hsq_le : f (t, γ t) ^ 2 ≤ 1 := by
        nlinarith [sq_abs (f (t, γ t)), abs_nonneg (f (t, γ t)), hgood_t.2]
      apply le_of_eq
      apply norm_rot2_vec2_unit
      rw [mul_pow, neg_sq, hε_sq, one_mul, Real.sq_sqrt (by linarith)]
      ring
    have hmvt := (convex_uIcc s₀ s₁).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht ↦ (hγ_deriv t (hseg1_sub ht)).hasDerivWithinAt) hnorm_le
      Set.right_mem_uIcc Set.left_mem_uIcc
    rw [one_mul, Real.norm_eq_abs, hγ_s₀, norm_sub_rev, abs_sub_comm] at hmvt
    have hs₁_I : s₁ ∈ I := hseg_sub hs₁_uIcc
    have hs₁_abs : |s₁ - s₀| < r_good / 2 := by
      rw [abs_sub_lt_iff]
      have h1 := hs₁_I.1
      have h2 := hs₁_I.2
      have hδ_le : δ ≤ r_good / 2 := min_le_right δ₁ (r_good / 2)
      constructor <;> linarith
    have hdist_lt : φ s₁ < r_good / 2 := by
      dsimp only [φ, x₀]
      rw [Prod.norm_def, Real.norm_eq_abs]
      exact max_lt hs₁_abs (lt_of_le_of_lt hmvt hs₁_abs)
    linarith
  have hγ_good : ∀ s ∈ I, (m + n) (γ s) ≠ 0 ∧ |f (s, γ s)| < 1 :=
    fun s hs ↦ (hr_good_sub (hγ_ball s hs)).2
  have hγ_speed : IsUnitSpeedOn γ I := by
    intro s hs
    rw [(hγ_deriv s hs).deriv]
    have hsq_le : f (s, γ s) ^ 2 ≤ 1 := by
      nlinarith [sq_abs (f (s, γ s)), abs_nonneg (f (s, γ s)), (hγ_good s hs).2]
    apply norm_rot2_vec2_unit
    rw [mul_pow, neg_sq, hε_sq, one_mul, Real.sq_sqrt (by linarith)]
    ring
  have hγ_c1 : ContDiffOn ℝ 1 γ I := by
    have hγ_cont : ContinuousOn γ I := fun s hs ↦ (hγ_deriv s hs).continuousAt.continuousWithinAt
    have hf_cont : ContinuousOn (fun s ↦ f (s, γ s)) I :=
      (hk.continuous.continuousOn).div (hmn_c1.continuous.comp_continuousOn hγ_cont)
        (fun s hs ↦ (hγ_good s hs).1)
    have hsqrt_cont : ContinuousOn (fun s ↦ Real.sqrt (1 - f (s, γ s) ^ 2)) I :=
      (continuousOn_const.sub (hf_cont.pow 2)).sqrt
    have hrhs_cont : ContinuousOn
        (fun s ↦ rot2 θ₀ (vec2 (f (s, γ s)) (-ε * Real.sqrt (1 - f (s, γ s) ^ 2)))) I := by
      simp_rw [rot2_vec2_eq_smul_add]
      exact (hf_cont.smul continuousOn_const).add
        ((continuousOn_const.mul hsqrt_cont).smul continuousOn_const)
    exact contDiffOn_one_of_hasDerivAt isOpen_Ioo hγ_deriv hrhs_cont
  have hγ_sign : ε * ⟪dirVec θ₀, unitNormal γ s₀⟫ > 0 := by
    rw [unitNormal_def, (hγ_deriv s₀ hs₀_mem_I).deriv, inner_dirVec_rot90_rot2_vec2]
    have hmul : ε * -(-ε * Real.sqrt (1 - f (s₀, γ s₀) ^ 2)) =
        ε ^ 2 * Real.sqrt (1 - f (s₀, γ s₀) ^ 2) := by ring
    rw [hmul, hε_sq, one_mul, hγ_s₀]
    exact Real.sqrt_pos.mpr hrad_x₀
  have hγ_kt : ∀ s ∈ I, tangentialCurvature (CLConnection.ofAngle θ₀ m n) γ s = k s := by
    intro s hs
    rw [tangentialCurvature_def, CLConnection.ofAngle_W, CLConnection.ofAngle_m,
      CLConnection.ofAngle_n, unitTangent_def, (hγ_deriv s hs).deriv, inner_dirVec_rot2_vec2]
    change (m + n) (γ s) * (k s / (m + n) (γ s)) = k s
    exact mul_div_cancel₀ _ (hγ_good s hs).1
  refine ⟨δ, hδ_pos, γ, ⟨hγ_c1, hγ_speed, hγ_s₀, hγ_sign, hγ_kt⟩, ?_⟩
  intro γ' hγ'_c1 hγ'_speed hγ'_s₀ hγ'_sign hγ'_kt
  have hγ'_ball : ∀ s ∈ I, (s, γ' s) ∈ Metric.ball x₀ r_good := by
    intro s hs
    have hseg : Set.uIcc s₀ s ⊆ I :=
      (convex_Ioo (s₀ - δ) (s₀ + δ)).ordConnected.uIcc_subset hs₀_mem_I hs
    have hmvt := (convex_uIcc s₀ s).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht ↦ ((differentiableOn_of_contDiffOn_one hγ'_c1).differentiableAt
        (isOpen_Ioo.mem_nhds (hseg ht))).hasDerivAt.hasDerivWithinAt)
      (fun t ht ↦ le_of_eq (hγ'_speed t (hseg ht)))
      Set.right_mem_uIcc Set.left_mem_uIcc
    rw [one_mul, Real.norm_eq_abs, hγ'_s₀, norm_sub_rev, abs_sub_comm] at hmvt
    have hs_abs : |s - s₀| < r_good / 2 := by
      rw [abs_sub_lt_iff]
      have h1 := hs.1
      have h2 := hs.2
      have hδ_le : δ ≤ r_good / 2 := min_le_right δ₁ (r_good / 2)
      constructor <;> linarith
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, dist_eq_norm]
    exact lt_trans (max_lt hs_abs (lt_of_le_of_lt hmvt hs_abs)) (half_lt_self hr_good_pos)
  have hγ'_good : ∀ s ∈ I, (m + n) (γ' s) ≠ 0 ∧ |f (s, γ' s)| < 1 :=
    fun s hs ↦ (hr_good_sub (hγ'_ball s hs)).2
  have hf'_eq : ∀ s ∈ I, f (s, γ' s) = ⟪dirVec θ₀, unitTangent γ' s⟫ := by
    intro s hs
    have h0 := hγ'_kt s hs
    rw [tangentialCurvature_def, CLConnection.ofAngle_W, CLConnection.ofAngle_m,
      CLConnection.ofAngle_n] at h0
    change (m + n) (γ' s) * ⟪dirVec θ₀, unitTangent γ' s⟫ = k s at h0
    dsimp only [f]
    rw [div_eq_iff (hγ'_good s hs).1, mul_comm]
    exact h0.symm
  have hrad'_pos : ∀ s ∈ I, 0 < 1 - f (s, γ' s) ^ 2 := by
    intro s hs
    have h1 := (hγ'_good s hs).2
    nlinarith [sq_abs (f (s, γ' s)), abs_nonneg (f (s, γ' s))]
  have hsqrt'_pos : ∀ s ∈ I, 0 < Real.sqrt (1 - f (s, γ' s) ^ 2) :=
    fun s hs ↦ Real.sqrt_pos.mpr (hrad'_pos s hs)
  have hf'_cont : ContinuousOn (fun s ↦ f (s, γ' s)) I :=
    (continuousOn_const.inner (continuousOn_unitTangent_of_contDiffOn isOpen_Ioo hγ'_c1)).congr
      (fun s hs ↦ hf'_eq s hs)
  have hsqrt'_cont : ContinuousOn (fun s ↦ Real.sqrt (1 - f (s, γ' s) ^ 2)) I :=
    (continuousOn_const.sub (hf'_cont.pow 2)).sqrt
  let g' : ℝ → ℝ :=
    fun s ↦ ⟪rot90 (dirVec θ₀), unitTangent γ' s⟫ / Real.sqrt (1 - f (s, γ' s) ^ 2)
  have hg'_cont : ContinuousOn g' I :=
    (continuousOn_const.inner (continuousOn_unitTangent_of_contDiffOn isOpen_Ioo hγ'_c1)).div
      hsqrt'_cont (fun s hs ↦ (hsqrt'_pos s hs).ne')
  have hg'_sq : ∀ s ∈ I, g' s ^ 2 = 1 := by
    intro s hs
    have hnorm_T' : ‖unitTangent γ' s‖ = 1 := by
      rw [unitTangent_def]
      exact hγ'_speed s hs
    have hpyth := inner_sq_add_inner_rot90_sq (norm_dirVec θ₀) (unitTangent γ' s)
    rw [real_inner_comm (dirVec θ₀) (unitTangent γ' s),
      real_inner_comm (rot90 (dirVec θ₀)) (unitTangent γ' s), ← hf'_eq s hs,
      hnorm_T', one_pow] at hpyth
    have hnum : ⟪rot90 (dirVec θ₀), unitTangent γ' s⟫ ^ 2 = 1 - f (s, γ' s) ^ 2 := by linarith
    dsimp only [g']
    rw [div_pow, hnum, Real.sq_sqrt (hrad'_pos s hs).le, div_self (hrad'_pos s hs).ne']
  have hg'_s₀ : g' s₀ = -ε := by
    have hpm : g' s₀ = 1 ∨ g' s₀ = -1 := sq_eq_one_iff.mp (hg'_sq s₀ hs₀_mem_I)
    have hrel : ⟪rot90 (dirVec θ₀), unitTangent γ' s₀⟫ = -⟪dirVec θ₀, unitNormal γ' s₀⟫ := by
      simp only [unitNormal_def, unitTangent_def, inner_eq_coord, dirVec_apply_zero,
        dirVec_apply_one, rot90_apply_zero, rot90_apply_one]
      ring
    have hneg_prod : ε * g' s₀ < 0 := by
      dsimp only [g']
      rw [hrel, mul_div_assoc', div_neg_iff]
      right
      exact ⟨by linarith, hsqrt'_pos s₀ hs₀_mem_I⟩
    rcases hε with rfl | rfl <;> rcases hpm with h1 | hm1 <;> linarith
  have hγ'_ode : ∀ s ∈ I,
      HasDerivAt (fun t ↦ (t, γ' t)) (V (s, γ' s)) s := by
    intro s hs
    have hgs : g' s = -ε := by
      rw [isConst_of_preconnected_sq_eq_one isPreconnected_Ioo hg'_cont hg'_sq hs₀_mem_I hs,
        hg'_s₀]
    have hrot := rot2_eq_inner_dirVec_add θ₀ (unitTangent γ' s)
    have hinner2 : ⟪rot90 (dirVec θ₀), unitTangent γ' s⟫ =
        -ε * Real.sqrt (1 - f (s, γ' s) ^ 2) := by
      dsimp only [g'] at hgs
      exact (div_eq_iff (hsqrt'_pos s hs).ne').mp hgs
    rw [← hf'_eq s hs, hinner2] at hrot
    have hdγ' : HasDerivAt γ'
        (rot2 θ₀ (vec2 (f (s, γ' s)) (-ε * Real.sqrt (1 - f (s, γ' s) ^ 2)))) s := by
      have hd0 : HasDerivAt γ' (unitTangent γ' s) s :=
        ((differentiableOn_of_contDiffOn_one hγ'_c1).differentiableAt
          (isOpen_Ioo.mem_nhds hs)).hasDerivAt
      rwa [← hrot] at hd0
    exact (hasDerivAt_id s).prodMk hdγ'
  have hγ_ode_prod : ∀ s ∈ I,
      HasDerivAt (fun t ↦ (t, γ t)) (V (s, γ s)) s := by
    intro s hs
    exact (hasDerivAt_id s).prodMk (hγ_deriv s hs)
  have heq_prod : Set.EqOn (fun t ↦ (t, γ' t)) (fun t ↦ (t, γ t)) I :=
    ODE_solution_unique_of_mem_Ioo
      (fun _ _ ↦ hVLip.mono (fun x hx ↦ (hr_good_sub hx).1))
      hs₀_mem_I
      (fun s hs ↦ ⟨hγ'_ode s hs, hγ'_ball s hs⟩)
      (fun s hs ↦ ⟨hγ_ode_prod s hs, hγ_ball s hs⟩)
      (by simp [hγ'_s₀, hγ_s₀])
  intro s hs
  exact congrArg Prod.snd (heq_prod hs)

/-- Global quadrature construction when $m + n = \lambda \neq 0$ is constant on $\mathbb{R}^2$:
for any continuous $k : I \to \mathbb{R}$ on an open interval $I$ containing $s_0$ with
$|k(s)| < |\lambda|$, each branch $\varepsilon \in \{1, -1\}$ yields a $C^1$ unit-speed curve
$\gamma$ on $I$ with $\gamma(s_0) = p_0$ and $\kappa_t(s) = k(s)$. -/
theorem exists_curve_with_tangentialCurvature_of_add_const {θ₀ lam s₀ ε : ℝ}
    {m n : EuclideanSpace ℝ (Fin 2) → ℝ} {I : Set ℝ} {k : ℝ → ℝ}
    {p₀ : EuclideanSpace ℝ (Fin 2)}
    (hmn : ∀ p, (m + n) p = lam) (hlam : lam ≠ 0)
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I) (hs₀ : s₀ ∈ I)
    (hk_cont : ContinuousOn k I) (hk_lt : ∀ s ∈ I, |k s| < |lam|)
    (hε : ε ∈ ({1, -1} : Set ℝ)) :
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦
      p₀ + rot2 θ₀ (vec2 (∫ t in s₀..s, k t / lam)
        (ε * ∫ t in s₀..s, Real.sqrt (1 - (k t / lam) ^ 2)))
    ContDiffOn ℝ 1 γ I ∧
      IsUnitSpeedOn γ I ∧
      γ s₀ = p₀ ∧
      ∀ s ∈ I, tangentialCurvature (CLConnection.ofAngle θ₀ m n) γ s = k s := by
  dsimp only
  have hε_sq : ε ^ 2 = 1 := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hε
    rcases hε with rfl | rfl <;> norm_num
  let f : ℝ → ℝ := fun t ↦ k t / lam
  have hf_cont : ContinuousOn f I := hk_cont.div_const lam
  have hf_lt : ∀ s ∈ I, |f s| < 1 := by
    intro s hs
    dsimp only [f]
    rw [abs_div, div_lt_one (abs_pos.mpr hlam)]
    exact hk_lt s hs
  have hrad_pos : ∀ s ∈ I, 0 < 1 - f s ^ 2 := by
    intro s hs
    have h1 := hf_lt s hs
    nlinarith [sq_abs (f s), abs_nonneg (f s)]
  have hsqrt_cont : ContinuousOn (fun t ↦ Real.sqrt (1 - f t ^ 2)) I :=
    (continuousOn_const.sub (hf_cont.pow 2)).sqrt
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦
    p₀ + rot2 θ₀ (vec2 (∫ t in s₀..s, f t) (ε * ∫ t in s₀..s, Real.sqrt (1 - f t ^ 2)))
  have hγ_deriv : ∀ s ∈ I,
      HasDerivAt γ (rot2 θ₀ (vec2 (f s) (ε * Real.sqrt (1 - f s ^ 2)))) s := by
    intro s hs
    have hd_f : HasDerivAt (fun u ↦ ∫ t in s₀..u, f t) (f s) s :=
      intervalIntegral.integral_hasDerivAt_right
        ((hf_cont.mono (hI_conn.convex.ordConnected.uIcc_subset hs₀ hs)).intervalIntegrable)
        ((hf_cont.stronglyMeasurableAtFilter hI_open) s hs)
        (hf_cont.continuousAt (hI_open.mem_nhds hs))
    have hd_sq : HasDerivAt (fun u ↦ ∫ t in s₀..u, Real.sqrt (1 - f t ^ 2))
        (Real.sqrt (1 - f s ^ 2)) s :=
      intervalIntegral.integral_hasDerivAt_right
        ((hsqrt_cont.mono (hI_conn.convex.ordConnected.uIcc_subset hs₀ hs)).intervalIntegrable)
        ((hsqrt_cont.stronglyMeasurableAtFilter hI_open) s hs)
        (hsqrt_cont.continuousAt (hI_open.mem_nhds hs))
    have hrew : γ = fun u ↦ p₀ + ((∫ t in s₀..u, f t) • dirVec θ₀ +
        (ε * ∫ t in s₀..u, Real.sqrt (1 - f t ^ 2)) • rot90 (dirVec θ₀)) := by
      ext u
      dsimp only [γ]
      rw [rot2_vec2_eq_smul_add]
    rw [hrew, rot2_vec2_eq_smul_add]
    exact ((hd_f.smul_const _).add ((hd_sq.const_mul ε).smul_const _)).const_add p₀
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hrhs_cont : ContinuousOn
        (fun s ↦ rot2 θ₀ (vec2 (f s) (ε * Real.sqrt (1 - f s ^ 2)))) I := by
      simp_rw [rot2_vec2_eq_smul_add]
      exact (hf_cont.smul continuousOn_const).add
        ((continuousOn_const.mul hsqrt_cont).smul continuousOn_const)
    exact contDiffOn_one_of_hasDerivAt hI_open hγ_deriv hrhs_cont
  · intro s hs
    rw [(hγ_deriv s hs).deriv]
    apply norm_rot2_vec2_unit
    rw [mul_pow, hε_sq, one_mul, Real.sq_sqrt (hrad_pos s hs).le]
    ring
  · simp [rot2_zero_vec]
  · intro s hs
    rw [tangentialCurvature_def, CLConnection.ofAngle_W, CLConnection.ofAngle_m,
      CLConnection.ofAngle_n, unitTangent_def, (hγ_deriv s hs).deriv, inner_dirVec_rot2_vec2]
    change (m + n) (γ s) * (k s / lam) = k s
    rw [hmn (γ s), mul_div_cancel₀ _ hlam]

/-- Counterexample showing why the first coordinate in the quadrature formula requires a plus
sign rather than a minus sign: replacing $\int_{s_0}^s f(t)\,dt$ by $-\int_{s_0}^s f(t)\,dt$
yields $\kappa_t(s) = -k(s) \neq k(s)$ whenever $k(s) \neq 0$. -/
theorem thm32_minus_first_coord_counterexample {θ₀ lam s₀ ε : ℝ}
    {I : Set ℝ} {k : ℝ → ℝ} {p₀ : EuclideanSpace ℝ (Fin 2)}
    (hlam : lam ≠ 0) (hI_open : IsOpen I) (hI_conn : IsPreconnected I) (hs₀ : s₀ ∈ I)
    (hk_cont : ContinuousOn k I) (hk_lt : ∀ s ∈ I, |k s| < |lam|) :
    let conn := CLConnection.ofAngle θ₀ (fun _ ↦ lam) 0
    let γ_minus : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦
      p₀ + rot2 θ₀ (vec2 (-(∫ t in s₀..s, k t / lam))
        (ε * ∫ t in s₀..s, Real.sqrt (1 - (k t / lam) ^ 2)))
    ∀ s ∈ I,
      tangentialCurvature conn γ_minus s = -k s ∧
        (k s ≠ 0 → tangentialCurvature conn γ_minus s ≠ k s) := by
  dsimp only
  let f : ℝ → ℝ := fun t ↦ k t / lam
  have hf_cont : ContinuousOn f I := hk_cont.div_const lam
  have hrad_pos : ∀ s ∈ I, 0 < 1 - f s ^ 2 := by
    intro s hs
    have h1 : |f s| < 1 := by
      dsimp only [f]
      rw [abs_div, div_lt_one (abs_pos.mpr hlam)]
      exact hk_lt s hs
    nlinarith [sq_abs (f s), abs_nonneg (f s)]
  have hsqrt_cont : ContinuousOn (fun t ↦ Real.sqrt (1 - f t ^ 2)) I :=
    (continuousOn_const.sub (hf_cont.pow 2)).sqrt
  intro s hs
  have hd_f : HasDerivAt (fun u ↦ ∫ t in s₀..u, f t) (f s) s :=
    intervalIntegral.integral_hasDerivAt_right
      ((hf_cont.mono (hI_conn.convex.ordConnected.uIcc_subset hs₀ hs)).intervalIntegrable)
      ((hf_cont.stronglyMeasurableAtFilter hI_open) s hs)
      (hf_cont.continuousAt (hI_open.mem_nhds hs))
  have hd_sq : HasDerivAt (fun u ↦ ∫ t in s₀..u, Real.sqrt (1 - f t ^ 2))
      (Real.sqrt (1 - f s ^ 2)) s :=
    intervalIntegral.integral_hasDerivAt_right
      ((hsqrt_cont.mono (hI_conn.convex.ordConnected.uIcc_subset hs₀ hs)).intervalIntegrable)
      ((hsqrt_cont.stronglyMeasurableAtFilter hI_open) s hs)
      (hsqrt_cont.continuousAt (hI_open.mem_nhds hs))
  have hd_γ : HasDerivAt
      (fun u ↦ p₀ + rot2 θ₀ (vec2 (-(∫ t in s₀..u, f t))
        (ε * ∫ t in s₀..u, Real.sqrt (1 - f t ^ 2))))
      (rot2 θ₀ (vec2 (-f s) (ε * Real.sqrt (1 - f s ^ 2)))) s := by
    have hrew : (fun u ↦ p₀ + rot2 θ₀ (vec2 (-(∫ t in s₀..u, f t))
        (ε * ∫ t in s₀..u, Real.sqrt (1 - f t ^ 2)))) =
        fun u ↦ p₀ + ((-(∫ t in s₀..u, f t)) • dirVec θ₀ +
          (ε * ∫ t in s₀..u, Real.sqrt (1 - f t ^ 2)) • rot90 (dirVec θ₀)) := by
      ext u
      rw [rot2_vec2_eq_smul_add]
    rw [hrew, rot2_vec2_eq_smul_add]
    exact ((hd_f.neg.smul_const _).add ((hd_sq.const_mul ε).smul_const _)).const_add p₀
  have hkt : tangentialCurvature (CLConnection.ofAngle θ₀ (fun _ ↦ lam) 0)
      (fun u ↦ p₀ + rot2 θ₀ (vec2 (-(∫ t in s₀..u, f t))
        (ε * ∫ t in s₀..u, Real.sqrt (1 - f t ^ 2)))) s = -k s := by
    rw [tangentialCurvature_def, CLConnection.ofAngle_W, CLConnection.ofAngle_m,
      CLConnection.ofAngle_n, unitTangent_def, hd_γ.deriv, inner_dirVec_rot2_vec2]
    simp only [Pi.zero_apply, add_zero, f]
    rw [mul_neg, mul_div_cancel₀ _ hlam]
  refine ⟨hkt, fun hks heq ↦ hks ?_⟩
  linarith

/-! ### Curves with Constant Tangential Curvature -/

/-- Integral representation for a unit-speed curve $\gamma$ on a connected open interval $I$
having nonzero constant tangential curvature $\kappa_t(s) = c \neq 0$. -/
theorem const_tangentialCurvature_integral_form {θ₀ c s₀ : ℝ}
    {m n : EuclideanSpace ℝ (Fin 2) → ℝ} {I : Set ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I) (hs₀ : s₀ ∈ I)
    (hγ : ContDiffOn ℝ 1 γ I) (hspeed : IsUnitSpeedOn γ I)
    (hkt : ∀ s ∈ I, tangentialCurvature (CLConnection.ofAngle θ₀ m n) γ s = c)
    (hmn : ∀ s ∈ I, (m + n) (γ s) ≠ 0)
    (hf_lt : ∀ s ∈ I, |c / (m + n) (γ s)| < 1) :
    ∃! ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ s ∈ I,
        γ s = γ s₀ +
          rot2 θ₀ (vec2 (∫ t in s₀..s, c / (m + n) (γ t))
            (ε * ∫ t in s₀..s, Real.sqrt (1 - (c / (m + n) (γ t)) ^ 2))) :=
  tangentialCurvature_eq_integral_form hI_open hI_conn hs₀ hγ hspeed hkt hmn hf_lt

/-- Along a $C^2$ unit-speed curve $\gamma$ on a connected open interval $I$ with nonzero constant
tangential curvature $\kappa_t = c \neq 0$, the Euclidean Frenet curvature $\kappa$ vanishes
identically if and only if $m + n$ is constant along $\gamma$. -/
theorem const_tangentialCurvature_frenetCurvature_eq_zero_iff {θ₀ c : ℝ}
    {m n : EuclideanSpace ℝ (Fin 2) → ℝ} {I : Set ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I)
    (hγ2 : ContDiffOn ℝ 2 γ I) (hspeed : IsUnitSpeedOn γ I)
    (hc : c ≠ 0)
    (hkt : ∀ s ∈ I, tangentialCurvature (CLConnection.ofAngle θ₀ m n) γ s = c) :
    (∀ s ∈ I, frenetCurvature γ s = 0) ↔ ∃ lam : ℝ, ∀ s ∈ I, (m + n) (γ s) = lam := by
  constructor
  · intro hkappa
    rcases I.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
    · exact ⟨0, by simp⟩
    · have hT_diff : DifferentiableOn ℝ (unitTangent γ) I :=
        (hγ2.deriv_of_isOpen hI_open (by norm_num)).differentiableOn one_ne_zero
      have hT_const : ∀ s ∈ I, unitTangent γ s = unitTangent γ s₀ := fun s hs ↦
        hI_open.is_const_of_fderiv_eq_zero hI_conn hT_diff
          (fun t ht ↦ by
            have hd := deriv_unitTangent_eq_frenetCurvature_smul_unitNormal hI_open hγ2 hspeed ht
            rw [hkappa t ht, zero_smul] at hd
            ext
            simp [hd])
          hs hs₀
      have h0 := hkt s₀ hs₀
      rw [tangentialCurvature_def, CLConnection.ofAngle_W, CLConnection.ofAngle_m,
        CLConnection.ofAngle_n] at h0
      change (m + n) (γ s₀) * ⟪dirVec θ₀, unitTangent γ s₀⟫ = c at h0
      have hinner_ne : ⟪dirVec θ₀, unitTangent γ s₀⟫ ≠ 0 := by
        intro hzero
        rw [hzero, mul_zero] at h0
        exact hc h0.symm
      refine ⟨c / ⟪dirVec θ₀, unitTangent γ s₀⟫, fun s hs ↦ ?_⟩
      have hs_eq := hkt s hs
      rw [tangentialCurvature_def, CLConnection.ofAngle_W, CLConnection.ofAngle_m,
        CLConnection.ofAngle_n] at hs_eq
      change (m + n) (γ s) * ⟪dirVec θ₀, unitTangent γ s⟫ = c at hs_eq
      rw [hT_const s hs] at hs_eq
      exact (eq_div_iff hinner_ne).mpr hs_eq
  · rintro ⟨lam, hlam⟩ s hs
    have hlam_ne : lam ≠ 0 := by
      intro h0
      have hs_eq := hkt s hs
      rw [tangentialCurvature_def, CLConnection.ofAngle_W, CLConnection.ofAngle_m,
        CLConnection.ofAngle_n] at hs_eq
      change (m + n) (γ s) * ⟪dirVec θ₀, unitTangent γ s⟫ = c at hs_eq
      rw [hlam s hs, h0, zero_mul] at hs_eq
      exact hc hs_eq.symm
    have hinner_const : ∀ t ∈ I, ⟪dirVec θ₀, unitTangent γ t⟫ = c / lam := by
      intro t ht
      have ht_eq := hkt t ht
      rw [tangentialCurvature_def, CLConnection.ofAngle_W, CLConnection.ofAngle_m,
        CLConnection.ofAngle_n] at ht_eq
      change (m + n) (γ t) * ⟪dirVec θ₀, unitTangent γ t⟫ = c at ht_eq
      rw [hlam t ht, mul_comm] at ht_eq
      exact (eq_div_iff hlam_ne).mpr ht_eq
    have hT_diff : DifferentiableAt ℝ (unitTangent γ) s :=
      ((hγ2.deriv_of_isOpen hI_open (by norm_num)).differentiableOn
        one_ne_zero s hs).differentiableAt (hI_open.mem_nhds hs)
    have hd_inner : HasDerivAt (fun t ↦ ⟪dirVec θ₀, unitTangent γ t⟫)
        ⟪dirVec θ₀, deriv (unitTangent γ) s⟫ s :=
      (innerSL ℝ (dirVec θ₀)).hasFDerivAt.comp_hasDerivAt s hT_diff.hasDerivAt
    have hd_zero : deriv (fun t ↦ ⟪dirVec θ₀, unitTangent γ t⟫) s = 0 := by
      have hev : (fun t ↦ ⟪dirVec θ₀, unitTangent γ t⟫) =ᶠ[nhds s] fun _ ↦ c / lam :=
        Filter.eventuallyEq_of_mem (hI_open.mem_nhds hs) hinner_const
      rw [hev.deriv_eq, deriv_const]
    have horth_prod : frenetCurvature γ s * ⟪dirVec θ₀, unitNormal γ s⟫ = 0 := by
      have h1 := hd_inner.deriv
      rw [hd_zero,
        deriv_unitTangent_eq_frenetCurvature_smul_unitNormal hI_open hγ2 hspeed hs,
        inner_smul_right] at h1
      exact h1.symm
    rcases mul_eq_zero.mp horth_prod with hkap | hnorm0
    · exact hkap
    · have hnorm_T : ‖unitTangent γ s‖ = 1 := by
        rw [unitTangent_def]
        exact hspeed s hs
      have hrel_s : ⟪rot90 (dirVec θ₀), unitTangent γ s⟫ = -⟪dirVec θ₀, unitNormal γ s⟫ := by
        simp only [unitNormal_def, unitTangent_def, inner_eq_coord, dirVec_apply_zero,
          dirVec_apply_one, rot90_apply_zero, rot90_apply_one]
        ring
      have hrot_s : ⟪rot90 (dirVec θ₀), unitTangent γ s⟫ = 0 := by
        rw [hrel_s, hnorm0, neg_zero]
      have hpyth := inner_sq_add_inner_rot90_sq (norm_dirVec θ₀) (unitTangent γ s)
      rw [real_inner_comm (dirVec θ₀) (unitTangent γ s),
        real_inner_comm (rot90 (dirVec θ₀)) (unitTangent γ s),
        hnorm_T, hrot_s, hinner_const s hs, zero_pow (by norm_num : 2 ≠ 0), add_zero, one_pow]
        at hpyth
      have hT_all : ∀ t ∈ I, unitTangent γ t = (c / lam) • dirVec θ₀ := by
        intro t ht
        have hnorm_Tt : ‖unitTangent γ t‖ = 1 := by
          rw [unitTangent_def]
          exact hspeed t ht
        have hpyth_t := inner_sq_add_inner_rot90_sq (norm_dirVec θ₀) (unitTangent γ t)
        rw [real_inner_comm (dirVec θ₀) (unitTangent γ t),
          real_inner_comm (rot90 (dirVec θ₀)) (unitTangent γ t),
          hnorm_Tt, hinner_const t ht, hpyth, one_pow] at hpyth_t
        have hrot_t : ⟪rot90 (dirVec θ₀), unitTangent γ t⟫ = 0 := by nlinarith
        have hdec := vec_decomp_tangent_normal (norm_dirVec θ₀) (unitTangent γ t)
        rw [real_inner_comm (dirVec θ₀) (unitTangent γ t), hinner_const t ht,
          real_inner_comm (rot90 (dirVec θ₀)) (unitTangent γ t), hrot_t,
          zero_smul, add_zero] at hdec
        exact hdec
      have hev_T : unitTangent γ =ᶠ[nhds s] fun _ ↦ (c / lam) • dirVec θ₀ :=
        Filter.eventuallyEq_of_mem (hI_open.mem_nhds hs) hT_all
      rw [frenetCurvature_def, hev_T.deriv_eq, deriv_const, inner_zero_left]

/-! ### Explicit Constant-Curvature Curve and Lack of Rotational Invariance -/

/-- Explicit plane curve $\gamma(s) = (\log s, \sqrt{s^2 - 1} - \arctan\sqrt{s^2 - 1})$ for
$s > 1$, having unit tangential curvature $\kappa_t = 1$ when $W = (1, 0)$ and
$m(x, y) + n(x, y) = e^x$. -/
def example34Curve (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  vec2 (Real.log s) (Real.sqrt (s ^ 2 - 1) - Real.arctan (Real.sqrt (s ^ 2 - 1)))

private theorem example34Curve_hasDerivAt {s : ℝ} (hs : 1 < s) :
    HasDerivAt example34Curve (vec2 (1 / s) (Real.sqrt (s ^ 2 - 1) / s)) s := by
  have hs_pos : 0 < s := by linarith
  have hrad_pos : 0 < s ^ 2 - 1 := by nlinarith
  have hsqrt_pos : 0 < Real.sqrt (s ^ 2 - 1) := Real.sqrt_pos.mpr hrad_pos
  have hsqrt_sq : Real.sqrt (s ^ 2 - 1) ^ 2 = s ^ 2 - 1 := Real.sq_sqrt hrad_pos.le
  have hd_log : HasDerivAt Real.log (1 / s) s := by
    simpa [one_div] using Real.hasDerivAt_log hs_pos.ne'
  have hd_rad : HasDerivAt (fun t : ℝ ↦ t ^ 2 - 1) (2 * s) s := by
    simpa using ((hasDerivAt_pow 2 s).sub_const (1 : ℝ))
  have hd_sqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (t ^ 2 - 1))
      (s / Real.sqrt (s ^ 2 - 1)) s := by
    convert hd_rad.sqrt hrad_pos.ne' using 1
    field_simp
  have hd_atan : HasDerivAt (fun t : ℝ ↦ Real.arctan (Real.sqrt (t ^ 2 - 1)))
      (((1 + Real.sqrt (s ^ 2 - 1) ^ 2)⁻¹) * (s / Real.sqrt (s ^ 2 - 1))) s := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_arctan (Real.sqrt (s ^ 2 - 1))).comp s hd_sqrt
  have hd_y : HasDerivAt
      (fun t : ℝ ↦ Real.sqrt (t ^ 2 - 1) - Real.arctan (Real.sqrt (t ^ 2 - 1)))
      (Real.sqrt (s ^ 2 - 1) / s) s := by
    convert hd_sqrt.sub hd_atan using 1
    rw [hsqrt_sq]
    have h1 : 1 + (s ^ 2 - 1) = s ^ 2 := by ring
    rw [h1]
    have hmul : Real.sqrt (s ^ 2 - 1) * Real.sqrt (s ^ 2 - 1) = s ^ 2 - 1 := by
      rw [← sq, hsqrt_sq]
    symm
    calc
      s / Real.sqrt (s ^ 2 - 1) - (s ^ 2)⁻¹ * (s / Real.sqrt (s ^ 2 - 1))
        = (s ^ 2 - 1) / (s * Real.sqrt (s ^ 2 - 1)) := by field_simp
      _ = (Real.sqrt (s ^ 2 - 1) * Real.sqrt (s ^ 2 - 1)) / (s * Real.sqrt (s ^ 2 - 1)) := by
          rw [hmul]
      _ = Real.sqrt (s ^ 2 - 1) / s := by field_simp
  have hrew : example34Curve =
      fun t : ℝ ↦ (Real.log t) • vec2 1 0 +
        (Real.sqrt (t ^ 2 - 1) - Real.arctan (Real.sqrt (t ^ 2 - 1))) • vec2 0 1 := by
    ext t i
    fin_cases i <;> simp [example34Curve]
  rw [hrew]
  convert (hd_log.smul_const (vec2 1 0)).add (hd_y.smul_const (vec2 0 1)) using 1
  ext i
  fin_cases i <;> simp

/-- `example34Curve` is parametrized by arc length on $(1, \infty)$. -/
theorem example34Curve_isUnitSpeedOn :
    IsUnitSpeedOn example34Curve (Set.Ioi 1) := by
  intro s hs
  have hs_pos : 0 < s := by linarith [Set.mem_Ioi.mp hs]
  have hrad_pos : 0 < s ^ 2 - 1 := by nlinarith [Set.mem_Ioi.mp hs]
  rw [(example34Curve_hasDerivAt hs).deriv, norm_eq_one_iff_coord, vec2_apply_zero,
    vec2_apply_one, div_pow, div_pow, Real.sq_sqrt hrad_pos.le]
  field_simp
  ring

/-- For $W = (1, 0)$ and $m(x, y) + n(x, y) = e^x$, `example34Curve` has constant tangential
curvature $\kappa_t(s) = 1$ for all $s > 1$. -/
theorem example34Curve_tangentialCurvature {s : ℝ} (hs : 1 < s) :
    let conn := CLConnection.ofAngle 0 (fun p ↦ Real.exp (p 0)) 0
    tangentialCurvature conn example34Curve s = 1 := by
  dsimp only
  have hs_pos : 0 < s := by linarith
  rw [tangentialCurvature_def, CLConnection.ofAngle_W, CLConnection.ofAngle_m,
    CLConnection.ofAngle_n, unitTangent_def, (example34Curve_hasDerivAt hs).deriv]
  simp only [Pi.zero_apply, add_zero, example34Curve, inner_eq_coord, dirVec_apply_zero,
    dirVec_apply_one, vec2_apply_zero, vec2_apply_one, Real.exp_log hs_pos, Real.cos_zero,
    Real.sin_zero, one_mul, zero_mul]
  field_simp

/-- Rotating `example34Curve` by $\pi/4$ breaks the constant tangential curvature property:
at $s = 2$, the rotated curve has $\kappa_t(2) < 0 \neq 1$. -/
theorem example34Curve_rot_pi_div_four_not_const_tangentialCurvature :
    let conn := CLConnection.ofAngle 0 (fun p ↦ Real.exp (p 0)) 0
    let γ_rot : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ rot2 (Real.pi / 4) (example34Curve s)
    tangentialCurvature conn γ_rot 2 ≠ 1 := by
  dsimp only
  have h2 : (1 : ℝ) < 2 := by norm_num
  have hd_rot : HasDerivAt (fun s ↦ rot2 (Real.pi / 4) (example34Curve s))
      (rot2 (Real.pi / 4) (vec2 (1 / 2) (Real.sqrt (2 ^ 2 - 1) / 2))) 2 := by
    change HasDerivAt (⇑(rot2CLM (Real.pi / 4)) ∘ example34Curve)
      ((rot2CLM (Real.pi / 4)) (vec2 (1 / 2) (Real.sqrt (2 ^ 2 - 1) / 2))) 2
    exact (rot2CLM (Real.pi / 4)).hasFDerivAt.comp_hasDerivAt 2 (example34Curve_hasDerivAt h2)
  rw [tangentialCurvature_def, CLConnection.ofAngle_W, CLConnection.ofAngle_m,
    CLConnection.ofAngle_n, unitTangent_def, hd_rot.deriv]
  simp only [Pi.zero_apply, add_zero, dirVec_apply_zero, dirVec_apply_one, Real.cos_zero,
    Real.sin_zero, inner_eq_coord, vec2_apply_zero, vec2_apply_one, one_mul, zero_mul,
    rot2_apply_zero, example34Curve, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hsqrt3 : 1 < Real.sqrt (2 ^ 2 - 1) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  set x2 : ℝ :=
    Real.sqrt 2 / 2 * Real.log 2 -
      Real.sqrt 2 / 2 * (Real.sqrt (2 ^ 2 - 1) - Real.arctan (Real.sqrt (2 ^ 2 - 1)))
  have hexp_pos : 0 < Real.exp x2 := Real.exp_pos x2
  have hdx_neg : Real.sqrt 2 / 2 * (1 / 2) - Real.sqrt 2 / 2 * (Real.sqrt (2 ^ 2 - 1) / 2) < 0 := by
    have h1 : Real.sqrt 2 / 2 * (1 / 2) - Real.sqrt 2 / 2 * (Real.sqrt (2 ^ 2 - 1) / 2) =
        (Real.sqrt 2 / 4) * (1 - Real.sqrt (2 ^ 2 - 1)) := by ring
    rw [h1]
    exact mul_neg_of_pos_of_neg (by positivity) (by linarith)
  have hkt_neg :
      Real.exp x2 * (Real.sqrt 2 / 2 * (1 / 2) - Real.sqrt 2 / 2 * (Real.sqrt (2 ^ 2 - 1) / 2)) <
        0 :=
    mul_neg_of_pos_of_neg hexp_pos hdx_neg
  linarith

/-! ### Coincidence of Tangential and Frenet Curvatures -/

/-- Whenever $\langle W, T(s) \rangle \neq 0$, the tangential curvature coincides with the Euclidean
Frenet curvature if and only if $(m + n)(\gamma(s)) = \kappa(s) / \langle W, T(s) \rangle$. -/
theorem tangentialCurvature_eq_frenetCurvature_iff (conn : CLConnection)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ)
    (hWT : ⟪conn.W, unitTangent γ s⟫ ≠ 0) :
    tangentialCurvature conn γ s = frenetCurvature γ s ↔
      (conn.m + conn.n) (γ s) = frenetCurvature γ s / ⟪conn.W, unitTangent γ s⟫ := by
  rw [tangentialCurvature_def]
  change (conn.m + conn.n) (γ s) * ⟪conn.W, unitTangent γ s⟫ = frenetCurvature γ s ↔ _
  exact (eq_div_iff hWT).symm

/-- In terms of the relative angle $\theta(s)$ between $W = (\cos\theta_0, \sin\theta_0)$ and
$T(s) = (\cos(\theta_0 + \theta(s)), \sin(\theta_0 + \theta(s)))$ on an open interval $I$ with
$\cos\theta(s) \neq 0$, we have $\kappa_t(s) = \kappa(s)$ if and only if
$(m + n)(\gamma(s)) = \theta'(s) / \cos\theta(s)$. -/
theorem tangentialCurvature_eq_frenetCurvature_angle_iff {θ₀ s : ℝ}
    {m n : EuclideanSpace ℝ (Fin 2) → ℝ} {I : Set ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {θ : ℝ → ℝ}
    (hI : IsOpen I) (hs : s ∈ I)
    (hT : ∀ t ∈ I, unitTangent γ t = dirVec (θ₀ + θ t))
    (hθ_diff : DifferentiableAt ℝ θ s) (hcos : Real.cos (θ s) ≠ 0) :
    tangentialCurvature (CLConnection.ofAngle θ₀ m n) γ s = frenetCurvature γ s ↔
      (m + n) (γ s) = deriv θ s / Real.cos (θ s) := by
  have hWT : ⟪(CLConnection.ofAngle θ₀ m n).W, unitTangent γ s⟫ = Real.cos (θ s) := by
    rw [CLConnection.ofAngle_W, hT s hs, inner_dirVec_dirVec, add_sub_cancel_left]
  have hd_dir : HasDerivAt (fun t ↦ dirVec (θ₀ + θ t))
      (deriv θ s • rot90 (dirVec (θ₀ + θ s))) s := by
    have hd_ang : HasDerivAt (fun t ↦ θ₀ + θ t) (deriv θ s) s :=
      hθ_diff.hasDerivAt.const_add θ₀
    have hd_cos : HasDerivAt (fun t ↦ Real.cos (θ₀ + θ t))
        (-Real.sin (θ₀ + θ s) * deriv θ s) s := by
      simpa [Function.comp_def] using (Real.hasDerivAt_cos (θ₀ + θ s)).comp s hd_ang
    have hd_sin : HasDerivAt (fun t ↦ Real.sin (θ₀ + θ t))
        (Real.cos (θ₀ + θ s) * deriv θ s) s := by
      simpa [Function.comp_def] using (Real.hasDerivAt_sin (θ₀ + θ s)).comp s hd_ang
    have hrew : (fun t ↦ dirVec (θ₀ + θ t)) =
        fun t ↦ Real.cos (θ₀ + θ t) • vec2 1 0 + Real.sin (θ₀ + θ t) • vec2 0 1 := by
      ext t i
      fin_cases i <;> simp
    rw [hrew]
    convert (hd_cos.smul_const (vec2 1 0)).add (hd_sin.smul_const (vec2 0 1)) using 1
    ext i
    fin_cases i <;> simp [rot90_dirVec] <;> ring
  have hkappa : frenetCurvature γ s = deriv θ s := by
    have hev : unitTangent γ =ᶠ[nhds s] fun t ↦ dirVec (θ₀ + θ t) :=
      Filter.eventuallyEq_of_mem (hI.mem_nhds hs) hT
    rw [frenetCurvature_def]
    change ⟪deriv (unitTangent γ) s, rot90 (unitTangent γ s)⟫ = deriv θ s
    rw [hev.deriv_eq, hd_dir.deriv, hT s hs,
      inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, norm_rot90,
      norm_dirVec, one_pow, mul_one]
  rw [tangentialCurvature_eq_frenetCurvature_iff _ γ s (by rwa [hWT]), hWT, hkappa]
  rfl

/-! ### Circles with Constant Tangential Curvature -/

private theorem circle_unitTangent {R s : ℝ} (hR : 0 < R) :
    unitTangent (fun t : ℝ ↦ R • dirVec (t / R)) s = rot90 (dirVec (s / R)) := by
  have hd_ang : HasDerivAt (fun t : ℝ ↦ t / R) (1 / R) s := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id s).div_const R
  have hd_cos : HasDerivAt (fun t : ℝ ↦ R * Real.cos (t / R))
      (R * (-Real.sin (s / R) * (1 / R))) s := by
    simpa [Function.comp_def] using ((Real.hasDerivAt_cos (s / R)).comp s hd_ang).const_mul R
  have hd_sin : HasDerivAt (fun t : ℝ ↦ R * Real.sin (t / R))
      (R * (Real.cos (s / R) * (1 / R))) s := by
    simpa [Function.comp_def] using ((Real.hasDerivAt_sin (s / R)).comp s hd_ang).const_mul R
  have hrew : (fun t : ℝ ↦ R • dirVec (t / R)) =
      fun t : ℝ ↦ (R * Real.cos (t / R)) • vec2 1 0 + (R * Real.sin (t / R)) • vec2 0 1 := by
    ext t i
    fin_cases i <;> simp
  rw [unitTangent_def, hrew]
  have hd_tot := (hd_cos.smul_const (vec2 1 0)).add (hd_sin.smul_const (vec2 0 1))
  convert hd_tot.deriv using 2
  ext i
  fin_cases i
  · simp [rot90_dirVec]
    field_simp [hR.ne']
  · simp [rot90_dirVec]
    field_simp [hR.ne']

private theorem circle_proj_eq (θ₀ R s : ℝ) :
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ R • dirVec (t / R)
    γ s 0 * Real.cos θ₀ + γ s 1 * Real.sin θ₀ = R * Real.cos (s / R - θ₀) := by
  dsimp only
  simp only [PiLp.smul_apply, dirVec_apply_zero, dirVec_apply_one, smul_eq_mul, Real.cos_sub]
  ring

private theorem circle_inner_dirVec {θ₀ R s : ℝ} (hR : 0 < R) :
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ R • dirVec (t / R)
    ⟪dirVec θ₀, unitTangent γ s⟫ = -Real.sin (s / R - θ₀) := by
  dsimp only
  rw [circle_unitTangent hR, inner_eq_coord, dirVec_apply_zero, dirVec_apply_one,
    rot90_apply_zero, rot90_apply_one, dirVec_apply_zero, dirVec_apply_one, Real.sin_sub]
  ring

/-- A circle $\gamma(s) = R(\cos(s/R), \sin(s/R))$ of radius $R > 0$ centered at the origin has
constant tangential curvature $\kappa_t = c$ at $\gamma(s)$ (where
$|x\cos\theta_0 + y\sin\theta_0| < R$) if and only if $(m + n)(\gamma(s))$ equals
$c R / (-\mathrm{sign}(\sin(s/R - \theta_0))\sqrt{R^2 - (x\cos\theta_0 + y\sin\theta_0)^2})$. -/
theorem circle_const_tangentialCurvature_iff {θ₀ R c s : ℝ}
    {m n : EuclideanSpace ℝ (Fin 2) → ℝ} (hR : 0 < R)
    (hlt :
      |(R • dirVec (s / R)) 0 * Real.cos θ₀ + (R • dirVec (s / R)) 1 * Real.sin θ₀| < R) :
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ R • dirVec (t / R)
    tangentialCurvature (CLConnection.ofAngle θ₀ m n) γ s = c ↔
      (m + n) (γ s) =
        (c * R) /
          (-Real.sign (Real.sin (s / R - θ₀)) *
            Real.sqrt (R ^ 2 - (γ s 0 * Real.cos θ₀ + γ s 1 * Real.sin θ₀) ^ 2)) := by
  dsimp only
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ R • dirVec (t / R)
  have hproj : γ s 0 * Real.cos θ₀ + γ s 1 * Real.sin θ₀ = R * Real.cos (s / R - θ₀) :=
    circle_proj_eq θ₀ R s
  have hrad : R ^ 2 - (γ s 0 * Real.cos θ₀ + γ s 1 * Real.sin θ₀) ^ 2 =
      (R * |Real.sin (s / R - θ₀)|) ^ 2 := by
    rw [hproj]
    have hcs := Real.cos_sq_add_sin_sq (s / R - θ₀)
    calc
      R ^ 2 - (R * Real.cos (s / R - θ₀)) ^ 2
        = R ^ 2 * (1 - Real.cos (s / R - θ₀) ^ 2) := by ring
      _ = R ^ 2 * Real.sin (s / R - θ₀) ^ 2 := by rw [← hcs]; ring
      _ = (R * |Real.sin (s / R - θ₀)|) ^ 2 := by rw [mul_pow, sq_abs]
  have hsqrt_eq :
      Real.sqrt (R ^ 2 - (γ s 0 * Real.cos θ₀ + γ s 1 * Real.sin θ₀) ^ 2) =
        R * |Real.sin (s / R - θ₀)| := by
    rw [hrad, Real.sqrt_sq (mul_nonneg hR.le (abs_nonneg _))]
  have hdenom_eq :
      -Real.sign (Real.sin (s / R - θ₀)) *
          Real.sqrt (R ^ 2 - (γ s 0 * Real.cos θ₀ + γ s 1 * Real.sin θ₀) ^ 2) =
        R * (-Real.sin (s / R - θ₀)) := by
    rw [hsqrt_eq]
    calc
      -Real.sign (Real.sin (s / R - θ₀)) * (R * |Real.sin (s / R - θ₀)|)
        = R * -(Real.sign (Real.sin (s / R - θ₀)) * |Real.sin (s / R - θ₀)|) := by ring
      _ = R * (-Real.sin (s / R - θ₀)) := by rw [real_sign_mul_abs]
  have hsin_ne : Real.sin (s / R - θ₀) ≠ 0 := by
    intro h0
    have hpos : 0 < R ^ 2 - (γ s 0 * Real.cos θ₀ + γ s 1 * Real.sin θ₀) ^ 2 := by
      have habs : |γ s 0 * Real.cos θ₀ + γ s 1 * Real.sin θ₀| < R := hlt
      nlinarith [sq_abs (γ s 0 * Real.cos θ₀ + γ s 1 * Real.sin θ₀),
        abs_nonneg (γ s 0 * Real.cos θ₀ + γ s 1 * Real.sin θ₀)]
    rw [hrad, h0, abs_zero, mul_zero] at hpos
    norm_num at hpos
  have hdenom_ne : R * (-Real.sin (s / R - θ₀)) ≠ 0 :=
    mul_ne_zero hR.ne' (neg_ne_zero.mpr hsin_ne)
  rw [hdenom_eq, tangentialCurvature_def, CLConnection.ofAngle_W, CLConnection.ofAngle_m,
    CLConnection.ofAngle_n, circle_inner_dirVec hR]
  change (m + n) (γ s) * (-Real.sin (s / R - θ₀)) = c ↔ _
  rw [eq_div_iff hdenom_ne]
  constructor
  · intro h
    calc
      (m + n) (γ s) * (R * -Real.sin (s / R - θ₀))
        = R * ((m + n) (γ s) * -Real.sin (s / R - θ₀)) := by ring
      _ = R * c := by rw [h]
      _ = c * R := mul_comm R c
  · intro h
    apply mul_left_cancel₀ hR.ne'
    calc
      R * ((m + n) (γ s) * -Real.sin (s / R - θ₀))
        = (m + n) (γ s) * (R * -Real.sin (s / R - θ₀)) := by ring
      _ = c * R := h
      _ = R * c := mul_comm c R

/-- Squared-product characterization for a circle $\gamma(s) = R(\cos(s/R), \sin(s/R))$ of radius
$R > 0$ to have constant tangential curvature $\kappa_t = c \neq 0$ at $\gamma(s)$:
$(m + n)(\gamma(s))^2 (R^2 - (x\cos\theta_0 + y\sin\theta_0)^2) = c^2 R^2$ together with the sign
condition $-(m + n)(\gamma(s)) c \sin(s/R - \theta_0) > 0$. -/
theorem circle_const_tangentialCurvature_sq_iff {θ₀ R c s : ℝ}
    {m n : EuclideanSpace ℝ (Fin 2) → ℝ} (hR : 0 < R) (hc : c ≠ 0) :
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ R • dirVec (t / R)
    tangentialCurvature (CLConnection.ofAngle θ₀ m n) γ s = c ↔
      (m + n) (γ s) ^ 2 * (R ^ 2 - (γ s 0 * Real.cos θ₀ + γ s 1 * Real.sin θ₀) ^ 2) =
          c ^ 2 * R ^ 2 ∧
        0 < -(m + n) (γ s) * c * Real.sin (s / R - θ₀) := by
  dsimp only
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ R • dirVec (t / R)
  have hproj : γ s 0 * Real.cos θ₀ + γ s 1 * Real.sin θ₀ = R * Real.cos (s / R - θ₀) :=
    circle_proj_eq θ₀ R s
  have hrad : R ^ 2 - (γ s 0 * Real.cos θ₀ + γ s 1 * Real.sin θ₀) ^ 2 =
      R ^ 2 * Real.sin (s / R - θ₀) ^ 2 := by
    rw [hproj]
    have hcs := Real.cos_sq_add_sin_sq (s / R - θ₀)
    calc
      R ^ 2 - (R * Real.cos (s / R - θ₀)) ^ 2
        = R ^ 2 * (1 - Real.cos (s / R - θ₀) ^ 2) := by ring
      _ = R ^ 2 * Real.sin (s / R - θ₀) ^ 2 := by rw [← hcs]; ring
  rw [hrad, tangentialCurvature_def, CLConnection.ofAngle_W, CLConnection.ofAngle_m,
    CLConnection.ofAngle_n, circle_inner_dirVec hR]
  change (m + n) (γ s) * (-Real.sin (s / R - θ₀)) = c ↔ _
  set A := (m + n) (γ s)
  set S := Real.sin (s / R - θ₀)
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · calc
        A ^ 2 * (R ^ 2 * S ^ 2) = (A * (-S)) ^ 2 * R ^ 2 := by ring
        _ = c ^ 2 * R ^ 2 := by rw [h]
    · have hpos : 0 < c ^ 2 := sq_pos_of_ne_zero hc
      calc
        0 < c ^ 2 := hpos
        _ = c * (A * (-S)) := by rw [h, sq]
        _ = -A * c * S := by ring
  · rintro ⟨hsq, hsign⟩
    have hsq' : (A * (-S) - c) * (A * (-S) + c) * R ^ 2 = 0 := by
      calc
        (A * (-S) - c) * (A * (-S) + c) * R ^ 2
          = A ^ 2 * (R ^ 2 * S ^ 2) - c ^ 2 * R ^ 2 := by ring
        _ = 0 := sub_eq_zero.mpr hsq
    have hR2 : R ^ 2 ≠ 0 := pow_ne_zero 2 hR.ne'
    have hprod0 : (A * (-S) - c) * (A * (-S) + c) = 0 :=
      (mul_eq_zero.mp hsq').resolve_right hR2
    rcases mul_eq_zero.mp hprod0 with hminus | hplus
    · exact sub_eq_zero.mp hminus
    · exfalso
      have hneg : A * (-S) = -c := eq_neg_of_add_eq_zero_left hplus
      have h1 : -A * c * S = (A * (-S)) * c := by ring
      rw [h1, hneg] at hsign
      nlinarith [sq_nonneg c]

end Papers.arxiv_2606_26864

end
