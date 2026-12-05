module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nabadwip Sarkar, Pradip Das, "Sharp Hankel
   and Hermitian--Toeplitz Determinants Involving Logarithmic and Inverse Logarithmic
   Coefficients for the class \(\mathcal{S}_{car}^*\)", arXiv:2608.05915,
   https://arxiv.org/abs/2608.05915. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.StarlikeRadius.AlgebraicKernels
public import PaperLib.Analysis.UnivalentFunctions.CaratheodoryOrderThree
public import PaperLib.Analysis.UnivalentFunctions.QuadraticDiscMax
public import PaperLib.Analysis.UnivalentFunctions.StarlikeLogarithmic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Exponential

/-!
# Cardioid Starlike Properties, Hermitian--Toeplitz Determinants, and Section 2 Lemmas

This module formalizes the paper-specific results from Section 1 and the auxiliary lemmas from
Section 2 of N. Sarkar and P. Das (`arXiv:2608.05915`, `NS_PD.tex`),
built directly on the canonical `PaperLib` carriers `Complex.cardioidKernel`,
`Complex.IsCardioidStarlike`, `Complex.coeffHankelDet`, `Complex.logHankelDet`,
`Complex.invLogHankelDet`, and `Complex.choiKimSugawaY`:

- The cardioid boundary curve $\Delta_C$ (`cardioidCurve`), unit-circle image property of
  `Complex.cardioidKernel`, Carathéodory membership (`isNormalizedCaratheodory_cardioidKernel`),
  starlikeness, univalence, rotational invariance, Carathéodory realization, exponential witness
  criterion, Koebe non-membership, and exact coefficient formulas (`\eqref{eq:coeff1}`).
- The Hermitian--Toeplitz matrix and determinant $T_{q,n}$ (`hermitianToeplitzMatrix`,
  `hermitianToeplitzDet`) together with the closed formula `\eqref{eq:HT31}` for $T_{3,1}(f)$.
- Section 2 lemmas: the second-order Carathéodory coefficient parameterization, the third-order
  Carathéodory coefficient parameterization and extremal
  uniqueness statements, and the Choi--Kim--Sugawa quadratic disc maximum.

## Main declarations

- `cardioidCurve`, `mem_cardioidCurve_iff`, `cardioidKernel_mem_cardioidCurve`,
  `isNormalizedCaratheodory_cardioidKernel`
- `isStarlikeOfOrder_zero_of_isCardioidStarlike`, `isSchlicht_of_isCardioidStarlike`,
  `isCardioidStarlike_conj_unit`, `exists_isCardioidStarlike_of_isNormalizedCaratheodory`,
  `isCardioidStarlike_mul_exp`, `not_isCardioidStarlike_koebeFun`
- `hermitianToeplitzMatrix`, `hermitianToeplitzMatrix_apply`, `hermitianToeplitzDet`,
  `hermitianToeplitzDet_def`, `hermitianToeplitzDet_three_one_eq_ofReal`,
  `hermitianToeplitzDet_three_one_im_eq_zero`, `hermitianToeplitzDet_three_one_re_eq`
- `cardioidStarlike_coeff_eq_of_logDerivNormalized_eq`,
  `cardioidStarlike_exists_isNormalizedCaratheodory_coeffs`,
  `cardioidStarlike_exists_isNormalizedCaratheodory_coeffs_nonneg`
- `lem_coeff1`, `lem_coeff2`, `lem_coeff2_unique_one`, `lem_coeff2_unique_two`,
  `lem_coeff2_unique_three`, `lem_max`

## Source correspondence

In `NS_PD.tex` (`arXiv:2608.05915`):

- Section 1 (cardioid $\phi$, $\Delta_C$, $\mathcal{S}_{car}^*$, `\eqref{eq:HT}`,
  `\eqref{eq:HT31}`):
  `Complex.cardioidKernel`, `cardioidCurve`, `cardioidKernel_mem_cardioidCurve`,
  `Complex.IsCardioidStarlike`, `hermitianToeplitzMatrix`, `hermitianToeplitzDet`,
  `hermitianToeplitzDet_three_one_re_eq`.
- Section 2 (`\label{lem:coeff1}`, `\label{lem:coeff2}` and uniqueness remarks):
  `lem_coeff1`, `lem_coeff2`, `lem_coeff2_unique_one`, `lem_coeff2_unique_two`,
  `lem_coeff2_unique_three`, `lem_max`.
- Section 3 (`\eqref{eq:sub1}`, `\eqref{eq:wtop}`, `\eqref{eq:coeff1}`):
  `cardioidStarlike_coeff_eq_of_logDerivNormalized_eq`,
  `cardioidStarlike_exists_isNormalizedCaratheodory_coeffs`.
-/

public section

namespace Papers.arxiv_2608_05915

open Complex PaperLib.Complex Filter Metric Set Topology

/-! ### Cardioid mapping and boundary curve -/

section Cardioid

private lemma cardioidKernel_re (z : ℂ) :
    (cardioidKernel z).re = 1 + 4 / 3 * z.re + 2 / 3 * (z.re ^ 2 - z.im ^ 2) := by
  rw [cardioidKernel_apply]
  simp only [add_re, one_re, mul_re, div_ofNat_re, re_ofNat, div_ofNat_im, im_ofNat,
    zero_div, zero_mul, sub_zero, sq, mul_im]

private lemma cardioidKernel_im (z : ℂ) :
    (cardioidKernel z).im = 4 / 3 * z.im + 4 / 3 * (z.re * z.im) := by
  rw [cardioidKernel_apply]
  simp only [add_im, one_im, mul_im, div_ofNat_re, re_ofNat, div_ofNat_im, im_ofNat,
    zero_div, zero_mul, add_zero, sq, mul_re, zero_add]
  ring

/-- `Complex.cardioidKernel` belongs to the normalized Carathéodory class $\mathcal{P}$. -/
theorem isNormalizedCaratheodory_cardioidKernel : IsNormalizedCaratheodory cardioidKernel := by
  rw [isNormalizedCaratheodory_iff, isCaratheodoryOnDisc_iff]
  exact ⟨⟨differentiableOn_cardioidKernel, fun _ hz ↦ (re_pos_cardioidKernel hz).le⟩,
    cardioidKernel_zero⟩

/-- The cardioid boundary curve
$\Delta_C = \{x + i y : (9x^2 + 9y^2 - 18x + 5)^2 - 16(9x^2 + 9y^2 - 6x + 1) = 0\}$. -/
@[expose]
def cardioidCurve : Set ℂ :=
  {w : ℂ |
    (9 * w.re ^ 2 + 9 * w.im ^ 2 - 18 * w.re + 5) ^ 2 -
      16 * (9 * w.re ^ 2 + 9 * w.im ^ 2 - 6 * w.re + 1) = 0}

/-- Membership characterization for `cardioidCurve`. -/
@[simp, grind =]
theorem mem_cardioidCurve_iff {w : ℂ} :
    w ∈ cardioidCurve ↔
      (9 * w.re ^ 2 + 9 * w.im ^ 2 - 18 * w.re + 5) ^ 2 -
        16 * (9 * w.re ^ 2 + 9 * w.im ^ 2 - 6 * w.re + 1) = 0 := Iff.rfl

/-- `Complex.cardioidKernel` maps the unit circle `‖z‖ = 1` into `cardioidCurve`. -/
theorem cardioidKernel_mem_cardioidCurve {z : ℂ} (hz : ‖z‖ = 1) :
    cardioidKernel z ∈ cardioidCurve := by
  have hsq : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h1 : ‖z‖ ^ 2 = 1 := by rw [hz]; norm_num
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h1
    linarith
  rw [mem_cardioidCurve_iff, cardioidKernel_re, cardioidKernel_im]
  have hy2 : z.im ^ 2 = 1 - z.re ^ 2 := by linarith
  have h1 : 9 * (1 + 4 / 3 * z.re + 2 / 3 * (z.re ^ 2 - z.im ^ 2)) ^ 2 +
      9 * (4 / 3 * z.im + 4 / 3 * (z.re * z.im)) ^ 2 -
      18 * (1 + 4 / 3 * z.re + 2 / 3 * (z.re ^ 2 - z.im ^ 2)) + 5 =
      16 * (1 + z.re) := by
    have : (1 + 4 / 3 * z.re + 2 / 3 * (z.re ^ 2 - z.im ^ 2)) =
        1 / 3 + 4 / 3 * z.re + 4 / 3 * z.re ^ 2 := by linarith
    rw [this]
    linear_combination 16 * (1 + z.re) ^ 2 * hy2
  have h2 : 9 * (1 + 4 / 3 * z.re + 2 / 3 * (z.re ^ 2 - z.im ^ 2)) ^ 2 +
      9 * (4 / 3 * z.im + 4 / 3 * (z.re * z.im)) ^ 2 -
      6 * (1 + 4 / 3 * z.re + 2 / 3 * (z.re ^ 2 - z.im ^ 2)) + 1 =
      16 * (1 + z.re) ^ 2 := by
    have : (1 + 4 / 3 * z.re + 2 / 3 * (z.re ^ 2 - z.im ^ 2)) =
        1 / 3 + 4 / 3 * z.re + 4 / 3 * z.re ^ 2 := by linarith
    rw [this]
    linear_combination 16 * (1 + z.re) ^ 2 * hy2
  rw [h1, h2]
  ring

end Cardioid

/-! ### Properties and realizations of $\mathcal{S}_{car}^*$ (`Complex.IsCardioidStarlike`) -/

section CardioidStarlike

/-- Every function in $\mathcal{S}_{car}^*$ is starlike of order `0` on `Metric.ball (0 : ℂ) 1`. -/
theorem isStarlikeOfOrder_zero_of_isCardioidStarlike {f : ℂ → ℂ} (hf : IsCardioidStarlike f) :
    IsStarlikeOfOrder 0 f :=
  ((isCardioidStarlike_iff f).mp hf).isStarlikeOfOrder_zero isNormalizedCaratheodory_cardioidKernel

/-- Every function in $\mathcal{S}_{car}^*$ is univalent (`Complex.IsSchlicht`) on the open unit
disc. -/
theorem isSchlicht_of_isCardioidStarlike {f : ℂ → ℂ} (hf : IsCardioidStarlike f) :
    IsSchlicht f :=
  ((isCardioidStarlike_iff f).mp hf).isSchlicht isNormalizedCaratheodory_cardioidKernel

/-- The class $\mathcal{S}_{car}^*$ is invariant under unit-scalar conjugation
$f \mapsto (z \mapsto u^{-1} f(u z))$ with $|u| = 1$. -/
theorem isCardioidStarlike_conj_unit {f : ℂ → ℂ} (hf : IsCardioidStarlike f) {u : ℂ}
    (hu : ‖u‖ = 1) : IsCardioidStarlike (fun z ↦ u⁻¹ * f (u * z)) := by
  have hm := (isCardioidStarlike_iff f).mp hf
  have hfA := hm.isNormalizedAnalytic
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (hu.symm ▸ one_ne_zero)
  have hmaps : MapsTo (fun z : ℂ ↦ u * z) (Metric.ball 0 1) (Metric.ball 0 1) := by
    intro z hz
    simp only [Metric.mem_ball, dist_zero_right, norm_mul, hu, one_mul] at hz ⊢
    exact hz
  have hnorm_rot : IsNormalizedAnalytic (fun z ↦ u⁻¹ * f (u * z)) := hfA.conj_unit hu
  have hdslope_rot : ∀ z : ℂ, dslope (fun w ↦ u⁻¹ * f (u * w)) 0 z = dslope f 0 (u * z) := by
    intro z
    by_cases hz : z = 0
    · rw [hz, mul_zero, hnorm_rot.dslope_zero, hfA.dslope_zero]
    · rw [hnorm_rot.dslope_eq_div hz, hfA.dslope_eq_div (mul_ne_zero hu0 hz)]
      field_simp [hu0, hz]
  have hne_rot : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      dslope (fun w ↦ u⁻¹ * f (u * w)) 0 z ≠ 0 := by
    intro z hz
    rw [hdslope_rot z]
    exact hm.dslope_ne_zero (hmaps hz)
  have hlog_rot : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      logDerivNormalized (fun w ↦ u⁻¹ * f (u * w)) z = logDerivNormalized f (u * z) := by
    intro z hz
    have hdq : HasDerivAt (dslope f 0) (deriv (dslope f 0) (u * z)) (u * z) :=
      (hfA.differentiableOn_dslope.differentiableAt (isOpen_ball.mem_nhds (hmaps hz))).hasDerivAt
    have hlin : HasDerivAt (fun w : ℂ ↦ u * w) u z := by
      simpa using (hasDerivAt_id z).const_mul u
    have hcomp : HasDerivAt (fun w : ℂ ↦ dslope f 0 (u * w))
        (deriv (dslope f 0) (u * z) * u) z := hdq.comp z hlin
    rw [show (fun w : ℂ ↦ dslope f 0 (u * w)) = dslope (fun w ↦ u⁻¹ * f (u * w)) 0 from
      (funext hdslope_rot).symm] at hcomp
    rw [logDerivNormalized_def, logDerivNormalized_def, hcomp.deriv, hdslope_rot z]
    ring
  obtain ⟨ω, hω, hEq⟩ := isSubordinate_iff.mp hm.isSubordinate
  rw [isCardioidStarlike_iff, isMaMindaStarlike_iff]
  refine ⟨hnorm_rot, hne_rot, isSubordinate_iff.mpr ?_⟩
  let ωu : ℂ → ℂ := fun z ↦ ω (u * z)
  have hωu : IsSchwarzMap ωu := by
    rw [isSchwarzMap_iff]
    refine ⟨hω.differentiableOn.comp ((differentiableOn_const u).mul differentiableOn_id) hmaps,
      fun z hz ↦ hω.mapsTo (hmaps hz), by simp [ωu, hω.map_zero]⟩
  refine ⟨ωu, hωu, fun z hz ↦ ?_⟩
  rw [hlog_rot z hz, hEq (hmaps hz)]
  rfl

/-- Every normalized Carathéodory function $p \in \mathcal{P}$ realizes a function
$f \in \mathcal{S}_{car}^*$ with
$L_f(z) = \phi\bigl((p(z) - 1)/(p(z) + 1)\bigr)$ on $\mathbb{D}$. -/
theorem exists_isCardioidStarlike_of_isNormalizedCaratheodory {p : ℂ → ℂ}
    (hp : IsNormalizedCaratheodory p) :
    ∃ f : ℂ → ℂ, IsCardioidStarlike f ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        logDerivNormalized f z = cardioidKernel (cayleySchwarzMap p z) := by
  obtain ⟨hω_diff, hω0, hω_norm, _⟩ := hp.cayleySchwarzMap_spec
  have hω_maps : MapsTo (cayleySchwarzMap p) (Metric.ball 0 1) (Metric.ball 0 1) := by
    intro z hz
    have hz1 : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    exact Metric.mem_ball.mpr (by simpa [dist_zero_right] using (hω_norm z hz).trans_lt hz1)
  have hω_schwarz : IsSchwarzMap (cayleySchwarzMap p) :=
    isSchwarzMap_iff.mpr ⟨hω_diff, hω_maps, hω0⟩
  let u : ℂ → ℂ := fun z ↦ cardioidKernel (cayleySchwarzMap p z)
  have hu_diff : DifferentiableOn ℂ u (Metric.ball 0 1) :=
    differentiableOn_cardioidKernel.comp hω_diff hω_maps
  have hu0 : u 0 = 1 := by
    dsimp [u]
    rw [hω0, cardioidKernel_zero]
  obtain ⟨f, hfA, hfne, hflog⟩ := exists_isNormalizedAnalytic_logDerivNormalized_eq hu_diff hu0
  refine ⟨f, ?_, hflog⟩
  rw [isCardioidStarlike_iff, isMaMindaStarlike_iff]
  exact ⟨hfA, hfne, isSubordinate_iff.mpr ⟨cayleySchwarzMap p, hω_schwarz, fun _ hz ↦ hflog _ hz⟩⟩

/-- Explicit exponential criterion for membership in $\mathcal{S}_{car}^*$: if $g$ is holomorphic
on $\mathbb{D}$ with $g(0) = 0$ and $1 + z g'(z) = \phi(\omega(z))$ for a Schwarz map $\omega$,
then $f(z) = z \exp(g(z))$ belongs to $\mathcal{S}_{car}^*$ with $L_f(z) = \phi(\omega(z))$. -/
theorem isCardioidStarlike_mul_exp {g ω : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hg0 : g 0 = 0) (hω : IsSchwarzMap ω)
    (hode : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 + z * deriv g z = cardioidKernel (ω z)) :
    IsCardioidStarlike (fun z ↦ z * Complex.exp (g z)) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        logDerivNormalized (fun z ↦ z * Complex.exp (g z)) z = cardioidKernel (ω z) := by
  let f : ℂ → ℂ := fun z ↦ z * Complex.exp (g z)
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1) :=
    differentiableOn_id.mul (hg.cexp)
  have hf0 : f 0 = 0 := by simp [f]
  have hfd0 : deriv f 0 = 1 := by
    have hg_at : HasDerivAt g (deriv g 0) 0 :=
      (hg.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasDerivAt
    have hmul := (hasDerivAt_id' (0 : ℂ)).fun_mul hg_at.cexp
    simpa [f, hg0] using hmul.deriv
  have hfA : IsNormalizedAnalytic f := isNormalizedAnalytic_iff.mpr ⟨hf_diff, hf0, hfd0⟩
  have hdslope : ∀ z : ℂ, dslope f 0 z = Complex.exp (g z) := by
    intro z
    by_cases hz : z = 0
    · rw [hz, hfA.dslope_zero, hg0, Complex.exp_zero]
    · rw [hfA.dslope_eq_div hz]
      simp [f, hz]
  have hfne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0 := by
    intro z _
    rw [hdslope z]
    exact Complex.exp_ne_zero _
  have hlog : ∀ z ∈ Metric.ball (0 : ℂ) 1, logDerivNormalized f z = cardioidKernel (ω z) := by
    intro z hz
    have hg_at : HasDerivAt g (deriv g z) z :=
      (hg.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hexp : HasDerivAt (fun w ↦ Complex.exp (g w)) (Complex.exp (g z) * deriv g z) z :=
      hg_at.cexp
    rw [show (fun w ↦ Complex.exp (g w)) = dslope f 0 from (funext hdslope).symm] at hexp
    rw [logDerivNormalized_def, hexp.deriv, hdslope z]
    have hne := Complex.exp_ne_zero (g z)
    rw [← hode z hz]
    field_simp [hne]
  refine ⟨?_, hlog⟩
  rw [isCardioidStarlike_iff, isMaMindaStarlike_iff]
  exact ⟨hfA, hfne, isSubordinate_iff.mpr ⟨ω, hω, fun _ hz ↦ hlog _ hz⟩⟩

/-- The Koebe function $k(z) = z / (1 - z)^2$ does not belong to $\mathcal{S}_{car}^*$ (negative
witness showing $\mathcal{S}_{car}^* \subsetneq \mathcal{S}^*(0)$). -/
theorem not_isCardioidStarlike_koebeFun : ¬ IsCardioidStarlike koebeFun := by
  intro h
  obtain ⟨ω, hω, hEq⟩ := isSubordinate_iff.mp ((isCardioidStarlike_iff koebeFun).mp h).isSubordinate
  let z₀ : ℂ := (4 / 5 : ℂ)
  have hz : z₀ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right]
    dsimp [z₀]
    rw [show (4 / 5 : ℂ) = ((4 / 5 : ℝ) : ℂ) by norm_num, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hlog : logDerivNormalized koebeFun z₀ = 9 := by
    have hk := isStarlikeOfOrder_zero_koebeFun
    have hne0 : z₀ ≠ 0 := by dsimp [z₀]; norm_num
    have h1sub : (1 : ℂ) - z₀ ≠ 0 := by dsimp [z₀]; norm_num
    have hk_ne : koebeFun z₀ ≠ 0 := by
      rw [koebeFun_apply]
      exact div_ne_zero hne0 (pow_ne_zero 2 h1sub)
    have hdiff : DifferentiableAt ℂ koebeFun z₀ :=
      (isNormalizedHolomorphicOn_ball_iff.mp hk.1).differentiableOn.differentiableAt
        (isOpen_ball.mem_nhds hz)
    have hder : deriv koebeFun z₀ = 225 := by
      have hd1 : HasDerivAt (fun w : ℂ ↦ (1 - w) ^ 2) (-2 * (1 - z₀)) z₀ := by
        have hsub : HasDerivAt (fun w : ℂ ↦ (1 : ℂ) - w) (-1) z₀ :=
          (hasDerivAt_id' _).const_sub 1
        refine (hsub.fun_pow 2).congr_deriv ?_
        ring
      have hdiv := (hasDerivAt_id' z₀).fun_div hd1 (pow_ne_zero 2 h1sub)
      rw [show (fun w : ℂ ↦ w / (1 - w) ^ 2) = koebeFun from
        funext fun w ↦ (koebeFun_apply w).symm] at hdiv
      rw [hdiv.deriv]
      dsimp [z₀]
      norm_num
    rw [logDerivNormalized_eq_mul_deriv_div hdiff
      (isNormalizedHolomorphicOn_ball_iff.mp hk.1).map_zero hne0 hk_ne, hder, koebeFun_apply]
    dsimp [z₀]
    norm_num
  have hbd : ‖cardioidKernel (ω z₀)‖ < 3 := by
    have hw : ‖ω z₀‖ < 1 := by
      simpa [Metric.mem_ball, dist_zero_right] using hω.mapsTo hz
    rw [cardioidKernel_apply]
    have h1 : ‖(1 : ℂ) + (4 / 3 : ℂ) * ω z₀ + (2 / 3 : ℂ) * ω z₀ ^ 2‖ ≤
        ‖(1 : ℂ)‖ + ‖(4 / 3 : ℂ) * ω z₀‖ + ‖(2 / 3 : ℂ) * ω z₀ ^ 2‖ := by
      have ha := norm_add_le ((1 : ℂ) + (4 / 3 : ℂ) * ω z₀) ((2 / 3 : ℂ) * ω z₀ ^ 2)
      have hb := norm_add_le (1 : ℂ) ((4 / 3 : ℂ) * ω z₀)
      linarith
    have h43 : ‖(4 / 3 : ℂ)‖ = 4 / 3 := by
      rw [show (4 / 3 : ℂ) = ((4 / 3 : ℝ) : ℂ) by norm_num, Complex.norm_real]
      norm_num
    have h23 : ‖(2 / 3 : ℂ)‖ = 2 / 3 := by
      rw [show (2 / 3 : ℂ) = ((2 / 3 : ℝ) : ℂ) by norm_num, Complex.norm_real]
      norm_num
    simp only [norm_one, norm_mul, norm_pow, h43, h23] at h1
    nlinarith [norm_nonneg (ω z₀)]
  have heq := hEq hz
  dsimp only [Function.comp_apply] at heq
  rw [hlog] at heq
  rw [← heq] at hbd
  norm_num at hbd

end CardioidStarlike

/-! ### Hermitian--Toeplitz determinants -/

section HermitianToeplitzDeterminants

/-- The $q \times q$ Hermitian--Toeplitz matrix associated to a sequence `a : ℕ → ℂ` starting at
index `n`, with $(i, j)$-entry $a_{n + j - i}$ for $i \le j$ and $\overline{a_{n + i - j}}$ for
$i > j$. -/
@[expose]
def hermitianToeplitzMatrix (a : ℕ → ℂ) (q n : ℕ) : Matrix (Fin q) (Fin q) ℂ :=
  Matrix.of fun i j ↦
    if i.1 ≤ j.1 then a (n + (j.1 - i.1)) else starRingEnd ℂ (a (n + (i.1 - j.1)))

/-- Entry formula for `hermitianToeplitzMatrix`. -/
@[simp, grind =]
theorem hermitianToeplitzMatrix_apply (a : ℕ → ℂ) (q n : ℕ) (i j : Fin q) :
    hermitianToeplitzMatrix a q n i j =
      if i.1 ≤ j.1 then a (n + (j.1 - i.1)) else starRingEnd ℂ (a (n + (i.1 - j.1))) := rfl

/-- The Hermitian--Toeplitz determinant $T_{q,n}(a)$ (`\eqref{eq:HT}`). -/
@[expose]
noncomputable def hermitianToeplitzDet (a : ℕ → ℂ) (q n : ℕ) : ℂ :=
  (hermitianToeplitzMatrix a q n).det

/-- Definitional formula for `hermitianToeplitzDet`. -/
theorem hermitianToeplitzDet_def (a : ℕ → ℂ) (q n : ℕ) :
    hermitianToeplitzDet a q n = (hermitianToeplitzMatrix a q n).det := rfl

/-- Third-order Hermitian--Toeplitz determinant formula (`\eqref{eq:HT31}`): whenever $a_1 = 1$,
$T_{3,1}(a) = 2\,\mathrm{Re}(a_2^2 \overline{a_3}) - 2|a_2|^2 - |a_3|^2 + 1 \in \mathbb{R}$. -/
theorem hermitianToeplitzDet_three_one_eq_ofReal {a : ℕ → ℂ} (ha1 : a 1 = 1) :
    hermitianToeplitzDet a 3 1 =
      ((2 * (a 2 ^ 2 * starRingEnd ℂ (a 3)).re - 2 * ‖a 2‖ ^ 2 - ‖a 3‖ ^ 2 + 1 : ℝ) : ℂ) := by
  rw [hermitianToeplitzDet_def, Matrix.det_fin_three]
  simp only [hermitianToeplitzMatrix_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
    Nat.le_refl, Nat.zero_le, (by decide : 1 ≤ 2), not_le.mpr Nat.zero_lt_one,
    not_le.mpr (by decide : 0 < 2), not_le.mpr (by decide : 1 < 2),
    ↓reduceIte, Nat.sub_self, Nat.sub_zero, Nat.reduceSub, add_zero, ha1]
  have hre : ((2 * (a 2 ^ 2 * starRingEnd ℂ (a 3)).re : ℝ) : ℂ) =
      a 2 ^ 2 * starRingEnd ℂ (a 3) + starRingEnd ℂ (a 2 ^ 2 * starRingEnd ℂ (a 3)) := by
    rw [← Complex.add_conj]
  have h2 : (‖a 2‖ : ℂ) ^ 2 = a 2 * starRingEnd ℂ (a 2) := by
    rw [← ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]
  have h3 : (‖a 3‖ : ℂ) ^ 2 = a 3 * starRingEnd ℂ (a 3) := by
    rw [← ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]
  have hconj : starRingEnd ℂ (a 2 ^ 2 * starRingEnd ℂ (a 3)) =
      (starRingEnd ℂ (a 2)) ^ 2 * a 3 := by
    simp
  push_cast
  rw [show (2 : ℂ) * ((a 2 ^ 2 * starRingEnd ℂ (a 3)).re : ℂ) =
      ((2 * (a 2 ^ 2 * starRingEnd ℂ (a 3)).re : ℝ) : ℂ) by push_cast; ring,
    hre, hconj, h2, h3]
  ring

/-- For any normalized analytic function $f \in \mathcal{A}$, the third-order Hermitian--Toeplitz
determinant $T_{3,1}(f)$ has zero imaginary part. -/
theorem hermitianToeplitzDet_three_one_im_eq_zero {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    (hermitianToeplitzDet (taylorCoeffZero f) 3 1).im = 0 := by
  have ha1 : taylorCoeffZero f 1 = 1 := by rw [taylorCoeffZero_one, hf.deriv_zero]
  rw [hermitianToeplitzDet_three_one_eq_ofReal ha1, ofReal_im]

/-- For any normalized analytic function $f \in \mathcal{A}$, the real value of $T_{3,1}(f)$
satisfies `\eqref{eq:HT31}`:
$T_{3,1}(f) = 2\,\mathrm{Re}(a_2^2 \overline{a_3}) - 2|a_2|^2 - |a_3|^2 + 1$. -/
theorem hermitianToeplitzDet_three_one_re_eq {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    (hermitianToeplitzDet (taylorCoeffZero f) 3 1).re =
      2 * (taylorCoeffZero f 2 ^ 2 * starRingEnd ℂ (taylorCoeffZero f 3)).re -
        2 * ‖taylorCoeffZero f 2‖ ^ 2 - ‖taylorCoeffZero f 3‖ ^ 2 + 1 := by
  have ha1 : taylorCoeffZero f 1 = 1 := by rw [taylorCoeffZero_one, hf.deriv_zero]
  rw [hermitianToeplitzDet_three_one_eq_ofReal ha1, ofReal_re]

end HermitianToeplitzDeterminants

/-! ### Coefficient relations for $\mathcal{S}_{car}^*$ (`\eqref{eq:coeff1}`) -/

section CardioidCoefficients

private lemma cardioidKernel_comp_coeffs {ω : ℂ → ℂ} (hω : DifferentiableOn ℂ ω (Metric.ball 0 1))
    (hω0 : ω 0 = 0) :
    let u : ℂ → ℂ := fun z ↦ cardioidKernel (ω z)
    let w₁ : ℂ := deriv ω 0
    let w₂ : ℂ := iteratedDeriv 2 ω 0 / 2
    let w₃ : ℂ := iteratedDeriv 3 ω 0 / 6
    deriv u 0 = 4 / 3 * w₁ ∧
      iteratedDeriv 2 u 0 / 2 = 4 / 3 * w₂ + 2 / 3 * w₁ ^ 2 ∧
      iteratedDeriv 3 u 0 / 6 = 4 / 3 * w₃ + 4 / 3 * w₁ * w₂ := by
  intro u w₁ w₂ w₃
  have hω_an : AnalyticAt ℂ ω 0 :=
    hω.analyticAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
  have hsq_coeff :
      deriv (fun z ↦ ω z ^ 2) 0 = 0 ∧
        iteratedDeriv 2 (fun z ↦ ω z ^ 2) 0 / 2 = w₁ ^ 2 ∧
        iteratedDeriv 3 (fun z ↦ ω z ^ 2) 0 / 6 = 2 * w₁ * w₂ := by
    have hfun : (fun z ↦ ω z ^ 2) = ω * ω := by ext z; simp [sq]
    rw [hfun]
    have h1 : deriv (ω * ω) 0 = 0 := by
      have hd := (hω_an.differentiableAt.hasDerivAt).mul (hω_an.differentiableAt.hasDerivAt)
      rw [hd.deriv, hω0]
      ring
    have h2 : iteratedDeriv 2 (ω * ω) 0 = 2 * w₁ ^ 2 := by
      rw [iteratedDeriv_mul hω_an.contDiffAt hω_an.contDiffAt]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
        Nat.sub_self, Nat.reduceSub, Nat.choose_zero_right, Nat.choose_one_right,
        Nat.choose_self, Nat.cast_one, Nat.cast_ofNat, iteratedDeriv_zero, iteratedDeriv_one,
        hω0, w₁]
      ring
    have h3 : iteratedDeriv 3 (ω * ω) 0 = 12 * w₁ * w₂ := by
      rw [iteratedDeriv_mul hω_an.contDiffAt hω_an.contDiffAt]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
        Nat.sub_self, Nat.reduceSub, Nat.choose_zero_right, Nat.choose_one_right,
        Nat.choose_self, iteratedDeriv_zero, iteratedDeriv_one, hω0, w₁, w₂]
      norm_num
      ring
    refine ⟨h1, by rw [h2]; ring, by rw [h3]; ring⟩
  have hωsq_an : AnalyticAt ℂ (fun z ↦ ω z ^ 2) 0 := hω_an.pow 2
  have hu_eq : u = fun z ↦ (1 : ℂ) + ((4 / 3 : ℂ) * ω z + (2 / 3 : ℂ) * ω z ^ 2) := by
    ext z
    simp [u, cardioidKernel_apply, add_assoc]
  have hcd_const : ContDiffAt ℂ ⊤ (fun _ : ℂ ↦ (1 : ℂ)) 0 := contDiffAt_const
  have hcd_w : ContDiffAt ℂ ⊤ (fun z ↦ (4 / 3 : ℂ) * ω z) 0 :=
    contDiffAt_const.mul hω_an.contDiffAt
  have hcd_wsq : ContDiffAt ℂ ⊤ (fun z ↦ (2 / 3 : ℂ) * ω z ^ 2) 0 :=
    contDiffAt_const.mul hωsq_an.contDiffAt
  have hiter : ∀ n : ℕ, 1 ≤ n →
      iteratedDeriv n u 0 =
        (4 / 3 : ℂ) * iteratedDeriv n ω 0 +
          (2 / 3 : ℂ) * iteratedDeriv n (fun z ↦ ω z ^ 2) 0 := by
    intro n hn
    rw [hu_eq, iteratedDeriv_fun_add (hcd_const.of_le le_top) ((hcd_w.add hcd_wsq).of_le le_top),
      iteratedDeriv_const, ite_eq_right (fun h ↦ ((by omega : n ≠ 0) h).elim), zero_add,
      iteratedDeriv_fun_add (hcd_w.of_le le_top) (hcd_wsq.of_le le_top),
      iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]
  have hu1 : deriv u 0 = 4 / 3 * w₁ := by
    have h := hiter 1 le_rfl
    rw [iteratedDeriv_one, iteratedDeriv_one, iteratedDeriv_one, hsq_coeff.1] at h
    rw [h]
    ring
  have hu2 : iteratedDeriv 2 u 0 / 2 = 4 / 3 * w₂ + 2 / 3 * w₁ ^ 2 := by
    have h := hiter 2 (by decide)
    rw [h]
    linear_combination (2 / 3 : ℂ) * hsq_coeff.2.1
  have hu3 : iteratedDeriv 3 u 0 / 6 = 4 / 3 * w₃ + 4 / 3 * w₁ * w₂ := by
    have h := hiter 3 (by decide)
    rw [h]
    linear_combination (2 / 3 : ℂ) * hsq_coeff.2.2
  exact ⟨hu1, hu2, hu3⟩

/-- Exact Taylor, logarithmic, and inverse logarithmic coefficient formulas (`\eqref{eq:coeff1}`,
`\eqref{eq:gamma}`, `\eqref{eq:invlogcoeff}`) for $f \in \mathcal{S}_{car}^*$ linked to
$p \in \mathcal{P}$ via $L_f(z) = \phi\bigl((p(z) - 1)/(p(z) + 1)\bigr)$. -/
theorem cardioidStarlike_coeff_eq_of_logDerivNormalized_eq {f p : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0)
    (hp : IsNormalizedCaratheodory p)
    (heq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      logDerivNormalized f z = cardioidKernel (cayleySchwarzMap p z)) :
    let c₁ : ℂ := deriv p 0
    let c₂ : ℂ := iteratedDeriv 2 p 0 / 2
    let c₃ : ℂ := iteratedDeriv 3 p 0 / 6
    taylorCoeffZero f 2 = 2 / 3 * c₁ ∧
      taylorCoeffZero f 3 = 1 / 3 * c₂ + 5 / 36 * c₁ ^ 2 ∧
      taylorCoeffZero f 4 = -(1 / 162) * c₁ ^ 3 + 1 / 9 * c₁ * c₂ + 2 / 9 * c₃ ∧
      logCoeff f 1 = 1 / 3 * c₁ ∧
      logCoeff f 2 = 1 / 6 * c₂ - 1 / 24 * c₁ ^ 2 ∧
      logCoeff f 3 = 1 / 9 * c₃ - 1 / 18 * c₁ * c₂ ∧
      invLogCoeff f 1 = -(1 / 3) * c₁ ∧
      invLogCoeff f 2 = -(1 / 6) * c₂ + 19 / 72 * c₁ ^ 2 ∧
      invLogCoeff f 3 = -(1 / 9) * c₃ + 7 / 18 * c₁ * c₂ - 11 / 36 * c₁ ^ 3 := by
  intro c₁ c₂ c₃
  obtain ⟨hω_diff, hω0, hω_norm, _⟩ := hp.cayleySchwarzMap_spec
  have hω_maps : MapsTo (cayleySchwarzMap p) (Metric.ball 0 1) (Metric.ball 0 1) := by
    intro z hz
    have hz1 : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    exact Metric.mem_ball.mpr (by simpa [dist_zero_right] using (hω_norm z hz).trans_lt hz1)
  have hu_diff :
      DifferentiableOn ℂ (fun z ↦ cardioidKernel (cayleySchwarzMap p z)) (Metric.ball 0 1) :=
    differentiableOn_cardioidKernel.comp hω_diff hω_maps
  obtain ⟨hw1, hw2, hw3⟩ := coeff_one_two_three_cayleySchwarzMap hp
  obtain ⟨hu1, hu2, hu3⟩ := cardioidKernel_comp_coeffs hω_diff hω0
  obtain ⟨ha2, ha3, ha4⟩ := coeff_two_three_four_of_logDerivNormalized_eq hf hne hu_diff heq
  obtain ⟨hg1, hg2, hg3⟩ := logCoeff_one_two_three_of_logDerivNormalized_eq hf hne hu_diff heq
  obtain ⟨hG1, hG2, hG3⟩ := invLogCoeff_one_two_three_of_logDerivNormalized_eq hf hne hu_diff heq
  have hu1' : deriv (fun z ↦ cardioidKernel (cayleySchwarzMap p z)) 0 = 2 / 3 * c₁ := by
    rw [hu1, hw1]; ring
  have hu2' : iteratedDeriv 2 (fun z ↦ cardioidKernel (cayleySchwarzMap p z)) 0 / 2 =
      2 / 3 * c₂ - 1 / 6 * c₁ ^ 2 := by
    rw [hu2, hw1, hw2]; ring
  have hu3' : iteratedDeriv 3 (fun z ↦ cardioidKernel (cayleySchwarzMap p z)) 0 / 6 =
      2 / 3 * c₃ - 1 / 3 * c₁ * c₂ := by
    rw [hu3, hw1, hw2, hw3]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [taylorCoeffZero_two, ha2, hu1']
  · rw [taylorCoeffZero_three, ha3, hu1', hu2']; ring
  · rw [taylorCoeffZero_four, ha4, hu1', hu2', hu3']; ring
  · rw [hg1, hu1']; ring
  · rw [hg2, hu2']; ring
  · rw [hg3, hu3']; ring
  · rw [hG1, hu1']; ring
  · rw [hG2, hu1', hu2']; ring
  · rw [hG3, hu1', hu2', hu3']; ring

/-- Every function $f \in \mathcal{S}_{car}^*$ corresponds to a normalized Carathéodory function
$p \in \mathcal{P}$ satisfying $L_f(z) = \phi\bigl((p(z) - 1)/(p(z) + 1)\bigr)$ and all coefficient
identities `\eqref{eq:coeff1}`. -/
theorem cardioidStarlike_exists_isNormalizedCaratheodory_coeffs {f : ℂ → ℂ}
    (hf : IsCardioidStarlike f) :
    ∃ p : ℂ → ℂ, IsNormalizedCaratheodory p ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        logDerivNormalized f z = cardioidKernel (cayleySchwarzMap p z)) ∧
      taylorCoeffZero f 2 = 2 / 3 * deriv p 0 ∧
      taylorCoeffZero f 3 = 1 / 3 * (iteratedDeriv 2 p 0 / 2) + 5 / 36 * (deriv p 0) ^ 2 ∧
      taylorCoeffZero f 4 =
        -(1 / 162) * (deriv p 0) ^ 3 + 1 / 9 * deriv p 0 * (iteratedDeriv 2 p 0 / 2) +
          2 / 9 * (iteratedDeriv 3 p 0 / 6) ∧
      logCoeff f 1 = 1 / 3 * deriv p 0 ∧
      logCoeff f 2 = 1 / 6 * (iteratedDeriv 2 p 0 / 2) - 1 / 24 * (deriv p 0) ^ 2 ∧
      logCoeff f 3 =
        1 / 9 * (iteratedDeriv 3 p 0 / 6) - 1 / 18 * deriv p 0 * (iteratedDeriv 2 p 0 / 2) ∧
      invLogCoeff f 1 = -(1 / 3) * deriv p 0 ∧
      invLogCoeff f 2 = -(1 / 6) * (iteratedDeriv 2 p 0 / 2) + 19 / 72 * (deriv p 0) ^ 2 ∧
      invLogCoeff f 3 =
        -(1 / 9) * (iteratedDeriv 3 p 0 / 6) + 7 / 18 * deriv p 0 * (iteratedDeriv 2 p 0 / 2) -
          11 / 36 * (deriv p 0) ^ 3 := by
  have hm := (isCardioidStarlike_iff f).mp hf
  obtain ⟨ω, hω, hEq⟩ := isSubordinate_iff.mp hm.isSubordinate
  let p : ℂ → ℂ := fun z ↦ (1 + ω z) / (1 - ω z)
  have hp : IsNormalizedCaratheodory p :=
    isNormalizedCaratheodory_iff_exists_schwarz.mpr
      ⟨ω, hω.differentiableOn, hω.map_zero, fun z hz ↦ hω.norm_le_norm hz, fun _ _ ↦ rfl⟩
  have hcw : ∀ z ∈ Metric.ball (0 : ℂ) 1, cayleySchwarzMap p z = ω z := by
    intro z hz
    have h1w : 1 - ω z ≠ 0 := by
      have hw1 : ‖ω z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hω.mapsTo hz
      intro h0
      have : ω z = 1 := by linear_combination -h0
      rw [this, norm_one] at hw1
      exact lt_irrefl 1 hw1
    rw [cayleySchwarzMap_apply]
    dsimp [p]
    have hden : (1 + ω z) / (1 - ω z) + 1 = 2 / (1 - ω z) := by
      field_simp [h1w]
      ring
    have hnum : (1 + ω z) / (1 - ω z) - 1 = 2 * ω z / (1 - ω z) := by
      field_simp [h1w]
      ring
    rw [hnum, hden]
    field_simp [h1w]
  have hlog : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      logDerivNormalized f z = cardioidKernel (cayleySchwarzMap p z) := fun z hz ↦ by
    rw [hcw z hz]
    exact hEq hz
  obtain ⟨ha2, ha3, ha4, hg1, hg2, hg3, hG1, hG2, hG3⟩ :=
    cardioidStarlike_coeff_eq_of_logDerivNormalized_eq
      hm.isNormalizedAnalytic (fun _ hz ↦ hm.dslope_ne_zero hz) hp hlog
  exact ⟨p, hp, hlog, ha2, ha3, ha4, hg1, hg2, hg3, hG1, hG2, hG3⟩

/-- Rotational normalization of the Carathéodory data attached to $f \in \mathcal{S}_{car}^*$:
there exist $u \in \mathbb{C}$ with $|u| = 1$ and $q \in \mathcal{P}$ with $q'(0) \in [0, 2]$
(i.e. `0 ≤ (deriv q 0).re ∧ (deriv q 0).im = 0`) whose Taylor coefficients scale those of the
Carathéodory function of $f$ by $u, u^2, u^3$. -/
theorem cardioidStarlike_exists_isNormalizedCaratheodory_coeffs_nonneg {f : ℂ → ℂ}
    (hf : IsCardioidStarlike f) :
    ∃ (u : ℂ) (q : ℂ → ℂ), ‖u‖ = 1 ∧ IsNormalizedCaratheodory q ∧
      0 ≤ (deriv q 0).re ∧ (deriv q 0).im = 0 ∧
      u * taylorCoeffZero f 2 = 2 / 3 * deriv q 0 ∧
      u ^ 2 * taylorCoeffZero f 3 =
        1 / 3 * (iteratedDeriv 2 q 0 / 2) + 5 / 36 * (deriv q 0) ^ 2 ∧
      u ^ 3 * taylorCoeffZero f 4 =
        -(1 / 162) * (deriv q 0) ^ 3 + 1 / 9 * deriv q 0 * (iteratedDeriv 2 q 0 / 2) +
          2 / 9 * (iteratedDeriv 3 q 0 / 6) ∧
      u * logCoeff f 1 = 1 / 3 * deriv q 0 ∧
      u ^ 2 * logCoeff f 2 = 1 / 6 * (iteratedDeriv 2 q 0 / 2) - 1 / 24 * (deriv q 0) ^ 2 ∧
      u ^ 3 * logCoeff f 3 =
        1 / 9 * (iteratedDeriv 3 q 0 / 6) - 1 / 18 * deriv q 0 * (iteratedDeriv 2 q 0 / 2) ∧
      u * invLogCoeff f 1 = -(1 / 3) * deriv q 0 ∧
      u ^ 2 * invLogCoeff f 2 = -(1 / 6) * (iteratedDeriv 2 q 0 / 2) + 19 / 72 * (deriv q 0) ^ 2 ∧
      u ^ 3 * invLogCoeff f 3 =
        -(1 / 9) * (iteratedDeriv 3 q 0 / 6) + 7 / 18 * deriv q 0 * (iteratedDeriv 2 q 0 / 2) -
          11 / 36 * (deriv q 0) ^ 3 := by
  obtain ⟨p, hp, _, ha2, ha3, ha4, hg1, hg2, hg3, hG1, hG2, hG3⟩ :=
    cardioidStarlike_exists_isNormalizedCaratheodory_coeffs hf
  obtain ⟨u, hu, hq, hre, him⟩ := hp.exists_rotation_deriv_zero_nonneg
  let q : ℂ → ℂ := fun z ↦ p (u * z)
  have hc1 : deriv q 0 = u * deriv p 0 := hp.deriv_comp_mul_zero u
  have hc2 : iteratedDeriv 2 q 0 / 2 = u ^ 2 * (iteratedDeriv 2 p 0 / 2) :=
    hp.iteratedDeriv_two_comp_mul_zero_div_two u
  have hc3 : iteratedDeriv 3 q 0 / 6 = u ^ 3 * (iteratedDeriv 3 p 0 / 6) :=
    hp.iteratedDeriv_three_comp_mul_zero_div_six u
  refine ⟨u, q, hu, hq, hre, him, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ha2, hc1]; ring
  · rw [ha3, hc1, hc2]; ring
  · rw [ha4, hc1, hc2, hc3]; ring
  · rw [hg1, hc1]; ring
  · rw [hg2, hc1, hc2]; ring
  · rw [hg3, hc1, hc2, hc3]; ring
  · rw [hG1, hc1]; ring
  · rw [hG2, hc1, hc2]; ring
  · rw [hG3, hc1, hc2, hc3]; ring

end CardioidCoefficients

/-! ### Section 2 lemmas (`lem:coeff1`, `lem:coeff2`, and `lem:max`) -/

section SectionTwoLemmas

/-- Second-order Carathéodory coefficient parameterization: for every
$p \in \mathcal{P}$ with $c_1 = p'(0)$ and $c_2 = p''(0)/2$, there exists
$\xi \in \overline{\mathbb{D}}$ such that $2 c_2 = c_1^2 + (4 - c_1^2)\xi$. -/
theorem lem_coeff1 {p : ℂ → ℂ} (hp : IsNormalizedCaratheodory p) :
    ∃ ξ ∈ Metric.closedBall (0 : ℂ) 1,
      2 * (iteratedDeriv 2 p 0 / 2) = (deriv p 0) ^ 2 + (4 - (deriv p 0) ^ 2) * ξ := by
  obtain ⟨t₁, t₂, ht₁, ht₂, hc1, hc2⟩ := hp.exists_coeff_one_two_repr
  by_cases hden : (4 : ℂ) - (deriv p 0) ^ 2 = 0
  · refine ⟨0, Metric.mem_closedBall_self zero_le_one, ?_⟩
    have ht1_norm : ‖t₁‖ = 1 := by
      have h4 : (deriv p 0) ^ 2 = 4 := by linear_combination -hden
      have hsq : ‖t₁‖ ^ 2 = 1 := by
        have := congrArg norm h4
        rw [hc1, norm_pow, norm_mul] at this
        norm_num at this
        linarith
      nlinarith [norm_nonneg t₁]
    rw [hc1, hc2, ht1_norm]
    norm_num
    ring
  · let ξ : ℂ := (((4 - ‖deriv p 0‖ ^ 2 : ℝ) : ℂ) / (4 - (deriv p 0) ^ 2)) * t₂
    have hnonneg : 0 ≤ 4 - ‖deriv p 0‖ ^ 2 := by
      have hle : ‖deriv p 0‖ ≤ 2 := by
        rw [hc1, norm_mul]
        norm_num
        linarith
      nlinarith [norm_nonneg (deriv p 0)]
    have htri : 4 - ‖deriv p 0‖ ^ 2 ≤ ‖(4 : ℂ) - (deriv p 0) ^ 2‖ := by
      have h4 : (4 : ℝ) = ‖((4 : ℂ) - (deriv p 0) ^ 2) + (deriv p 0) ^ 2‖ := by
        simp
      have hle := norm_add_le ((4 : ℂ) - (deriv p 0) ^ 2) ((deriv p 0) ^ 2)
      rw [← h4, norm_pow] at hle
      linarith
    have hξ : ξ ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      dsimp [ξ]
      rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnonneg]
      have hdiv : (4 - ‖deriv p 0‖ ^ 2) / ‖(4 : ℂ) - (deriv p 0) ^ 2‖ ≤ 1 :=
        (div_le_one (norm_pos_iff.mpr hden)).mpr htri
      calc
        (4 - ‖deriv p 0‖ ^ 2) / ‖(4 : ℂ) - (deriv p 0) ^ 2‖ * ‖t₂‖
            ≤ 1 * 1 := mul_le_mul hdiv ht₂ (norm_nonneg t₂) zero_le_one
        _ = 1 := one_mul 1
    refine ⟨ξ, hξ, ?_⟩
    have h4eq : ((4 - ‖deriv p 0‖ ^ 2 : ℝ) : ℂ) = 4 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) := by
      rw [hc1, norm_mul]
      norm_num
      ring
    dsimp [ξ]
    rw [← mul_assoc, mul_div_cancel₀ _ hden, h4eq, hc1, hc2]
    ring

/-- Third-order Carathéodory coefficient parameterization: if
$p \in \mathcal{P}$ satisfies $c_1 \ge 0$, then $c_1, c_2, c_3$ admit the Libera--Złotkiewicz
representation with $\tau_1 \in [0, 1]$ and $\tau_2, \tau_3 \in \overline{\mathbb{D}}$. -/
theorem lem_coeff2 {p : ℂ → ℂ} (hp : IsNormalizedCaratheodory p)
    (hre : 0 ≤ (deriv p 0).re) (him : (deriv p 0).im = 0) :
    ∃ (τ₁ : ℝ) (τ₂ τ₃ : ℂ),
      τ₁ ∈ Icc (0 : ℝ) 1 ∧ τ₂ ∈ Metric.closedBall (0 : ℂ) 1 ∧ τ₃ ∈ Metric.closedBall (0 : ℂ) 1 ∧
      deriv p 0 = 2 * (τ₁ : ℂ) ∧
      iteratedDeriv 2 p 0 / 2 =
        2 * (τ₁ : ℂ) ^ 2 + 2 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * τ₂ ∧
      iteratedDeriv 3 p 0 / 6 =
        2 * (τ₁ : ℂ) ^ 3 + 4 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * (τ₁ : ℂ) * τ₂ -
          2 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * (τ₁ : ℂ) * τ₂ ^ 2 +
          2 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * τ₃ := by
  obtain ⟨τ₁, τ₂, τ₃, hτ₁, hτ₂, hτ₃, hc1, hc2, hc3⟩ :=
    hp.exists_coeff_one_two_three_repr_of_nonneg hre him
  exact ⟨τ₁, τ₂, τ₃, hτ₁,
    Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hτ₂),
    Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hτ₃),
    hc1, hc2, hc3⟩

/-- First-order extremal uniqueness for Carathéodory functions (Section 2, following
`\label{lem:coeff2}`): if $|\tau_1| = 1$ and $p \in \mathcal{P}$ has $p'(0) = 2\tau_1$, then
$p(z) = (1 + \tau_1 z)/(1 - \tau_1 z)$ on $\mathbb{D}$. -/
theorem lem_coeff2_unique_one {p : ℂ → ℂ} (hp : IsNormalizedCaratheodory p) {τ₁ : ℂ}
    (hτ₁ : ‖τ₁‖ = 1) (hc1 : deriv p 0 = 2 * τ₁) :
    Set.EqOn p (caratheodoryExtremalOne τ₁) (Metric.ball 0 1) :=
  hp.eqOn_caratheodoryExtremalOne_of_deriv_zero hτ₁ hc1

/-- Second-order extremal uniqueness for Carathéodory functions (Section 2, following
`\label{lem:coeff2}`): if $|\tau_1| < 1$ and $|\tau_2| = 1$, then $p \in \mathcal{P}$ with the
prescribed $c_1, c_2$ coincides with `caratheodoryExtremalTwo τ₁ τ₂` on $\mathbb{D}$. -/
theorem lem_coeff2_unique_two {p : ℂ → ℂ} (hp : IsNormalizedCaratheodory p) {τ₁ τ₂ : ℂ}
    (hτ₁ : ‖τ₁‖ < 1) (hτ₂ : ‖τ₂‖ = 1) (hc1 : deriv p 0 = 2 * τ₁)
    (hc2 : iteratedDeriv 2 p 0 / 2 = 2 * τ₁ ^ 2 + 2 * ((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) * τ₂) :
    Set.EqOn p (caratheodoryExtremalTwo τ₁ τ₂) (Metric.ball 0 1) :=
  hp.eqOn_caratheodoryExtremalTwo_of_coeff hτ₁ hτ₂ hc1 hc2

/-- Third-order extremal uniqueness for Carathéodory functions (Section 2, following
`\label{lem:coeff2}`): if $|\tau_1| < 1$, $|\tau_2| < 1$, and $|\tau_3| = 1$, then
$p \in \mathcal{P}$ with the prescribed $c_1, c_2, c_3$ coincides with
`caratheodoryExtremalThree τ₁ τ₂ τ₃` on $\mathbb{D}$. -/
theorem lem_coeff2_unique_three {p : ℂ → ℂ} (hp : IsNormalizedCaratheodory p) {τ₁ τ₂ τ₃ : ℂ}
    (hτ₁ : ‖τ₁‖ < 1) (hτ₂ : ‖τ₂‖ < 1) (hτ₃ : ‖τ₃‖ = 1) (hc1 : deriv p 0 = 2 * τ₁)
    (hc2 : iteratedDeriv 2 p 0 / 2 = 2 * τ₁ ^ 2 + 2 * ((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) * τ₂)
    (hc3 : iteratedDeriv 3 p 0 / 6 =
      2 * τ₁ ^ 3 + 4 * ((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) * τ₁ * τ₂ -
        2 * ((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ τ₁ * τ₂ ^ 2 +
        2 * ((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * τ₃) :
    Set.EqOn p (caratheodoryExtremalThree τ₁ τ₂ τ₃) (Metric.ball 0 1) :=
  hp.eqOn_caratheodoryExtremalThree_of_coeff hτ₁ hτ₂ hτ₃ hc1 hc2 hc3

/-- Choi--Kim--Sugawa quadratic disc maximum: for all $A, B, C \in \mathbb{R}$,
$\sup_{z \in \overline{\mathbb{D}}} (|A + B z + C z^2| + 1 - |z|^2) = Y(A, B, C)$ and the maximum
is attained on $\overline{\mathbb{D}}$. -/
theorem lem_max (A B C : ℝ) :
    sSup ((fun z : ℂ ↦ ‖(A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2) ''
        Metric.closedBall (0 : ℂ) 1) = choiKimSugawaY A B C ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) 1,
        ‖(A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2 ≤ choiKimSugawaY A B C) ∧
      (∃ z ∈ Metric.closedBall (0 : ℂ) 1,
        ‖(A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2 = choiKimSugawaY A B C) :=
  ⟨sSup_norm_quad_closedBall A B C,
    fun _ hz ↦ norm_quad_add_one_sub_norm_sq_le_choiKimSugawaY A B C hz,
    exists_mem_closedBall_norm_quad_eq_choiKimSugawaY A B C⟩

end SectionTwoLemmas

end Papers.arxiv_2608_05915
