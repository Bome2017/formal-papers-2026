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

public import Papers.arxiv_2606_26864.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Modified $\nabla$-Spirals ($\nabla$-Clothoids and Logarithmic $\nabla$-Spirals)

Explicit parametrizations, smoothness, unit-speed properties, uniqueness up to translation,
geodesic curvature formulas, and sign-convention counterexamples for $\nabla$-clothoids and
logarithmic $\nabla$-spirals under a canonical linear connection (`cl-connection`) with
$m + n = \lambda > 0$ along the curve, formalizing Section 5 of Muhittin Evren Aydin and Rafael
López, *Curvatures of curves in $\mathbb{R}^{2}$ endowed with a canonical linear connection*
(`arXiv:2606.26864`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_26864.nablaClothoidCurve`: explicit parametrization of $\nabla$-clothoids
  ($\kappa_t(s) = s$ on $(-\lambda, \lambda)$).
* `Papers.arxiv_2606_26864.nablaClothoidCurve_contDiffOn`, `nablaClothoidCurve_deriv`,
  `nablaClothoidCurve_isUnitSpeedOn`, `nablaClothoidCurve_tangentialCurvature`,
  `tangentialCurvature_eq_id_classification`: direct and classification results for
  $\nabla$-clothoids (Theorem 5.1).
* `Papers.arxiv_2606_26864.thm51_minus_first_coord_counterexample`: counterexample showing
  that flipping the sign of the first coordinate in the $\nabla$-clothoid parametrization yields
  $\kappa_t(s) = -s \neq s$ for $s \neq 0$.
* `Papers.arxiv_2606_26864.nablaClothoidCurve_geodesicCurvature_sq`: squared geodesic curvature
  $\kappa_g^2(s)$ of a $\nabla$-clothoid (Remark 5.3).
* `Papers.arxiv_2606_26864.logNablaSpiralCurve`: explicit parametrization of logarithmic
  $\nabla$-spirals ($\kappa_t(s) = 1/s$ on $(1/\lambda, \infty)$).
* `Papers.arxiv_2606_26864.logNablaSpiralCurve_domain_bound`, `logNablaSpiralCurve_contDiffOn`,
  `logNablaSpiralCurve_deriv`, `logNablaSpiralCurve_isUnitSpeedOn`,
  `logNablaSpiralCurve_tangentialCurvature`, `tangentialCurvature_eq_inv_classification`:
  domain restriction, direct, and classification results for logarithmic $\nabla$-spirals
  (Theorem 5.4).
* `Papers.arxiv_2606_26864.thm54_minus_first_coord_counterexample`: counterexample showing
  that flipping the sign of the first coordinate in the logarithmic $\nabla$-spiral
  parametrization yields $\kappa_t(s) = -1/s \neq 1/s$.

## Source correspondence

* Theorem 5.1 (`\label{t51}`, `\eqref{ec}`): `nablaClothoidCurve`, `nablaClothoidCurve_contDiffOn`,
  `nablaClothoidCurve_deriv`, `nablaClothoidCurve_isUnitSpeedOn`,
  `nablaClothoidCurve_tangentialCurvature`, `tangentialCurvature_eq_id_classification`,
  `thm51_minus_first_coord_counterexample`.
* Remark 5.3: `nablaClothoidCurve_geodesicCurvature_sq`.
* Theorem 5.4 (`\eqref{e32}`): `logNablaSpiralCurve`, `logNablaSpiralCurve_domain_bound`,
  `logNablaSpiralCurve_contDiffOn`, `logNablaSpiralCurve_deriv`,
  `logNablaSpiralCurve_isUnitSpeedOn`, `logNablaSpiralCurve_tangentialCurvature`,
  `tangentialCurvature_eq_inv_classification`, `thm54_minus_first_coord_counterexample`.
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2606_26864

/-! ### Auxiliary Rotation and Classification Helpers -/

private theorem rot2_add_vec (θ₀ : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    rot2 θ₀ (u + v) = rot2 θ₀ u + rot2 θ₀ v := by
  ext i
  fin_cases i
  · simp; ring
  · simp; ring

private theorem rot2_smul_vec (θ₀ c : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    rot2 θ₀ (c • v) = c • rot2 θ₀ v := by
  ext i
  fin_cases i
  · simp; ring
  · simp; ring

private def rot2CLM (θ₀ : ℝ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := rot2 θ₀
      map_add' := rot2_add_vec θ₀
      map_smul' := fun c v ↦ by simp [rot2_smul_vec] }

private theorem rot90_rot2 (θ₀ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    rot90 (rot2 θ₀ v) = rot2 θ₀ (rot90 v) := by
  ext i
  fin_cases i
  · simp; ring
  · simp; ring

private theorem contDiffAt_rot2_vec2 (θ₀ : ℝ) {n : WithTop ℕ∞} {f g : ℝ → ℝ} {s : ℝ}
    (hf : ContDiffAt ℝ n f s) (hg : ContDiffAt ℝ n g s) :
    ContDiffAt ℝ n (fun t ↦ rot2 θ₀ (vec2 (f t) (g t))) s := by
  have hvec : ContDiffAt ℝ n (fun t ↦ vec2 (f t) (g t)) s := by
    have h0 : ContDiffAt ℝ n (fun t ↦ (f t) • vec2 1 0) s := hf.smul contDiffAt_const
    have h1 : ContDiffAt ℝ n (fun t ↦ (g t) • vec2 0 1) s := hg.smul contDiffAt_const
    convert h0.add h1 using 1
    ext t i
    fin_cases i <;> simp
  exact (rot2CLM θ₀).contDiff.contDiffAt.comp s hvec

private theorem hasDerivAt_vec2 {f g : ℝ → ℝ} {f' g' s : ℝ}
    (hf : HasDerivAt f f' s) (hg : HasDerivAt g g' s) :
    HasDerivAt (fun t ↦ vec2 (f t) (g t)) (vec2 f' g') s := by
  have h0 : HasDerivAt (fun t ↦ (f t) • vec2 1 0) (f' • vec2 1 0) s := hf.smul_const (vec2 1 0)
  have h1 : HasDerivAt (fun t ↦ (g t) • vec2 0 1) (g' • vec2 0 1) s := hg.smul_const (vec2 0 1)
  have hsum : (fun t ↦ (f t) • vec2 1 0 + (g t) • vec2 0 1) = fun t ↦ vec2 (f t) (g t) := by
    ext t i
    fin_cases i <;> simp
  have hval : f' • vec2 1 0 + g' • vec2 0 1 = vec2 f' g' := by
    ext i
    fin_cases i <;> simp
  rw [← hsum, ← hval]
  exact h0.add h1

private theorem hasDerivAt_const_add_rot2_vec2 (p₀ : EuclideanSpace ℝ (Fin 2)) (θ₀ : ℝ)
    {f g : ℝ → ℝ} {f' g' s : ℝ} (hf : HasDerivAt f f' s) (hg : HasDerivAt g g' s) :
    HasDerivAt (fun t ↦ p₀ + rot2 θ₀ (vec2 (f t) (g t))) (rot2 θ₀ (vec2 f' g')) s := by
  have hrot : HasDerivAt (fun t ↦ rot2 θ₀ (vec2 (f t) (g t))) (rot2 θ₀ (vec2 f' g')) s := by
    change HasDerivAt (⇑(rot2CLM θ₀) ∘ fun t ↦ vec2 (f t) (g t)) (rot2CLM θ₀ (vec2 f' g')) s
    exact (rot2CLM θ₀).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_vec2 hf hg)
  convert (hasDerivAt_const s p₀).add hrot using 1
  simp

private theorem unitSpeed_deriv_rot2_sign {θ₀ : ℝ} {I : Set ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {u : ℝ → ℝ} (hI_open : IsOpen I) (hI_conn : IsConnected I)
    (hγ1 : ContDiffOn ℝ 1 γ I) (hspeed : IsUnitSpeedOn γ I)
    (hu : ∀ s ∈ I, ⟪dirVec θ₀, deriv γ s⟫ = u s)
    (hu_lt : ∀ s ∈ I, u s ^ 2 < 1) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ s ∈ I, deriv γ s = rot2 θ₀ (vec2 (u s) (ε * Real.sqrt (1 - u s ^ 2))) := by
  let v : ℝ → ℝ := fun s ↦ ⟪rot90 (dirVec θ₀), deriv γ s⟫
  have hv_sq : ∀ s ∈ I, v s ^ 2 = 1 - u s ^ 2 := by
    intro s hs
    have hdecomp := rot2_eq_inner_dirVec_add θ₀ (deriv γ s)
    have hnorm : ‖rot2 θ₀ (vec2 (u s) (v s))‖ ^ 2 = 1 := by
      have h1 : rot2 θ₀ (vec2 (u s) (v s)) = deriv γ s := by
        have h2 : rot2 θ₀ (vec2 ⟪dirVec θ₀, deriv γ s⟫ ⟪rot90 (dirVec θ₀), deriv γ s⟫) =
            deriv γ s := hdecomp
        rw [hu s hs] at h2
        exact h2
      rw [h1, hspeed s hs, one_pow]
    rw [norm_rot2, norm_sq_eq_coord, vec2_apply_zero, vec2_apply_one] at hnorm
    linarith
  have hv_ne : ∀ s ∈ I, v s ≠ 0 := by
    intro s hs hv0
    have h1 := hv_sq s hs
    have h2 := hu_lt s hs
    rw [hv0] at h1
    linarith
  have hv_cont : ContinuousOn v I := by
    have hd_cont : ContinuousOn (deriv γ) I :=
      (hγ1.deriv_of_isOpen hI_open (m := 0) le_rfl).continuousOn
    exact continuous_const.continuousOn.inner hd_cont
  by_cases hpos : ∃ s₀ ∈ I, 0 < v s₀
  · obtain ⟨s₀, hs₀, hvs₀⟩ := hpos
    refine ⟨1, Or.inl rfl, fun s hs ↦ ?_⟩
    have hvs_pos : 0 < v s := by
      by_contra hle
      push Not at hle
      have hlt : v s < 0 := lt_of_le_of_ne hle (hv_ne s hs)
      have h0 : (0 : ℝ) ∈ Set.Icc (v s) (v s₀) := ⟨le_of_lt hlt, le_of_lt hvs₀⟩
      obtain ⟨c, hcI, hvc⟩ := hI_conn.isPreconnected.intermediate_value hs hs₀ hv_cont h0
      exact hv_ne c hcI hvc
    have hsq_eq : v s ^ 2 = (Real.sqrt (1 - u s ^ 2)) ^ 2 := by
      rw [hv_sq s hs, Real.sq_sqrt (by linarith [hu_lt s hs])]
    have hvs_eq : v s = Real.sqrt (1 - u s ^ 2) := by
      nlinarith [Real.sqrt_nonneg (1 - u s ^ 2)]
    rw [one_mul, ← hvs_eq, ← hu s hs]
    exact (rot2_eq_inner_dirVec_add θ₀ (deriv γ s)).symm
  · push Not at hpos
    refine ⟨-1, Or.inr rfl, fun s hs ↦ ?_⟩
    have hvs_neg : v s < 0 := lt_of_le_of_ne (hpos s hs) (hv_ne s hs)
    have hsq_eq : (-v s) ^ 2 = (Real.sqrt (1 - u s ^ 2)) ^ 2 := by
      have h1 := hv_sq s hs
      rw [Real.sq_sqrt (by linarith [hu_lt s hs])]
      linarith
    have hvs_eq : -v s = Real.sqrt (1 - u s ^ 2) := by
      nlinarith [Real.sqrt_nonneg (1 - u s ^ 2)]
    have hvs_eq' : v s = -1 * Real.sqrt (1 - u s ^ 2) := by linarith
    rw [← hvs_eq', ← hu s hs]
    exact (rot2_eq_inner_dirVec_add θ₀ (deriv γ s)).symm

private theorem eq_of_deriv_eq_on_connected_open {I : Set ℝ} {f g : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hI_open : IsOpen I) (hI_conn : IsConnected I)
    (hf : DifferentiableOn ℝ f I) (hg : DifferentiableOn ℝ g I)
    (hderiv : ∀ s ∈ I, deriv f s = deriv g s) {s₀ s : ℝ} (hs₀ : s₀ ∈ I) (hs : s ∈ I) :
    f s - f s₀ = g s - g s₀ := by
  have hconv : Convex ℝ I := hI_conn.isPreconnected.convex
  have hdiff : DifferentiableOn ℝ (fun t ↦ f t - g t) I := hf.sub hg
  have hd0 : ∀ t ∈ I, fderivWithin ℝ (fun u ↦ f u - g u) I t = 0 := by
    intro t ht
    have hft : DifferentiableAt ℝ f t := (hf t ht).differentiableAt (hI_open.mem_nhds ht)
    have hgt : DifferentiableAt ℝ g t := (hg t ht).differentiableAt (hI_open.mem_nhds ht)
    have hd : deriv (fun u ↦ f u - g u) t = 0 := by
      change deriv (f - g) t = 0
      rw [deriv_sub hft hgt, hderiv t ht, sub_self]
    rw [fderivWithin_of_isOpen hI_open ht]
    ext v
    simp [fderiv_eq_smul_deriv, hd]
  have hconst := hconv.is_const_of_fderivWithin_eq_zero hdiff hd0 hs hs₀
  exact sub_eq_sub_iff_sub_eq_sub.mp hconst

/-! ### Theorem 5.1: $\nabla$-Clothoids -/

/-- Explicit arc-length parametrization of a $\nabla$-clothoid (`\eqref{ec}`, Theorem 5.1) with
initial point `p₀`, reference angle `θ₀`, constant `lam = m + n > 0`, and branch sign `ε ∈ {1, -1}`:
$$\gamma(s) = p_0 + R_{\theta_0}\left(\frac{s^2}{2\lambda},\,
\varepsilon\left[\frac{s}{2}\sqrt{1 - \frac{s^2}{\lambda^2}} +
\frac{\lambda}{2}\arcsin\left(\frac{s}{\lambda}\right)\right]\right).$$ -/
def nablaClothoidCurve (θ₀ lam ε : ℝ) (p₀ : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  p₀ + rot2 θ₀ (vec2 (s ^ 2 / (2 * lam))
    (ε * (s / 2 * Real.sqrt (1 - s ^ 2 / lam ^ 2) + lam / 2 * Real.arcsin (s / lam))))

private theorem nablaClothoid_coord_bounds {lam s : ℝ} (hlam : 0 < lam)
    (hs : s ∈ Set.Ioo (-lam) lam) :
    0 < 1 - s ^ 2 / lam ^ 2 ∧ s / lam ≠ -1 ∧ s / lam ≠ 1 := by
  have hlam2 : 0 < lam ^ 2 := sq_pos_of_pos hlam
  have hs2 : s ^ 2 < lam ^ 2 := by
    have habs : |s| < |lam| := by
      rw [abs_of_pos hlam]
      exact abs_lt.mpr hs
    exact sq_lt_sq.mpr habs
  refine ⟨?_, ?_, ?_⟩
  · rw [sub_pos, div_lt_one hlam2]
    exact hs2
  · intro h1
    have hmul := congrArg (fun x ↦ x * lam) h1
    simp [div_mul_cancel₀ s (ne_of_gt hlam)] at hmul
    linarith [hs.1]
  · intro h1
    have : s = lam := (div_eq_one_iff_eq (ne_of_gt hlam)).mp h1
    linarith [hs.2]

/-- A $\nabla$-clothoid parametrization is $C^2$ (in fact smooth) on $(-\lambda, \lambda)$ for
$\lambda > 0$. -/
theorem nablaClothoidCurve_contDiffOn (θ₀ lam ε : ℝ) (p₀ : EuclideanSpace ℝ (Fin 2))
    (hlam : 0 < lam) :
    ContDiffOn ℝ 2 (nablaClothoidCurve θ₀ lam ε p₀) (Set.Ioo (-lam) lam) := by
  intro s hs
  obtain ⟨hpos, hnem1, hne1⟩ := nablaClothoid_coord_bounds hlam hs
  have hf1 : ContDiffAt ℝ 2 (fun t ↦ t ^ 2 / (2 * lam)) s :=
    (contDiffAt_id.pow 2).div_const (2 * lam)
  have hinner : ContDiffAt ℝ 2 (fun t ↦ 1 - t ^ 2 / lam ^ 2) s :=
    contDiffAt_const.sub ((contDiffAt_id.pow 2).div_const (lam ^ 2))
  have hsqrt : ContDiffAt ℝ 2 (fun t ↦ Real.sqrt (1 - t ^ 2 / lam ^ 2)) s :=
    hinner.sqrt (ne_of_gt hpos)
  have harcsin : ContDiffAt ℝ 2 (fun t ↦ Real.arcsin (t / lam)) s :=
    ContDiffAt.comp (g := Real.arcsin) s (Real.contDiffAt_arcsin hnem1 hne1)
      ((contDiffAt_id (x := s)).div_const lam)
  have hf2 : ContDiffAt ℝ 2
      (fun t ↦ ε * (t / 2 * Real.sqrt (1 - t ^ 2 / lam ^ 2) +
        lam / 2 * Real.arcsin (t / lam))) s :=
    contDiffAt_const.mul
      (((contDiffAt_id.div_const 2).mul hsqrt).add (contDiffAt_const.mul harcsin))
  exact (contDiffAt_const.add (contDiffAt_rot2_vec2 θ₀ hf1 hf2)).contDiffWithinAt

private theorem hasDerivAt_nablaClothoid_second {lam s : ℝ} (hlam : 0 < lam)
    (hs : s ∈ Set.Ioo (-lam) lam) :
    HasDerivAt
      (fun t ↦ t / 2 * Real.sqrt (1 - t ^ 2 / lam ^ 2) + lam / 2 * Real.arcsin (t / lam))
      (Real.sqrt (1 - s ^ 2 / lam ^ 2)) s := by
  obtain ⟨hpos, hnem1, hne1⟩ := nablaClothoid_coord_bounds hlam hs
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam
  set r := Real.sqrt (1 - s ^ 2 / lam ^ 2)
  have hr_ne : r ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hr2 : r ^ 2 = 1 - s ^ 2 / lam ^ 2 := Real.sq_sqrt (le_of_lt hpos)
  have hinv2 : lam ^ 2 * lam⁻¹ ^ 2 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hlam_ne, one_pow]
  have hinner : HasDerivAt (fun t ↦ 1 - t ^ 2 / lam ^ 2) (-(2 * s / lam ^ 2)) s := by
    have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * s) s := by
      simpa using hasDerivAt_pow 2 s
    convert (hasDerivAt_const s (1 : ℝ)).sub (hp.div_const (lam ^ 2)) using 1
    ring
  have hsqrt : HasDerivAt (fun t ↦ Real.sqrt (1 - t ^ 2 / lam ^ 2))
      (-(2 * s / lam ^ 2) / (2 * r)) s :=
    hinner.sqrt (ne_of_gt hpos)
  have hterm1 : HasDerivAt (fun t ↦ t / 2 * Real.sqrt (1 - t ^ 2 / lam ^ 2))
      ((1 / 2) * r + (s / 2) * (-(2 * s / lam ^ 2) / (2 * r))) s := by
    have hid2 : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2) s := by
      simpa using (hasDerivAt_id s).div_const 2
    exact hid2.mul hsqrt
  have harcsin : HasDerivAt (fun t ↦ Real.arcsin (t / lam))
      (1 / Real.sqrt (1 - (s / lam) ^ 2) * (1 / lam)) s := by
    have hdiv : HasDerivAt (fun t : ℝ ↦ t / lam) (1 / lam) s := by
      simpa using (hasDerivAt_id s).div_const lam
    exact (Real.hasDerivAt_arcsin hnem1 hne1).comp s hdiv
  have hterm2 : HasDerivAt (fun t ↦ lam / 2 * Real.arcsin (t / lam))
      ((lam / 2) * (1 / r * (1 / lam))) s := by
    have harcsin' : HasDerivAt (fun t ↦ Real.arcsin (t / lam)) (1 / r * (1 / lam)) s := by
      convert harcsin using 2
      rw [div_pow]
    exact harcsin'.const_mul (lam / 2)
  convert hterm1.add hterm2 using 1
  field_simp [hlam_ne, hr_ne]
  linear_combination lam ^ 2 * hr2 - s ^ 2 * hinv2

/-- Explicit derivative of the $\nabla$-clothoid parametrization on $(-\lambda, \lambda)$:
$$\gamma'(s) = R_{\theta_0}\left(\frac{s}{\lambda},\,
\varepsilon\sqrt{1 - \frac{s^2}{\lambda^2}}\right).$$ -/
theorem nablaClothoidCurve_deriv (θ₀ lam ε : ℝ) (p₀ : EuclideanSpace ℝ (Fin 2))
    (hlam : 0 < lam) {s : ℝ} (hs : s ∈ Set.Ioo (-lam) lam) :
    deriv (nablaClothoidCurve θ₀ lam ε p₀) s =
      rot2 θ₀ (vec2 (s / lam) (ε * Real.sqrt (1 - s ^ 2 / lam ^ 2))) := by
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam
  have hf1 : HasDerivAt (fun t ↦ t ^ 2 / (2 * lam)) (s / lam) s := by
    have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * s) s := by
      simpa using hasDerivAt_pow 2 s
    convert hp.div_const (2 * lam) using 1
    field_simp [hlam_ne]
  have hf2 : HasDerivAt
      (fun t ↦ ε * (t / 2 * Real.sqrt (1 - t ^ 2 / lam ^ 2) +
        lam / 2 * Real.arcsin (t / lam)))
      (ε * Real.sqrt (1 - s ^ 2 / lam ^ 2)) s :=
    (hasDerivAt_nablaClothoid_second hlam hs).const_mul ε
  exact (hasDerivAt_const_add_rot2_vec2 p₀ θ₀ hf1 hf2).deriv

/-- For $\lambda > 0$ and $\varepsilon \in \{1, -1\}$, the $\nabla$-clothoid parametrization is
unit-speed on $(-\lambda, \lambda)$. -/
theorem nablaClothoidCurve_isUnitSpeedOn (θ₀ lam ε : ℝ) (p₀ : EuclideanSpace ℝ (Fin 2))
    (hlam : 0 < lam) (hε : ε = 1 ∨ ε = -1) :
    IsUnitSpeedOn (nablaClothoidCurve θ₀ lam ε p₀) (Set.Ioo (-lam) lam) := by
  intro s hs
  rw [nablaClothoidCurve_deriv θ₀ lam ε p₀ hlam hs, norm_rot2, norm_eq_one_iff_coord,
    vec2_apply_zero, vec2_apply_one]
  obtain ⟨hpos, _, _⟩ := nablaClothoid_coord_bounds hlam hs
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  rw [mul_pow, hε2, one_mul, Real.sq_sqrt (le_of_lt hpos)]
  ring

/-- Direct direction of Theorem 5.1: if $m + n = \lambda > 0$ at $\gamma(s)$ for
$s \in (-\lambda, \lambda)$, then the $\nabla$-clothoid has tangential curvature
$\kappa_t(s) = s$. -/
theorem nablaClothoidCurve_tangentialCurvature (θ₀ lam ε : ℝ) (p₀ : EuclideanSpace ℝ (Fin 2))
    (m n : EuclideanSpace ℝ (Fin 2) → ℝ) (conn : CLConnection)
    (hconn : conn = CLConnection.ofAngle θ₀ m n) (hlam : 0 < lam)
    {s : ℝ} (hs : s ∈ Set.Ioo (-lam) lam)
    (hmn : (m + n) (nablaClothoidCurve θ₀ lam ε p₀ s) = lam) :
    tangentialCurvature conn (nablaClothoidCurve θ₀ lam ε p₀) s = s := by
  subst hconn
  rw [tangentialCurvature_def, unitTangent_def, nablaClothoidCurve_deriv θ₀ lam ε p₀ hlam hs,
    CLConnection.ofAngle_m, CLConnection.ofAngle_n, CLConnection.ofAngle_W,
    ← rot2_dirVec_zero θ₀, inner_rot2_rot2, inner_vec2]
  have hmn' : m (nablaClothoidCurve θ₀ lam ε p₀ s) +
      n (nablaClothoidCurve θ₀ lam ε p₀ s) = lam := hmn
  rw [hmn']
  field_simp [ne_of_gt hlam]
  ring

/-- Classification direction of Theorem 5.1 (`\label{t51}`, `\eqref{ec}`): on a connected open
interval $I \subseteq (-\lambda, \lambda)$ containing $0$, any $C^1$ unit-speed curve $\gamma$
satisfying $m + n = \lambda > 0$ and $\kappa_t(s) = s$ on $I$ coincides with
`nablaClothoidCurve θ₀ lam ε (γ 0)` for a fixed sign $\varepsilon \in \{1, -1\}$. -/
theorem tangentialCurvature_eq_id_classification (θ₀ lam : ℝ)
    (m n : EuclideanSpace ℝ (Fin 2) → ℝ) (conn : CLConnection)
    (hconn : conn = CLConnection.ofAngle θ₀ m n) (hlam : 0 < lam)
    {I : Set ℝ} (hI_open : IsOpen I) (hI_conn : IsConnected I)
    (hI_sub : I ⊆ Set.Ioo (-lam) lam) (h0 : (0 : ℝ) ∈ I)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ1 : ContDiffOn ℝ 1 γ I)
    (hspeed : IsUnitSpeedOn γ I)
    (hmn : ∀ s ∈ I, (m + n) (γ s) = lam)
    (hkt : ∀ s ∈ I, tangentialCurvature conn γ s = s) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ s ∈ I, γ s = nablaClothoidCurve θ₀ lam ε (γ 0) s := by
  subst hconn
  have hu : ∀ s ∈ I, ⟪dirVec θ₀, deriv γ s⟫ = s / lam := by
    intro s hs
    have h1 := hkt s hs
    rw [tangentialCurvature_def, unitTangent_def, CLConnection.ofAngle_m, CLConnection.ofAngle_n,
      CLConnection.ofAngle_W] at h1
    have hmn' : m (γ s) + n (γ s) = lam := hmn s hs
    rw [hmn'] at h1
    exact eq_div_of_mul_eq (ne_of_gt hlam) (by linarith)
  have hu_lt : ∀ s ∈ I, (s / lam) ^ 2 < 1 := by
    intro s hs
    obtain ⟨hpos, _, _⟩ := nablaClothoid_coord_bounds hlam (hI_sub hs)
    rw [div_pow]
    linarith
  obtain ⟨ε, hε, hderiv_γ⟩ :=
    unitSpeed_deriv_rot2_sign hI_open hI_conn hγ1 hspeed hu hu_lt
  refine ⟨ε, hε, fun s hs ↦ ?_⟩
  let c := nablaClothoidCurve θ₀ lam ε (γ 0)
  have hc_diff : DifferentiableOn ℝ c I :=
    ((nablaClothoidCurve_contDiffOn θ₀ lam ε (γ 0) hlam).mono hI_sub).differentiableOn
      (by norm_num)
  have hγ_diff : DifferentiableOn ℝ γ I := hγ1.differentiableOn one_ne_zero
  have hd_eq : ∀ t ∈ I, deriv γ t = deriv c t := by
    intro t ht
    rw [hderiv_γ t ht, nablaClothoidCurve_deriv θ₀ lam ε (γ 0) hlam (hI_sub ht), div_pow]
  have heq := eq_of_deriv_eq_on_connected_open hI_open hI_conn hγ_diff hc_diff hd_eq h0 hs
  have hc0 : c 0 = γ 0 := by
    have hv0 : vec2 ((0 : ℝ) ^ 2 / (2 * lam))
        (ε * (0 / 2 * Real.sqrt (1 - 0 ^ 2 / lam ^ 2) +
          lam / 2 * Real.arcsin (0 / lam))) = 0 := by
      simp [vec2_zero]
    change γ 0 + rot2 θ₀ _ = γ 0
    rw [hv0]
    exact add_eq_left.mpr (rot2CLM θ₀).map_zero
  rw [hc0] at heq
  exact sub_left_inj.mp heq

/-- Counterexample for the minus sign in the first coordinate of equation `\eqref{ec}` in
Theorem 5.1: replacing $+s^2 / (2\lambda)$ by $-s^2 / (2\lambda)$ yields tangential curvature
$\kappa_t(s) = -s$, which differs from $s$ whenever $s \neq 0$. -/
theorem thm51_minus_first_coord_counterexample (θ₀ lam ε : ℝ) (p₀ : EuclideanSpace ℝ (Fin 2))
    (m n : EuclideanSpace ℝ (Fin 2) → ℝ) (conn : CLConnection)
    (hconn : conn = CLConnection.ofAngle θ₀ m n) (hlam : 0 < lam)
    {s : ℝ} (hs : s ∈ Set.Ioo (-lam) lam) (hs_ne : s ≠ 0) :
    let γ_neg : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
      p₀ + rot2 θ₀ (vec2 (-(t ^ 2 / (2 * lam)))
        (ε * (t / 2 * Real.sqrt (1 - t ^ 2 / lam ^ 2) + lam / 2 * Real.arcsin (t / lam))))
    (m + n) (γ_neg s) = lam →
      tangentialCurvature conn γ_neg s = -s ∧ tangentialCurvature conn γ_neg s ≠ s := by
  intro γ_neg hmn
  subst hconn
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam
  have hf1 : HasDerivAt (fun t : ℝ ↦ -(t ^ 2 / (2 * lam))) (-(s / lam)) s := by
    have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * s) s := by
      simpa using hasDerivAt_pow 2 s
    convert (hp.div_const (2 * lam)).neg using 1
    field_simp [hlam_ne]
  have hf2 : HasDerivAt
      (fun t ↦ ε * (t / 2 * Real.sqrt (1 - t ^ 2 / lam ^ 2) + lam / 2 * Real.arcsin (t / lam)))
      (ε * Real.sqrt (1 - s ^ 2 / lam ^ 2)) s :=
    (hasDerivAt_nablaClothoid_second hlam hs).const_mul ε
  have hd : deriv γ_neg s =
      rot2 θ₀ (vec2 (-(s / lam)) (ε * Real.sqrt (1 - s ^ 2 / lam ^ 2))) :=
    (hasDerivAt_const_add_rot2_vec2 p₀ θ₀ hf1 hf2).deriv
  have hkt : tangentialCurvature (CLConnection.ofAngle θ₀ m n) γ_neg s = -s := by
    rw [tangentialCurvature_def, unitTangent_def, hd, CLConnection.ofAngle_m,
      CLConnection.ofAngle_n, CLConnection.ofAngle_W, ← rot2_dirVec_zero θ₀, inner_rot2_rot2,
      inner_vec2]
    have hmn' : m (γ_neg s) + n (γ_neg s) = lam := hmn
    rw [hmn']
    field_simp [hlam_ne]
    ring
  refine ⟨hkt, ?_⟩
  rw [hkt]
  intro hcontra
  apply hs_ne
  linarith

/-! ### Remark 5.3: Geodesic Curvature of $\nabla$-Clothoids -/

private theorem nablaClothoidCurve_frenetCurvature (θ₀ lam ε : ℝ)
    (p₀ : EuclideanSpace ℝ (Fin 2)) (hlam : 0 < lam) {s : ℝ} (hs : s ∈ Set.Ioo (-lam) lam) :
    frenetCurvature (nablaClothoidCurve θ₀ lam ε p₀) s =
      -ε / (lam * Real.sqrt (1 - s ^ 2 / lam ^ 2)) := by
  obtain ⟨hpos, _, _⟩ := nablaClothoid_coord_bounds hlam hs
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam
  set r := Real.sqrt (1 - s ^ 2 / lam ^ 2)
  have hr_ne : r ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hr2 : r ^ 2 = 1 - s ^ 2 / lam ^ 2 := Real.sq_sqrt (le_of_lt hpos)
  let T_model : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
    rot2 θ₀ (vec2 (t / lam) (ε * Real.sqrt (1 - t ^ 2 / lam ^ 2)))
  have hev : unitTangent (nablaClothoidCurve θ₀ lam ε p₀) =ᶠ[nhds s] T_model := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
    rw [unitTangent_def, nablaClothoidCurve_deriv θ₀ lam ε p₀ hlam ht]
  have hf1 : HasDerivAt (fun t : ℝ ↦ t / lam) (1 / lam) s := by
    simpa using (hasDerivAt_id s).div_const lam
  have hinner : HasDerivAt (fun t ↦ 1 - t ^ 2 / lam ^ 2) (-(2 * s / lam ^ 2)) s := by
    have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * s) s := by
      simpa using hasDerivAt_pow 2 s
    convert (hasDerivAt_const s (1 : ℝ)).sub (hp.div_const (lam ^ 2)) using 1
    ring
  have hf2 : HasDerivAt (fun t ↦ ε * Real.sqrt (1 - t ^ 2 / lam ^ 2))
      (ε * (-(2 * s / lam ^ 2) / (2 * r))) s :=
    (hinner.sqrt (ne_of_gt hpos)).const_mul ε
  have hdT_model : HasDerivAt T_model
      (rot2 θ₀ (vec2 (1 / lam) (ε * (-(2 * s / lam ^ 2) / (2 * r))))) s := by
    change HasDerivAt (⇑(rot2CLM θ₀) ∘ fun t ↦
      vec2 (t / lam) (ε * Real.sqrt (1 - t ^ 2 / lam ^ 2))) _ s
    exact (rot2CLM θ₀).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_vec2 hf1 hf2)
  have hdT : deriv (unitTangent (nablaClothoidCurve θ₀ lam ε p₀)) s =
      rot2 θ₀ (vec2 (1 / lam) (ε * (-(2 * s / lam ^ 2) / (2 * r)))) := by
    rw [hev.deriv_eq, hdT_model.deriv]
  have hN : unitNormal (nablaClothoidCurve θ₀ lam ε p₀) s =
      rot2 θ₀ (vec2 (-(ε * r)) (s / lam)) := by
    rw [unitNormal_def, nablaClothoidCurve_deriv θ₀ lam ε p₀ hlam hs, rot90_rot2, rot90_vec2]
  have hinv2 : lam ^ 2 * lam⁻¹ ^ 2 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hlam_ne, one_pow]
  rw [frenetCurvature_def, hdT, hN, inner_rot2_rot2, inner_vec2]
  field_simp [hlam_ne, hr_ne]
  linear_combination -ε * lam ^ 2 * hr2 + ε * s ^ 2 * hinv2

/-- Remark 5.3: squared geodesic curvature $\kappa_g^2(s)$ of a $\nabla$-clothoid on
$(-\lambda, \lambda)$, showing how $\kappa_g^2(s)$ depends on the individual functions $m$ and $n$
even though $\kappa_t(s) = s$ depends only on $m + n = \lambda$. -/
theorem nablaClothoidCurve_geodesicCurvature_sq (θ₀ lam ε : ℝ) (p₀ : EuclideanSpace ℝ (Fin 2))
    (m n : EuclideanSpace ℝ (Fin 2) → ℝ) (conn : CLConnection)
    (hconn : conn = CLConnection.ofAngle θ₀ m n) (hlam : 0 < lam) (hε : ε = 1 ∨ ε = -1)
    {s : ℝ} (hs : s ∈ Set.Ioo (-lam) lam) :
    let γ := nablaClothoidCurve θ₀ lam ε p₀
    (geodesicCurvature conn γ s) ^ 2 =
      2 / (lam ^ 2 - s ^ 2) - 2 * (m (γ s) - n (γ s)) / lam +
        (m (γ s) ^ 2 + n (γ s) ^ 2) * (1 - s ^ 2 / lam ^ 2) := by
  intro γ
  subst hconn
  obtain ⟨hpos, _, _⟩ := nablaClothoid_coord_bounds hlam hs
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam
  have hinv2 : lam ^ 2 * lam⁻¹ ^ 2 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hlam_ne, one_pow]
  set r := Real.sqrt (1 - s ^ 2 / lam ^ 2)
  have hr_ne : r ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hr2 : r ^ 2 = 1 - s ^ 2 / lam ^ 2 := Real.sq_sqrt (le_of_lt hpos)
  have hlam2_sub_ne : lam ^ 2 - s ^ 2 ≠ 0 := by
    have habs : |s| < |lam| := by
      rw [abs_of_pos hlam]
      exact abs_lt.mpr hs
    have : s ^ 2 < lam ^ 2 := sq_lt_sq.mpr habs
    linarith
  have hWN : ⟪(CLConnection.ofAngle θ₀ m n).W, unitNormal γ s⟫ = -(ε * r) := by
    rw [CLConnection.ofAngle_W, unitNormal_def,
      nablaClothoidCurve_deriv θ₀ lam ε p₀ hlam hs, rot90_rot2, rot90_vec2,
      ← rot2_dirVec_zero θ₀, inner_rot2_rot2, inner_vec2]
    ring
  have hκ : frenetCurvature γ s = -ε / (lam * r) :=
    nablaClothoidCurve_frenetCurvature θ₀ lam ε p₀ hlam hs
  have hκ_sq : frenetCurvature γ s ^ 2 = 1 / (lam ^ 2 - s ^ 2) := by
    rw [hκ]
    field_simp [hlam_ne, hr_ne, hlam2_sub_ne]
    linear_combination (lam ^ 2 - s ^ 2) * hε2 - lam ^ 2 * hr2 + s ^ 2 * hinv2
  have hκ_WN :
      frenetCurvature γ s * ⟪(CLConnection.ofAngle θ₀ m n).W, unitNormal γ s⟫ = 1 / lam := by
    rw [hκ, hWN]
    field_simp [hlam_ne, hr_ne]
    linear_combination hε2
  have hWN_sq :
      ⟪(CLConnection.ofAngle θ₀ m n).W, unitNormal γ s⟫ ^ 2 = 1 - s ^ 2 / lam ^ 2 := by
    rw [hWN]
    linear_combination r ^ 2 * hε2 + hr2
  rw [geodesicCurvature_sq, CLConnection.ofAngle_m, CLConnection.ofAngle_n]
  linear_combination
    2 * hκ_sq - 2 * (m (γ s) - n (γ s)) * hκ_WN + (m (γ s) ^ 2 + n (γ s) ^ 2) * hWN_sq

/-! ### Theorem 5.4: Logarithmic $\nabla$-Spirals -/

/-- Explicit arc-length parametrization of a logarithmic $\nabla$-spiral (`\eqref{e32}`,
Theorem 5.4) with initial point `p₀`, reference angle `θ₀`, constant `lam = m + n > 0`, and
branch sign `ε ∈ {1, -1}`:
$$\gamma(s) = p_0 + R_{\theta_0}\left(\frac{\log s}{\lambda},\,
\frac{\varepsilon}{\lambda}\left[\sqrt{\lambda^2 s^2 - 1} -
\arccos\left(\frac{1}{\lambda s}\right)\right]\right).$$ -/
def logNablaSpiralCurve (θ₀ lam ε : ℝ) (p₀ : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  p₀ + rot2 θ₀ (vec2 (Real.log s / lam)
    (ε * (1 / lam * (Real.sqrt (lam ^ 2 * s ^ 2 - 1) - Real.arccos (1 / (lam * s))))))

/-- Domain restriction of Theorem 5.4: any unit-speed curve satisfying $m + n = \lambda > 0$ and
$\kappa_t(s) = 1/s$ at $s > 0$ necessarily satisfies $1/\lambda \le s$. -/
theorem logNablaSpiralCurve_domain_bound (θ₀ lam : ℝ)
    (m n : EuclideanSpace ℝ (Fin 2) → ℝ) (conn : CLConnection)
    (hconn : conn = CLConnection.ofAngle θ₀ m n) (hlam : 0 < lam)
    {I : Set ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hspeed : IsUnitSpeedOn γ I) {s : ℝ} (hsI : s ∈ I) (hs : 0 < s)
    (hmn : (m + n) (γ s) = lam) (hkt : tangentialCurvature conn γ s = 1 / s) :
    1 / lam ≤ s := by
  subst hconn
  rw [tangentialCurvature_def, CLConnection.ofAngle_m, CLConnection.ofAngle_n,
    CLConnection.ofAngle_W] at hkt
  have hmn' : m (γ s) + n (γ s) = lam := hmn
  rw [hmn'] at hkt
  have hinner_le : ⟪dirVec θ₀, unitTangent γ s⟫ ≤ 1 := by
    have hcs := abs_real_inner_le_norm (dirVec θ₀) (unitTangent γ s)
    rw [norm_dirVec, norm_unitTangent hspeed hsI, mul_one] at hcs
    exact (abs_le.mp hcs).2
  have hle_lam : 1 / s ≤ lam := by nlinarith
  exact (div_le_iff₀ hlam).mpr
    (by have := (div_le_iff₀ hs).mp hle_lam; linarith)

private theorem logNablaSpiral_coord_bounds {lam s : ℝ} (hlam : 0 < lam) (hs : 1 / lam < s) :
    0 < s ∧ 1 < lam * s ∧ 0 < lam ^ 2 * s ^ 2 - 1 ∧
      1 / (lam * s) ≠ -1 ∧ 1 / (lam * s) ≠ 1 ∧ 0 < 1 - 1 / (lam * s) ^ 2 := by
  have hs_pos : 0 < s := lt_trans (one_div_pos.mpr hlam) hs
  have hlams : 1 < lam * s := by
    have := (div_lt_iff₀ hlam).mp hs
    linarith
  have hlams_pos : 0 < lam * s := mul_pos hlam hs_pos
  have hpos1 : 0 < lam ^ 2 * s ^ 2 - 1 := by
    have hsq : 1 ^ 2 < (lam * s) ^ 2 := sq_lt_sq.mpr (by
      rw [abs_of_pos zero_lt_one, abs_of_pos hlams_pos]
      exact hlams)
    nlinarith
  have hnem1 : 1 / (lam * s) ≠ -1 := by
    have : 0 < 1 / (lam * s) := one_div_pos.mpr hlams_pos
    linarith
  have hne1 : 1 / (lam * s) ≠ 1 := by
    intro h1
    have : 1 = lam * s := (div_eq_one_iff_eq (ne_of_gt hlams_pos)).mp h1
    linarith
  have hpos2 : 0 < 1 - 1 / (lam * s) ^ 2 := by
    rw [sub_pos, div_lt_one (sq_pos_of_pos hlams_pos)]
    nlinarith
  exact ⟨hs_pos, hlams, hpos1, hnem1, hne1, hpos2⟩

/-- A logarithmic $\nabla$-spiral parametrization is $C^2$ (in fact smooth) on $(1/\lambda, \infty)$
for $\lambda > 0$. -/
theorem logNablaSpiralCurve_contDiffOn (θ₀ lam ε : ℝ) (p₀ : EuclideanSpace ℝ (Fin 2))
    (hlam : 0 < lam) :
    ContDiffOn ℝ 2 (logNablaSpiralCurve θ₀ lam ε p₀) (Set.Ioi (1 / lam)) := by
  intro s hs
  obtain ⟨hs_pos, hlams, hpos1, hnem1, hne1, _⟩ := logNablaSpiral_coord_bounds hlam hs
  have hlams_ne : lam * s ≠ 0 := by linarith
  have hf1 : ContDiffAt ℝ 2 (fun t ↦ Real.log t / lam) s :=
    (contDiffAt_id.log (ne_of_gt hs_pos)).div_const lam
  have hinner1 : ContDiffAt ℝ 2 (fun t ↦ lam ^ 2 * t ^ 2 - 1) s :=
    (contDiffAt_const.mul (contDiffAt_id.pow 2)).sub contDiffAt_const
  have hsqrt : ContDiffAt ℝ 2 (fun t ↦ Real.sqrt (lam ^ 2 * t ^ 2 - 1)) s :=
    hinner1.sqrt (ne_of_gt hpos1)
  have hinv : ContDiffAt ℝ 2 (fun t ↦ 1 / (lam * t)) s :=
    contDiffAt_const.div (contDiffAt_const.mul contDiffAt_id) hlams_ne
  have harccos : ContDiffAt ℝ 2 (fun t ↦ Real.arccos (1 / (lam * t))) s :=
    ContDiffAt.comp (g := Real.arccos) s (Real.contDiffAt_arccos hnem1 hne1) hinv
  have hf2 : ContDiffAt ℝ 2
      (fun t ↦ ε * (1 / lam * (Real.sqrt (lam ^ 2 * t ^ 2 - 1) -
        Real.arccos (1 / (lam * t))))) s :=
    contDiffAt_const.mul (contDiffAt_const.mul (hsqrt.sub harccos))
  exact (contDiffAt_const.add (contDiffAt_rot2_vec2 θ₀ hf1 hf2)).contDiffWithinAt

private theorem hasDerivAt_logNablaSpiral_second {lam s : ℝ} (hlam : 0 < lam)
    (hs : 1 / lam < s) :
    HasDerivAt
      (fun t ↦ 1 / lam * (Real.sqrt (lam ^ 2 * t ^ 2 - 1) - Real.arccos (1 / (lam * t))))
      (Real.sqrt (1 - 1 / (lam * s) ^ 2)) s := by
  obtain ⟨hs_pos, hlams, hpos1, hnem1, hne1, hpos2⟩ := logNablaSpiral_coord_bounds hlam hs
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  have hlams_pos : 0 < lam * s := mul_pos hlam hs_pos
  have hlams_ne : lam * s ≠ 0 := ne_of_gt hlams_pos
  set r1 := Real.sqrt (lam ^ 2 * s ^ 2 - 1)
  set r2 := Real.sqrt (1 - 1 / (lam * s) ^ 2)
  have hr1_ne : r1 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos1)
  have hr2_ne : r2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos2)
  have hr1_sq : r1 ^ 2 = lam ^ 2 * s ^ 2 - 1 := Real.sq_sqrt (le_of_lt hpos1)
  have hr2_sq : r2 ^ 2 = 1 - 1 / (lam * s) ^ 2 := Real.sq_sqrt (le_of_lt hpos2)
  have hinner1 : HasDerivAt (fun t ↦ lam ^ 2 * t ^ 2 - 1) (lam ^ 2 * (2 * s)) s := by
    have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * s) s := by
      simpa using hasDerivAt_pow 2 s
    exact (hp.const_mul (lam ^ 2)).sub_const 1
  have hsqrt1 : HasDerivAt (fun t ↦ Real.sqrt (lam ^ 2 * t ^ 2 - 1))
      ((lam ^ 2 * (2 * s)) / (2 * r1)) s :=
    hinner1.sqrt (ne_of_gt hpos1)
  have hinv : HasDerivAt (fun t ↦ 1 / (lam * t)) (-lam / (lam * s) ^ 2) s := by
    have hmul : HasDerivAt (fun t ↦ lam * t) lam s := by
      simpa using (hasDerivAt_id s).const_mul lam
    convert (hasDerivAt_const s (1 : ℝ)).div hmul hlams_ne using 1
    ring
  have harccos : HasDerivAt (fun t ↦ Real.arccos (1 / (lam * t)))
      (-(1 / r2) * (-lam / (lam * s) ^ 2)) s := by
    have harc0 : HasDerivAt (fun t ↦ Real.arccos (1 / (lam * t)))
        (-(1 / Real.sqrt (1 - (1 / (lam * s)) ^ 2)) * (-lam / (lam * s) ^ 2)) s :=
      HasDerivAt.comp (h₂ := Real.arccos) s (Real.hasDerivAt_arccos hnem1 hne1) hinv
    convert harc0 using 2
    rw [one_div_pow]
  have hrel : (lam * s) * r2 = r1 := by
    have hsq1 : ((lam * s) * r2) ^ 2 = r1 ^ 2 := by
      rw [mul_pow, hr2_sq, hr1_sq]
      field_simp [hlams_ne]
    have hnonneg : 0 ≤ (lam * s) * r2 := mul_nonneg (le_of_lt hlams_pos) (Real.sqrt_nonneg _)
    nlinarith [Real.sqrt_nonneg (lam ^ 2 * s ^ 2 - 1)]
  convert (hsqrt1.sub harccos).const_mul (1 / lam) using 1
  field_simp [hlam_ne, hs_ne, hlams_ne, hr1_ne, hr2_ne]
  calc
    r2 ^ 2 * lam ^ 2 * s ^ 2 * r1
      = ((lam * s) * r2) * (lam * s * r2) * r1 := by ring
    _ = r1 * (lam * s * r2) * r1 := by rw [hrel]
    _ = r1 ^ 2 * (lam * s * r2) := by ring
    _ = (lam ^ 2 * s ^ 2 - 1) * (lam * s * r2) := by rw [hr1_sq]
    _ = r2 * lam ^ 3 * s ^ 3 - ((lam * s) * r2) := by ring
    _ = r2 * lam ^ 3 * s ^ 3 - r1 := by rw [hrel]

/-- Explicit derivative of the logarithmic $\nabla$-spiral parametrization on
$(1/\lambda, \infty)$:
$$\gamma'(s) = R_{\theta_0}\left(\frac{1}{\lambda s},\,
\varepsilon\sqrt{1 - \frac{1}{(\lambda s)^2}}\right).$$ -/
theorem logNablaSpiralCurve_deriv (θ₀ lam ε : ℝ) (p₀ : EuclideanSpace ℝ (Fin 2))
    (hlam : 0 < lam) {s : ℝ} (hs : 1 / lam < s) :
    deriv (logNablaSpiralCurve θ₀ lam ε p₀) s =
      rot2 θ₀ (vec2 (1 / (lam * s)) (ε * Real.sqrt (1 - 1 / (lam * s) ^ 2))) := by
  obtain ⟨hs_pos, _, _, _, _, _⟩ := logNablaSpiral_coord_bounds hlam hs
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  have hf1 : HasDerivAt (fun t ↦ Real.log t / lam) (1 / (lam * s)) s := by
    convert (Real.hasDerivAt_log hs_ne).div_const lam using 1
    field_simp [hlam_ne, hs_ne]
  have hf2 : HasDerivAt
      (fun t ↦ ε * (1 / lam * (Real.sqrt (lam ^ 2 * t ^ 2 - 1) -
        Real.arccos (1 / (lam * t)))))
      (ε * Real.sqrt (1 - 1 / (lam * s) ^ 2)) s :=
    (hasDerivAt_logNablaSpiral_second hlam hs).const_mul ε
  exact (hasDerivAt_const_add_rot2_vec2 p₀ θ₀ hf1 hf2).deriv

/-- For $\lambda > 0$ and $\varepsilon \in \{1, -1\}$, the logarithmic $\nabla$-spiral
parametrization is unit-speed on $(1/\lambda, \infty)$. -/
theorem logNablaSpiralCurve_isUnitSpeedOn (θ₀ lam ε : ℝ) (p₀ : EuclideanSpace ℝ (Fin 2))
    (hlam : 0 < lam) (hε : ε = 1 ∨ ε = -1) :
    IsUnitSpeedOn (logNablaSpiralCurve θ₀ lam ε p₀) (Set.Ioi (1 / lam)) := by
  intro s hs
  rw [logNablaSpiralCurve_deriv θ₀ lam ε p₀ hlam hs, norm_rot2, norm_eq_one_iff_coord,
    vec2_apply_zero, vec2_apply_one]
  obtain ⟨_, _, _, _, _, hpos2⟩ := logNablaSpiral_coord_bounds hlam hs
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  rw [mul_pow, hε2, one_mul, Real.sq_sqrt (le_of_lt hpos2)]
  ring

/-- Direct direction of Theorem 5.4: if $m + n = \lambda > 0$ at $\gamma(s)$ for $s > 1/\lambda$,
then the logarithmic $\nabla$-spiral has tangential curvature $\kappa_t(s) = 1/s$. -/
theorem logNablaSpiralCurve_tangentialCurvature (θ₀ lam ε : ℝ) (p₀ : EuclideanSpace ℝ (Fin 2))
    (m n : EuclideanSpace ℝ (Fin 2) → ℝ) (conn : CLConnection)
    (hconn : conn = CLConnection.ofAngle θ₀ m n) (hlam : 0 < lam)
    {s : ℝ} (hs : 1 / lam < s)
    (hmn : (m + n) (logNablaSpiralCurve θ₀ lam ε p₀ s) = lam) :
    tangentialCurvature conn (logNablaSpiralCurve θ₀ lam ε p₀) s = 1 / s := by
  subst hconn
  obtain ⟨hs_pos, _, _, _, _, _⟩ := logNablaSpiral_coord_bounds hlam hs
  rw [tangentialCurvature_def, unitTangent_def, logNablaSpiralCurve_deriv θ₀ lam ε p₀ hlam hs,
    CLConnection.ofAngle_m, CLConnection.ofAngle_n, CLConnection.ofAngle_W,
    ← rot2_dirVec_zero θ₀, inner_rot2_rot2, inner_vec2]
  have hmn' : m (logNablaSpiralCurve θ₀ lam ε p₀ s) + n (logNablaSpiralCurve θ₀ lam ε p₀ s) = lam :=
    hmn
  rw [hmn']
  field_simp [ne_of_gt hlam, ne_of_gt hs_pos]
  ring

/-- Classification direction of Theorem 5.4 (`\eqref{e32}`): on a connected open interval
$I \subseteq (1/\lambda, \infty)$ containing $s_0$, any $C^1$ unit-speed curve $\gamma$
satisfying $m + n = \lambda > 0$ and $\kappa_t(s) = 1/s$ on $I$ coincides up to translation with
`logNablaSpiralCurve θ₀ lam ε 0` for a fixed sign $\varepsilon \in \{1, -1\}$. -/
theorem tangentialCurvature_eq_inv_classification (θ₀ lam : ℝ)
    (m n : EuclideanSpace ℝ (Fin 2) → ℝ) (conn : CLConnection)
    (hconn : conn = CLConnection.ofAngle θ₀ m n) (hlam : 0 < lam)
    {I : Set ℝ} (hI_open : IsOpen I) (hI_conn : IsConnected I)
    (hI_sub : I ⊆ Set.Ioi (1 / lam)) {s₀ : ℝ} (hs₀ : s₀ ∈ I)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ1 : ContDiffOn ℝ 1 γ I)
    (hspeed : IsUnitSpeedOn γ I)
    (hmn : ∀ s ∈ I, (m + n) (γ s) = lam)
    (hkt : ∀ s ∈ I, tangentialCurvature conn γ s = 1 / s) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ s ∈ I, γ s = γ s₀ +
        (logNablaSpiralCurve θ₀ lam ε 0 s - logNablaSpiralCurve θ₀ lam ε 0 s₀) := by
  subst hconn
  have hu : ∀ s ∈ I, ⟪dirVec θ₀, deriv γ s⟫ = 1 / (lam * s) := by
    intro s hs
    obtain ⟨hs_pos, _, _, _, _, _⟩ := logNablaSpiral_coord_bounds hlam (hI_sub hs)
    have h1 := hkt s hs
    rw [tangentialCurvature_def, unitTangent_def, CLConnection.ofAngle_m, CLConnection.ofAngle_n,
      CLConnection.ofAngle_W] at h1
    have hmn' : m (γ s) + n (γ s) = lam := hmn s hs
    rw [hmn'] at h1
    have h2 : ⟪dirVec θ₀, deriv γ s⟫ = (1 / s) / lam :=
      eq_div_of_mul_eq (ne_of_gt hlam) (by linarith)
    rw [h2]
    field_simp [ne_of_gt hlam, ne_of_gt hs_pos]
  have hu_lt : ∀ s ∈ I, (1 / (lam * s)) ^ 2 < 1 := by
    intro s hs
    obtain ⟨_, _, _, _, _, hpos2⟩ := logNablaSpiral_coord_bounds hlam (hI_sub hs)
    rw [one_div_pow]
    linarith
  obtain ⟨ε, hε, hderiv_γ⟩ :=
    unitSpeed_deriv_rot2_sign hI_open hI_conn hγ1 hspeed hu hu_lt
  refine ⟨ε, hε, fun s hs ↦ ?_⟩
  let c := logNablaSpiralCurve θ₀ lam ε 0
  have hc_diff : DifferentiableOn ℝ c I :=
    ((logNablaSpiralCurve_contDiffOn θ₀ lam ε 0 hlam).mono hI_sub).differentiableOn
      (by norm_num)
  have hγ_diff : DifferentiableOn ℝ γ I := hγ1.differentiableOn one_ne_zero
  have hd_eq : ∀ t ∈ I, deriv γ t = deriv c t := by
    intro t ht
    rw [hderiv_γ t ht, logNablaSpiralCurve_deriv θ₀ lam ε 0 hlam (hI_sub ht), one_div_pow]
  have heq := eq_of_deriv_eq_on_connected_open hI_open hI_conn hγ_diff hc_diff hd_eq hs₀ hs
  exact sub_eq_iff_eq_add'.mp heq

/-- Counterexample for the minus sign in the first coordinate of equation `\eqref{e32}` in
Theorem 5.4: replacing $+\log(s)/\lambda$ by $-\log(s)/\lambda$ yields tangential curvature
$\kappa_t(s) = -1/s$, which differs from $1/s$ for all $s > 1/\lambda > 0$. -/
theorem thm54_minus_first_coord_counterexample (θ₀ lam ε : ℝ) (p₀ : EuclideanSpace ℝ (Fin 2))
    (m n : EuclideanSpace ℝ (Fin 2) → ℝ) (conn : CLConnection)
    (hconn : conn = CLConnection.ofAngle θ₀ m n) (hlam : 0 < lam) {s : ℝ} (hs : 1 / lam < s) :
    let γ_neg : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
      p₀ + rot2 θ₀ (vec2 (-(Real.log t / lam))
        (ε * (1 / lam * (Real.sqrt (lam ^ 2 * t ^ 2 - 1) - Real.arccos (1 / (lam * t))))))
    (m + n) (γ_neg s) = lam →
      tangentialCurvature conn γ_neg s = -(1 / s) ∧
        tangentialCurvature conn γ_neg s ≠ 1 / s := by
  intro γ_neg hmn
  subst hconn
  obtain ⟨hs_pos, _, _, _, _, _⟩ := logNablaSpiral_coord_bounds hlam hs
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  have hf1 : HasDerivAt (fun t : ℝ ↦ -(Real.log t / lam)) (-(1 / (lam * s))) s := by
    convert ((Real.hasDerivAt_log hs_ne).div_const lam).neg using 1
    field_simp [hlam_ne, hs_ne]
  have hf2 : HasDerivAt
      (fun t ↦ ε * (1 / lam * (Real.sqrt (lam ^ 2 * t ^ 2 - 1) -
        Real.arccos (1 / (lam * t)))))
      (ε * Real.sqrt (1 - 1 / (lam * s) ^ 2)) s :=
    (hasDerivAt_logNablaSpiral_second hlam hs).const_mul ε
  have hd : deriv γ_neg s =
      rot2 θ₀ (vec2 (-(1 / (lam * s))) (ε * Real.sqrt (1 - 1 / (lam * s) ^ 2))) :=
    (hasDerivAt_const_add_rot2_vec2 p₀ θ₀ hf1 hf2).deriv
  have hkt : tangentialCurvature (CLConnection.ofAngle θ₀ m n) γ_neg s = -(1 / s) := by
    rw [tangentialCurvature_def, unitTangent_def, hd, CLConnection.ofAngle_m,
      CLConnection.ofAngle_n, CLConnection.ofAngle_W, ← rot2_dirVec_zero θ₀, inner_rot2_rot2,
      inner_vec2]
    have hmn' : m (γ_neg s) + n (γ_neg s) = lam := hmn
    rw [hmn']
    field_simp [hlam_ne, hs_ne]
    ring
  refine ⟨hkt, ?_⟩
  rw [hkt]
  have hpos : 0 < 1 / s := one_div_pos.mpr hs_pos
  linarith

end Papers.arxiv_2606_26864

end
