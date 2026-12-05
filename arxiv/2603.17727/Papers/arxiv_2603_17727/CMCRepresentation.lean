module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shintaro Akamine, Wonjoo Lee, Seong-Deog
   Yang, "Bernstein-type Theorems for constant mean curvature surfaces in the three-dimensional
   light cone", arXiv:2603.17727, https://arxiv.org/abs/2603.17727. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_17727.LiouvillePosGlobal

/-!
# Weierstrass-Type Representation of Nonzero CMC Graphs and `S(g) = 2Q`

This module formalizes Lemma 4.5 (`\label{coro:mean}`, `\eqref{Eq:202602200111AM}`,
`\eqref{Eq:202602200112AM}`), Remark 4.6 (`\label{Rem:202601180320PM}`), and Lemma 4.7
(`\label{Lem:202602190936PM}`) of Akamine–Lee–Yang (`arXiv:2603.17727v1`).

## Main declarations

* `cmc_graph_representation_neg`, `cmc_graph_representation_pos`: representation of nonzero CMC
  graphs `X : 𝒰 → ℚ³₊` over a simply connected open set `𝒰 ⊆ ℂ` in terms of a meromorphic
  immersion `g : ℂ → OnePoint ℂ` (Lemma 4.5).
* `coshHorosphereGraph`, `meanCurvature_coshHorosphereGraph`,
  `gaussianCurvature_coshHorosphereGraph`, `not_bddBelow_gaussianCurvature_coshHorosphereGraph`:
  the entire CMC `H₀ < 0` example `t = √(-2 H₀) cosh u` (`g = e^z`) whose Gaussian curvature
  `K = H₀² (1 - cosh⁴ u)` is unbounded below (Remark 4.6).
* `schwarzian_eq_two_mul_hopfDiff_spherical`, `schwarzian_eq_two_mul_hopfDiff_hyperbolic`:
  the Schwarzian–Hopf identity `S(g) = 2Q` for CMC surfaces given by `\eqref{Eq:202602200111AM}`
  or `\eqref{Eq:202602200112AM}` (Lemma 4.7).

## Source correspondence

* `BernsteinTypeTheoremsInLightCone.tex` (`arXiv:2603.17727v1`),
  Section 4.2: Lemma 4.5 (`\label{coro:mean}`), Remark 4.6 (`\label{Rem:202601180320PM}`), and
  Lemma 4.7 (`\label{Lem:202602190936PM}`).

-/

public noncomputable section

open Complex Filter Function Metric OnePoint Set Topology
open scoped ComplexConjugate Manifold MatrixGroups

namespace Papers.arxiv_2603_17727

/-! ### 1. Representation of Nonzero CMC Graphs (Lemma 4.5, `\label{coro:mean}`) -/

section CMCRepresentation

/-- **Lemma 4.5 (1) (`\label{coro:mean}`, `\eqref{Eq:202602200111AM}`)**:
For `H < 0`, a CMC `H` graph `X(z) = horosphereGraph (fun w ↦ Real.exp (-ω w)) z` over a simply
connected open set `𝒰 ⊆ ℂ` admits a meromorphic immersion `g : ℂ → OnePoint ℂ` on `𝒰` such that
`X(z) = (√(-2/H) |g_z(z)| / (1 + |g(z)|²)) • halfSpaceBase z` at all finite points `g z ≠ ∞`
(and `(√(-2/H) ‖deriv (invChart ∘ g) z‖) • halfSpaceBase z` at poles `g z = ∞`), unique up to
Möbius transformations in `SU(2)`. -/
theorem cmc_graph_representation_neg {H : ℝ} (hH : H < 0) {ω : ℂ → ℝ} {U : Set ℂ}
    (hUo : IsOpen U) (hUsc : IsSimplyConnected U) (hω3 : ContDiffOn ℝ 3 ω U)
    (hcmc : ∀ z ∈ U, meanCurvature (horosphereGraph (fun w ↦ Real.exp (-ω w)))
      (graphGaussMap (fun w ↦ Real.exp (-ω w))) ω z = H) :
    ∃ g : ℂ → OnePoint ℂ,
      TauCeti.RiemannSurface.IsSphericalDevMap
        (fun w ↦ (4 / (-2 / H)) * Real.exp (2 * ω w)) g U ∧
      IsMeromorphicImmersionOn g U ∧
      (∀ z ∈ U, g z ≠ ∞ →
        horosphereGraph (fun w ↦ Real.exp (-ω w)) z =
          (Real.sqrt (-2 / H) * ‖deriv (OnePoint.affineChart ∘ g) z‖ /
            (1 + ‖OnePoint.affineChart (g z)‖ ^ 2)) • halfSpaceBase z) ∧
      (∀ z ∈ U, g z = ∞ →
        horosphereGraph (fun w ↦ Real.exp (-ω w)) z =
          (Real.sqrt (-2 / H) * ‖deriv (OnePoint.invChart ∘ g) z‖) • halfSpaceBase z) := by
  have hc : 0 < -2 / H := div_pos_of_neg_of_neg (by norm_num) hH
  have hω2 : ContDiffOn ℝ 2 ω U := hω3.of_le (by norm_num)
  have hliouv : ∀ z ∈ U, (-2 / H) * Real.exp (-2 * ω z) * realDerivZZbar ω z = -1 := by
    intro z hz
    have hmc := (cmc_horosphereGraph_exp_neg_iff hUo hω3 H).mp hcmc z hz
    have hHne : H ≠ 0 := hH.ne
    calc (-2 / H) * Real.exp (-2 * ω z) * realDerivZZbar ω z
        = -(2 * Real.exp (-2 * ω z) * realDerivZZbar ω z) / H := by ring
      _ = -H / H := by rw [hmc]
      _ = -1 := by field_simp [hHne]
  obtain ⟨g, hdev⟩ : ∃ g : ℂ → OnePoint ℂ,
      TauCeti.RiemannSurface.IsSphericalDevMap
        (fun w ↦ (4 / (-2 / H)) * Real.exp (2 * ω w)) g U := by
    by_cases hU_univ : U = Set.univ
    · subst hU_univ
      exact exists_sphericalDevMap_of_liouville_neg_univ hc
        (contDiffOn_univ.mp hω2) (fun z ↦ hliouv z (Set.mem_univ z))
    · exact exists_sphericalDevMap_of_liouville_neg_ne_univ hc hUo hUsc hU_univ hω2 hliouv
  obtain ⟨hmer, hform⟩ :=
    (isSphericalDevMap_iff_meromorphicImmersion_and_formula hc hUo hω2.continuousOn).mp hdev
  refine ⟨g, hdev, hmer, fun z hz hne ↦ ?_, fun z hz hinf ↦ ?_⟩
  · have hexp_eq : (Real.exp (-ω z))⁻¹ = Real.exp (ω z) := by
      rw [← Real.exp_neg, neg_neg]
    rw [horosphereGraph_apply, hexp_eq, hform z hz hne]
  · have hmet := hdev.2.2 z hz hinf
    change 4 * ‖deriv (OnePoint.invChart ∘ g) z‖ ^ 2 = (4 / (-2 / H)) * Real.exp (2 * ω z) at hmet
    have hsq : (Real.sqrt (-2 / H) * ‖deriv (OnePoint.invChart ∘ g) z‖) ^ 2 =
        (Real.exp (ω z)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hc.le, show (Real.exp (ω z)) ^ 2 = Real.exp (2 * ω z) by
        rw [sq, ← Real.exp_add]; congr 1; ring]
      have hne0 : -2 / H ≠ 0 := hc.ne'
      calc (-2 / H) * ‖deriv (OnePoint.invChart ∘ g) z‖ ^ 2
          = (-2 / H) / 4 * (4 * ‖deriv (OnePoint.invChart ∘ g) z‖ ^ 2) := by ring
        _ = (-2 / H) / 4 * ((4 / (-2 / H)) * Real.exp (2 * ω z)) := by rw [hmet]
        _ = Real.exp (2 * ω z) := by field_simp [hne0, hH.ne]
    have heq_pos : Real.sqrt (-2 / H) * ‖deriv (OnePoint.invChart ∘ g) z‖ = Real.exp (ω z) :=
      (sq_eq_sq₀ (by positivity) (Real.exp_pos _).le).mp hsq
    have hexp_eq : (Real.exp (-ω z))⁻¹ = Real.exp (ω z) := by
      rw [← Real.exp_neg, neg_neg]
    rw [horosphereGraph_apply, hexp_eq, heq_pos]

/-- **Lemma 4.5 (2) (`\label{coro:mean}`, `\eqref{Eq:202602200112AM}`)**:
For `H > 0`, a CMC `H` graph `X(z) = horosphereGraph (fun w ↦ Real.exp (-ω w)) z` over a simply
connected open set `𝒰 ⊆ ℂ` admits a meromorphic immersion `g : ℂ → OnePoint ℂ` on `𝒰` into
`ℂ̂ \ 𝕊¹` such that `X(z) = (√(2/H) |g_z(z)| / |1 - |g(z)|²|) • halfSpaceBase z` at all finite
points `g z ≠ ∞` (and `(√(2/H) ‖deriv (invChart ∘ g) z‖) • halfSpaceBase z` at poles `g z = ∞`),
unique up to `SU(1,1)` and `swapGL`. -/
theorem cmc_graph_representation_pos {H : ℝ} (hH : 0 < H) {ω : ℂ → ℝ} {U : Set ℂ}
    (hUo : IsOpen U) (hUsc : IsSimplyConnected U) (hω3 : ContDiffOn ℝ 3 ω U)
    (hcmc : ∀ z ∈ U, meanCurvature (horosphereGraph (fun w ↦ Real.exp (-ω w)))
      (graphGaussMap (fun w ↦ Real.exp (-ω w))) ω z = H) :
    ∃ g : ℂ → OnePoint ℂ,
      IsHyperbolicDevMap (fun w ↦ (4 / (2 / H)) * Real.exp (2 * ω w)) g U ∧
      IsMeromorphicImmersionOn g U ∧
      (∀ z ∈ U, g z ≠ ∞ → ‖OnePoint.affineChart (g z)‖ ≠ 1) ∧
      (∀ z ∈ U, g z ≠ ∞ →
        horosphereGraph (fun w ↦ Real.exp (-ω w)) z =
          (Real.sqrt (2 / H) * ‖deriv (OnePoint.affineChart ∘ g) z‖ /
            |1 - ‖OnePoint.affineChart (g z)‖ ^ 2|) • halfSpaceBase z) ∧
      (∀ z ∈ U, g z = ∞ →
        horosphereGraph (fun w ↦ Real.exp (-ω w)) z =
          (Real.sqrt (2 / H) * ‖deriv (OnePoint.invChart ∘ g) z‖) • halfSpaceBase z) := by
  have hc : 0 < 2 / H := div_pos (by norm_num) hH
  have hω2 : ContDiffOn ℝ 2 ω U := hω3.of_le (by norm_num)
  have hliouv : ∀ z ∈ U, (2 / H) * Real.exp (-2 * ω z) * realDerivZZbar ω z = 1 := by
    intro z hz
    have hmc := (cmc_horosphereGraph_exp_neg_iff hUo hω3 H).mp hcmc z hz
    have hHne : H ≠ 0 := hH.ne'
    calc (2 / H) * Real.exp (-2 * ω z) * realDerivZZbar ω z
        = (2 * Real.exp (-2 * ω z) * realDerivZZbar ω z) / H := by ring
      _ = H / H := by rw [hmc]
      _ = 1 := div_self hHne
  have hU_ne : U ≠ Set.univ := by
    intro huniv
    subst huniv
    exact not_exists_liouville_pos_univ hc
      ⟨ω, contDiffOn_univ.mp hω2, fun z ↦ hliouv z (Set.mem_univ z)⟩
  obtain ⟨g, hdev⟩ := exists_hyperbolicDevMap_of_liouville_pos_ne_univ hc hUo hUsc hU_ne hω2 hliouv
  obtain ⟨hmer, hne1, hform⟩ :=
    (isHyperbolicDevMap_iff_meromorphicImmersion_and_formula hc hUo hω2.continuousOn).mp hdev
  refine ⟨g, hdev, hmer, hne1, fun z hz hne ↦ ?_, fun z hz hinf ↦ ?_⟩
  · have hexp_eq : (Real.exp (-ω z))⁻¹ = Real.exp (ω z) := by
      rw [← Real.exp_neg, neg_neg]
    have hexp_val : Real.exp (ω z) = Real.sqrt (2 / H) * ‖deriv (OnePoint.affineChart ∘ g) z‖ /
        |1 - ‖OnePoint.affineChart (g z)‖ ^ 2| := by
      rcases hform z hz hne with ⟨hlt, heq⟩ | ⟨hgt, heq⟩
      · rw [abs_of_pos (by nlinarith [norm_nonneg (OnePoint.affineChart (g z))])]
        exact heq
      · rw [show |1 - ‖OnePoint.affineChart (g z)‖ ^ 2| =
            ‖OnePoint.affineChart (g z)‖ ^ 2 - 1 by
          rw [abs_of_neg (by nlinarith [norm_nonneg (OnePoint.affineChart (g z))])]; ring]
        exact heq
    rw [horosphereGraph_apply, hexp_eq, hexp_val]
  · have hmet := hdev.2.2.2 z hz hinf
    change 4 * ‖deriv (OnePoint.invChart ∘ g) z‖ ^ 2 = (4 / (2 / H)) * Real.exp (2 * ω z) at hmet
    have hsq : (Real.sqrt (2 / H) * ‖deriv (OnePoint.invChart ∘ g) z‖) ^ 2 =
        (Real.exp (ω z)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hc.le, show (Real.exp (ω z)) ^ 2 = Real.exp (2 * ω z) by
        rw [sq, ← Real.exp_add]; congr 1; ring]
      have hne0 : 2 / H ≠ 0 := hc.ne'
      calc (2 / H) * ‖deriv (OnePoint.invChart ∘ g) z‖ ^ 2
          = (2 / H) / 4 * (4 * ‖deriv (OnePoint.invChart ∘ g) z‖ ^ 2) := by ring
        _ = (2 / H) / 4 * ((4 / (2 / H)) * Real.exp (2 * ω z)) := by rw [hmet]
        _ = Real.exp (2 * ω z) := by field_simp [hne0]
    have heq_pos : Real.sqrt (2 / H) * ‖deriv (OnePoint.invChart ∘ g) z‖ = Real.exp (ω z) :=
      (sq_eq_sq₀ (by positivity) (Real.exp_pos _).le).mp hsq
    have hexp_eq : (Real.exp (-ω z))⁻¹ = Real.exp (ω z) := by
      rw [← Real.exp_neg, neg_neg]
    rw [horosphereGraph_apply, hexp_eq, heq_pos]

end CMCRepresentation

/-! ### 2. Entire Negative CMC Example `t = √(-2H) cosh u` (Remark 4.6) -/

section Remark46Example

private lemma contDiff_realCosh : ContDiff ℝ ⊤ Real.cosh := by
  have heq : Real.cosh = fun x : ℝ ↦ (Real.exp x + Real.exp (-x)) / 2 := funext Real.cosh_eq
  rw [heq]
  exact (Real.contDiff_exp.add (Real.contDiff_exp.comp contDiff_neg)).div_const 2

private lemma hasDerivAt_realCosh (u : ℝ) : HasDerivAt Real.cosh (Real.sinh u) u := by
  have heq : Real.cosh = fun x : ℝ ↦ (Real.exp x + Real.exp (-x)) / 2 := funext Real.cosh_eq
  rw [heq, Real.sinh_eq]
  simpa [sub_eq_add_neg, add_div] using
    ((Real.hasDerivAt_exp u).add ((Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u))).div_const 2

private lemma hasDerivAt_realSinh (u : ℝ) : HasDerivAt Real.sinh (Real.cosh u) u := by
  have heq : Real.sinh = fun x : ℝ ↦ (Real.exp x - Real.exp (-x)) / 2 := funext Real.sinh_eq
  rw [heq, Real.cosh_eq]
  simpa [sub_eq_add_neg, add_div] using
    ((Real.hasDerivAt_exp u).sub ((Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u))).div_const 2

/-- The entire horosphere graph profile `τ(u + iv) = √(-2 H₀) cosh u` for `H₀ < 0`, obtained
from Lemma 4.5 (1) with `g(z) = e^z` (`\label{Rem:202601180320PM}`). -/
@[expose] def coshHorosphereGraph (H₀ : ℝ) (z : ℂ) : ℝ :=
  Real.sqrt (-2 * H₀) * Real.cosh z.re

lemma coshHorosphereGraph_pos {H₀ : ℝ} (hH₀ : H₀ < 0) (z : ℂ) :
    0 < coshHorosphereGraph H₀ z :=
  mul_pos (Real.sqrt_pos.mpr (by linarith)) (Real.cosh_pos z.re)

/-- For `H₀ < 0`, `coshHorosphereGraph H₀` defines an entire horosphere graph on `ℂ`. -/
theorem isEntireHorosphereGraph_coshHorosphereGraph {H₀ : ℝ} (hH₀ : H₀ < 0) :
    IsEntireHorosphereGraph (coshHorosphereGraph H₀) := by
  rw [isEntireHorosphereGraph_iff]
  refine ⟨?_, fun z ↦ coshHorosphereGraph_pos hH₀ z⟩
  have hcd : ContDiff ℝ ⊤ (fun z : ℂ ↦ Real.sqrt (-2 * H₀) * Real.cosh z.re) :=
    contDiff_const.mul (contDiff_realCosh.comp Complex.reCLM.contDiff)
  exact hcd.of_le le_top

/-- For `H₀ < 0`, `coshHorosphereGraph H₀` arises from Lemma 4.5 (1) (`\eqref{Eq:202602200111AM}`)
with `g(z) = e^z`. -/
theorem coshHorosphereGraph_from_exp_rep {H₀ : ℝ} (hH₀ : H₀ < 0) (z : ℂ) :
    horosphereGraph (coshHorosphereGraph H₀) z =
      (Real.sqrt (-2 / H₀) * ‖deriv Complex.exp z‖ / (1 + ‖Complex.exp z‖ ^ 2)) •
        halfSpaceBase z := by
  rw [horosphereGraph_apply]
  congr 1
  simp only [coshHorosphereGraph, Complex.deriv_exp, Complex.norm_exp]
  have hHne : H₀ ≠ 0 := hH₀.ne
  have hc_pos : 0 < -2 * H₀ := by linarith
  have hc2 : 0 < -2 / H₀ := div_pos_of_neg_of_neg (by norm_num) hH₀
  have hsqrt_rel : Real.sqrt (-2 / H₀) * Real.sqrt (-2 * H₀) = 2 := by
    rw [← Real.sqrt_mul hc2.le]
    have heq : (-2 / H₀) * (-2 * H₀) = (2 : ℝ) ^ 2 := by field_simp [hHne]
    rw [heq, Real.sqrt_sq (by positivity)]
  have hcosh_eq : Real.cosh z.re = (Real.exp z.re + (Real.exp z.re)⁻¹) / 2 := by
    rw [Real.cosh_eq, Real.exp_neg]
  have hexp_ne : Real.exp z.re ≠ 0 := (Real.exp_pos z.re).ne'
  have hden_ne : 1 + Real.exp z.re ^ 2 ≠ 0 := by positivity
  have hsqrt_ne : Real.sqrt (-2 * H₀) ≠ 0 := (Real.sqrt_pos.mpr hc_pos).ne'
  rw [hcosh_eq]
  calc (Real.sqrt (-2 * H₀) * ((Real.exp z.re + (Real.exp z.re)⁻¹) / 2))⁻¹
      = (Real.sqrt (-2 * H₀) * Real.sqrt (-2 / H₀)) /
          (Real.sqrt (-2 * H₀) * (Real.exp z.re + (Real.exp z.re)⁻¹)) := by
        rw [mul_comm (Real.sqrt (-2 * H₀)) (Real.sqrt (-2 / H₀)), hsqrt_rel]
        field_simp [hsqrt_ne]
    _ = Real.sqrt (-2 / H₀) / (Real.exp z.re + (Real.exp z.re)⁻¹) := by
        rw [mul_div_mul_left _ _ hsqrt_ne]
    _ = Real.sqrt (-2 / H₀) * Real.exp z.re / (1 + Real.exp z.re ^ 2) := by
        field_simp [hexp_ne, hden_ne]; ring

/-- **Remark 4.6 (`\label{Rem:202601180320PM}`, mean curvature)**:
For any `H₀ < 0`, the entire graph `t = √(-2 H₀) cosh u` has constant mean curvature `H₀`. -/
theorem meanCurvature_coshHorosphereGraph {H₀ : ℝ} (hH₀ : H₀ < 0) (z : ℂ) :
    meanCurvature (horosphereGraph (coshHorosphereGraph H₀))
        (graphGaussMap (coshHorosphereGraph H₀))
        (fun w ↦ -Real.log (coshHorosphereGraph H₀ w)) z = H₀ := by
  have hent := isEntireHorosphereGraph_coshHorosphereGraph hH₀
  have hτ : IsHorosphereGraphOn (coshHorosphereGraph H₀) univ :=
    isEntireHorosphereGraph_iff_univ.mp hent
  have hτ3 : ContDiffOn ℝ 3 (coshHorosphereGraph H₀) univ := by
    have hcd : ContDiff ℝ ⊤ (coshHorosphereGraph H₀) :=
      contDiff_const.mul (contDiff_realCosh.comp Complex.reCLM.contDiff)
    exact (hcd.of_le le_top).contDiffOn
  have hlog_cd2 : ContDiff ℝ 2 (fun w : ℂ ↦ Real.log (coshHorosphereGraph H₀ w)) := by
    have hcd : ContDiff ℝ ⊤ (coshHorosphereGraph H₀) :=
      contDiff_const.mul (contDiff_realCosh.comp Complex.reCLM.contDiff)
    exact (hcd.of_le (by norm_num)).log fun w ↦ (coshHorosphereGraph_pos hH₀ w).ne'
  rw [meanCurvature_horosphereGraph hτ hτ3 (mem_univ z),
    realDerivZZbar_eq_sndFDeriv hlog_cd2.contDiffAt]
  let f : ℝ → ℝ := fun u ↦ Real.log (Real.sqrt (-2 * H₀) * Real.cosh u)
  have hf1 : ∀ u : ℝ, deriv f u = Real.sinh u / Real.cosh u := by
    intro u
    have hpos : 0 < Real.sqrt (-2 * H₀) * Real.cosh u :=
      mul_pos (Real.sqrt_pos.mpr (by linarith)) (Real.cosh_pos u)
    have hd : HasDerivAt f ((Real.sqrt (-2 * H₀) * Real.sinh u) /
        (Real.sqrt (-2 * H₀) * Real.cosh u)) u :=
      ((hasDerivAt_realCosh u).const_mul (Real.sqrt (-2 * H₀))).log hpos.ne'
    rw [hd.deriv, mul_div_mul_left _ _ (Real.sqrt_pos.mpr (by linarith)).ne']
  have hf2 : ∀ u : ℝ, deriv (deriv f) u = (Real.cosh u)⁻¹ ^ 2 := by
    intro u
    rw [funext hf1]
    have hcosh_ne : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
    have hd : HasDerivAt (fun x ↦ Real.sinh x / Real.cosh x)
        ((Real.cosh u * Real.cosh u - Real.sinh u * Real.sinh u) / Real.cosh u ^ 2) u :=
      (hasDerivAt_realSinh u).div (hasDerivAt_realCosh u) hcosh_ne
    rw [hd.deriv]
    have hcid : Real.cosh u ^ 2 - Real.sinh u ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq u
    have hnum : Real.cosh u * Real.cosh u - Real.sinh u * Real.sinh u = 1 := by
      linear_combination hcid
    rw [hnum, one_div, inv_pow]
  have hf_d1 : ∀ u : ℝ, HasDerivAt f (deriv f u) u := fun u ↦ by
    have hpos : 0 < Real.sqrt (-2 * H₀) * Real.cosh u :=
      mul_pos (Real.sqrt_pos.mpr (by linarith)) (Real.cosh_pos u)
    have hd : HasDerivAt f ((Real.sqrt (-2 * H₀) * Real.sinh u) /
        (Real.sqrt (-2 * H₀) * Real.cosh u)) u :=
      ((hasDerivAt_realCosh u).const_mul (Real.sqrt (-2 * H₀))).log hpos.ne'
    rw [hd.deriv]; exact hd
  have hf_d2 : ∀ u : ℝ, HasDerivAt (deriv f) (deriv (deriv f) u) u := fun u ↦ by
    rw [funext hf1]
    have hcosh_ne : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
    have hd : HasDerivAt (fun x ↦ Real.sinh x / Real.cosh x)
        ((Real.cosh u * Real.cosh u - Real.sinh u * Real.sinh u) / Real.cosh u ^ 2) u :=
      (hasDerivAt_realSinh u).div (hasDerivAt_realCosh u) hcosh_ne
    rw [hd.deriv]; exact hd
  have hpu : fderiv ℝ (fun w ↦ Real.log (coshHorosphereGraph H₀ w)) =
      fun w ↦ (deriv f (Complex.reCLM w)) • Complex.reCLM := by
    ext w v
    change fderiv ℝ (f ∘ Complex.reCLM) w v = _
    have hd := ((hf_d1 (Complex.reCLM w)).hasFDerivAt).comp w Complex.reCLM.hasFDerivAt
    rw [hd.fderiv]; simp [mul_comm]
  have hd2_at : HasFDerivAt (fun w : ℂ ↦ (deriv f (Complex.reCLM w)) • Complex.reCLM)
      ((((hf_d2 (Complex.reCLM z)).hasFDerivAt).comp z Complex.reCLM.hasFDerivAt).fderiv |>
        fun _ ↦ (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (deriv (deriv f) (Complex.reCLM z)) |>.comp Complex.reCLM).smulRight
          Complex.reCLM) z := by
    have hd1 : HasFDerivAt (deriv f ∘ Complex.reCLM)
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (deriv (deriv f) (Complex.reCLM z))).comp Complex.reCLM) z :=
      ((hf_d2 (Complex.reCLM z)).hasFDerivAt).comp z Complex.reCLM.hasFDerivAt
    exact hd1.smul_const Complex.reCLM
  have hpuu : fderiv ℝ (fderiv ℝ (fun w ↦ Real.log (coshHorosphereGraph H₀ w))) z 1 1 =
      deriv (deriv f) z.re := by
    rw [hpu, hd2_at.fderiv]; simp
  have hpvv : fderiv ℝ (fderiv ℝ (fun w ↦ Real.log (coshHorosphereGraph H₀ w))) z
      Complex.I Complex.I = 0 := by
    rw [hpu, hd2_at.fderiv]; simp
  rw [hpuu, hpvv, hf2]
  dsimp only [coshHorosphereGraph]
  have hsq : Real.sqrt (-2 * H₀) ^ 2 = -2 * H₀ := Real.sq_sqrt (by linarith)
  have hcosh_ne : Real.cosh z.re ≠ 0 := (Real.cosh_pos z.re).ne'
  calc -2 * (Real.sqrt (-2 * H₀) * Real.cosh z.re) ^ 2 *
        (((Real.cosh z.re)⁻¹ ^ 2 + 0) / 4)
      = -2 * (Real.sqrt (-2 * H₀) ^ 2 * Real.cosh z.re ^ 2) *
          (1 / 4 * (Real.cosh z.re)⁻¹ ^ 2) := by ring
    _ = -2 * ((-2 * H₀) * Real.cosh z.re ^ 2) * (1 / 4 * (Real.cosh z.re)⁻¹ ^ 2) := by rw [hsq]
    _ = H₀ * (Real.cosh z.re * (Real.cosh z.re)⁻¹) ^ 2 := by ring
    _ = H₀ * 1 ^ 2 := by rw [mul_inv_cancel₀ hcosh_ne]
    _ = H₀ := by ring

/-- **Remark 4.6 (`\label{Rem:202601180320PM}`, Gaussian curvature)**:
For any `H₀ < 0`, the entire graph `t = √(-2 H₀) cosh u` has Gaussian curvature
`K(u + iv) = H₀² (1 - cosh⁴ u)`. -/
theorem gaussianCurvature_coshHorosphereGraph {H₀ : ℝ} (hH₀ : H₀ < 0) (z : ℂ) :
    gaussianCurvature (horosphereGraph (coshHorosphereGraph H₀))
        (graphGaussMap (coshHorosphereGraph H₀))
        (fun w ↦ -Real.log (coshHorosphereGraph H₀ w)) z =
      H₀ ^ 2 * (1 - (Real.cosh z.re) ^ 4) := by
  have hτ : IsHorosphereGraphOn (coshHorosphereGraph H₀) univ :=
    isEntireHorosphereGraph_iff_univ.mp (isEntireHorosphereGraph_coshHorosphereGraph hH₀)
  have hmc := meanCurvature_coshHorosphereGraph hH₀ z
  have hgc := gaussianCurvature_horosphereGraph hτ (mem_univ z)
  rw [hmc] at hgc
  let g : ℝ → ℝ := fun u ↦ Real.sqrt (-2 * H₀) * Real.cosh u
  have hg1 : ∀ u : ℝ, HasDerivAt g (Real.sqrt (-2 * H₀) * Real.sinh u) u := fun u ↦
    (hasDerivAt_realCosh u).const_mul (Real.sqrt (-2 * H₀))
  let dg : ℝ → ℝ := fun x ↦ Real.sqrt (-2 * H₀) * Real.sinh x
  have hg2 : ∀ u : ℝ, HasDerivAt dg (Real.sqrt (-2 * H₀) * Real.cosh u) u := fun u ↦
    (hasDerivAt_realSinh u).const_mul (Real.sqrt (-2 * H₀))
  have hτ_cd2 : ContDiff ℝ 2 (coshHorosphereGraph H₀) :=
    (contDiff_const.mul (contDiff_realCosh.comp Complex.reCLM.contDiff)).of_le (by norm_num)
  have hpu : fderiv ℝ (coshHorosphereGraph H₀) =
      fun w : ℂ ↦ (dg (Complex.reCLM w)) • Complex.reCLM := by
    ext w v
    change fderiv ℝ (g ∘ Complex.reCLM) w v = _
    have hd := ((hg1 (Complex.reCLM w)).hasFDerivAt).comp w Complex.reCLM.hasFDerivAt
    rw [hd.fderiv]; simp [dg, mul_comm]
  have hd2_at : HasFDerivAt (fun w : ℂ ↦ (dg (Complex.reCLM w)) • Complex.reCLM)
      (((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (Real.sqrt (-2 * H₀) * Real.cosh (Complex.reCLM z))).comp Complex.reCLM).smulRight
        Complex.reCLM) z := by
    have hd1 : HasFDerivAt (dg ∘ Complex.reCLM)
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (Real.sqrt (-2 * H₀) * Real.cosh (Complex.reCLM z))).comp Complex.reCLM) z :=
      ((hg2 (Complex.reCLM z)).hasFDerivAt).comp z Complex.reCLM.hasFDerivAt
    exact hd1.smul_const Complex.reCLM
  have hpuu : fderiv ℝ (fderiv ℝ (coshHorosphereGraph H₀)) z 1 1 =
      Real.sqrt (-2 * H₀) * Real.cosh z.re := by
    rw [hpu, hd2_at.fderiv]; simp
  have hpuv : fderiv ℝ (fderiv ℝ (coshHorosphereGraph H₀)) z 1 Complex.I = 0 := by
    rw [hpu, hd2_at.fderiv]; simp
  have hpvv : fderiv ℝ (fderiv ℝ (coshHorosphereGraph H₀)) z Complex.I Complex.I = 0 := by
    rw [hpu, hd2_at.fderiv]; simp
  have hτzz : realDerivZZ (coshHorosphereGraph H₀) z =
      ((Real.sqrt (-2 * H₀) * Real.cosh z.re / 4 : ℝ) : ℂ) := by
    rw [realDerivZZ_eq_sndFDeriv hτ_cd2.contDiffAt, hpuu, hpuv, hpvv]
    apply Complex.ext <;> simp
  rw [hτzz, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hgc
  have hsq : Real.sqrt (-2 * H₀) ^ 2 = -2 * H₀ := Real.sq_sqrt (by linarith)
  have hpow4 : Real.sqrt (-2 * H₀) ^ 4 = 4 * H₀ ^ 2 := by
    calc Real.sqrt (-2 * H₀) ^ 4 = (Real.sqrt (-2 * H₀) ^ 2) ^ 2 := by ring
      _ = (-2 * H₀) ^ 2 := by rw [hsq]
      _ = 4 * H₀ ^ 2 := by ring
  have h4 : 4 * (coshHorosphereGraph H₀ z) ^ 2 *
      (Real.sqrt (-2 * H₀) * Real.cosh z.re / 4) ^ 2 = H₀ ^ 2 * (Real.cosh z.re) ^ 4 := by
    dsimp only [coshHorosphereGraph]
    calc 4 * (Real.sqrt (-2 * H₀) * Real.cosh z.re) ^ 2 *
          (Real.sqrt (-2 * H₀) * Real.cosh z.re / 4) ^ 2
        = (1 / 4) * Real.sqrt (-2 * H₀) ^ 4 * (Real.cosh z.re) ^ 4 := by ring
      _ = (1 / 4) * (4 * H₀ ^ 2) * (Real.cosh z.re) ^ 4 := by rw [hpow4]
      _ = H₀ ^ 2 * (Real.cosh z.re) ^ 4 := by ring
  linarith

/-- **Remark 4.6 (`\label{Rem:202601180320PM}`, Gaussian curvature unbounded below)**:
For any `H₀ < 0`, the Gaussian curvature of `t = √(-2 H₀) cosh u` is not bounded below on `ℂ`. -/
theorem not_bddBelow_gaussianCurvature_coshHorosphereGraph {H₀ : ℝ} (hH₀ : H₀ < 0) :
    ¬ BddBelow (Set.range fun z : ℂ ↦
      gaussianCurvature (horosphereGraph (coshHorosphereGraph H₀))
        (graphGaussMap (coshHorosphereGraph H₀))
        (fun w ↦ -Real.log (coshHorosphereGraph H₀ w)) z) := by
  rintro ⟨M, hM⟩
  have hHsq : 0 < H₀ ^ 2 := sq_pos_of_ne_zero hH₀.ne
  set R : ℝ := max 2 (|M| / H₀ ^ 2 + 2)
  have hR2 : 2 ≤ R := le_max_left 2 _
  have hR_pos : 0 < R := by linarith
  have hcosh_gt : R < Real.cosh R := by
    have hsum := Real.sum_le_exp_of_nonneg hR_pos.le 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      pow_zero, pow_one, Nat.cast_one, div_one, Nat.mul_one] at hsum
    have h2 : 0 < Real.exp (-R) := Real.exp_pos (-R)
    have hRsq : 2 * R ≤ R ^ 2 := by nlinarith
    rw [Real.cosh_eq]; linarith
  have hK := hM ⟨(R : ℂ), rfl⟩
  dsimp only at hK
  rw [gaussianCurvature_coshHorosphereGraph hH₀] at hK
  simp only [Complex.ofReal_re] at hK
  have hpow : R ^ 4 ≤ (Real.cosh R) ^ 4 := pow_le_pow_left₀ hR_pos.le hcosh_gt.le 4
  have hRsq_le : R ≤ R ^ 2 := by nlinarith
  have hR4 : R ≤ R ^ 4 := by nlinarith
  have hM_ge : -|M| ≤ M := neg_abs_le M
  have hdiv : |M| / H₀ ^ 2 + 2 ≤ R := le_max_right 2 _
  have hmul : |M| + 2 * H₀ ^ 2 ≤ H₀ ^ 2 * R := by
    have := (div_le_iff₀ hHsq).mp (by linarith : |M| / H₀ ^ 2 ≤ R - 2)
    nlinarith
  have hK_le : H₀ ^ 2 * (1 - (Real.cosh R) ^ 4) ≤ H₀ ^ 2 * (1 - R) := by nlinarith
  linarith

end Remark46Example

/-! ### 3. Schwarzian–Hopf Identity `S(g) = 2Q` (Lemma 4.7, `\label{Lem:202602190936PM}`) -/

section SchwarzianHopfIdentity

private lemma differentiableAt_norm_sq_holo {h : ℂ → ℂ} {z : ℂ} (hh : DifferentiableAt ℂ h z) :
    DifferentiableAt ℝ (fun w ↦ ‖h w‖ ^ 2) z := by
  have heq : (fun w ↦ ‖h w‖ ^ 2) = fun w ↦ (h w).re ^ 2 + (h w).im ^ 2 := by
    ext w; rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [heq]
  have hr := hh.restrictScalars ℝ
  exact ((Complex.reCLM.differentiableAt.comp z hr).pow 2).add
    ((Complex.imCLM.differentiableAt.comp z hr).pow 2)

private lemma realDerivZ_sq_real {u : ℂ → ℝ} {z : ℂ} (hu : DifferentiableAt ℝ u z) :
    realDerivZ (fun w ↦ (u w) ^ 2) z = 2 * (u z : ℂ) * realDerivZ u z := by
  have heq : (fun w ↦ (((u w) ^ 2 : ℝ) : ℂ)) = fun w ↦ (u w : ℂ) * (u w : ℂ) := by
    ext w; push_cast; ring
  have huC : DifferentiableAt ℝ (fun w ↦ (u w : ℂ)) z := ofRealCLM.differentiableAt.comp z hu
  rw [realDerivZ_def, heq, derivZ_mul huC huC, ← realDerivZ_def]; ring

private lemma realDerivZ_log_one_add_eps_norm_sq {h : ℂ → ℂ} {ε : ℝ} {z : ℂ}
    (hh : DifferentiableAt ℂ h z) (hden : 1 + ε * ‖h z‖ ^ 2 ≠ 0) :
    realDerivZ (fun w ↦ Real.log |1 + ε * ‖h w‖ ^ 2|) z =
      (ε : ℂ) * deriv h z * star (h z) / ((1 + ε * ‖h z‖ ^ 2 : ℝ) : ℂ) := by
  have hdiff_in : DifferentiableAt ℝ (fun w ↦ 1 + ε * ‖h w‖ ^ 2) z :=
    (differentiableAt_const (1 : ℝ)).add
      ((differentiableAt_const ε).mul (differentiableAt_norm_sq_holo hh))
  have hlog_eq : (fun w ↦ Real.log |1 + ε * ‖h w‖ ^ 2|) =
      fun w ↦ (1 / 2 : ℝ) * Real.log ((1 + ε * ‖h w‖ ^ 2) ^ 2) := by
    ext w
    rw [← sq_abs (1 + ε * ‖h w‖ ^ 2), Real.log_pow]; push_cast; ring
  have hsq_pos : 0 < (1 + ε * ‖h z‖ ^ 2) ^ 2 := sq_pos_of_ne_zero hden
  have hsq_diff : DifferentiableAt ℝ (fun w ↦ (1 + ε * ‖h w‖ ^ 2) ^ 2) z := hdiff_in.pow 2
  rw [hlog_eq, realDerivZ_const_mul, realDerivZ_log hsq_pos hsq_diff, realDerivZ_sq_real hdiff_in]
  have hin_z : realDerivZ (fun w ↦ 1 + ε * ‖h w‖ ^ 2) z =
      (ε : ℂ) * deriv h z * star (h z) := by
    have hadd : realDerivZ (fun w ↦ 1 + ε * ‖h w‖ ^ 2) z =
        realDerivZ (fun _ ↦ (1 : ℝ)) z + realDerivZ (fun w ↦ ε * ‖h w‖ ^ 2) z :=
      realDerivZ_add (differentiableAt_const (1 : ℝ))
        ((differentiableAt_const ε).mul (differentiableAt_norm_sq_holo hh))
    rw [hadd, realDerivZ_const, zero_add, realDerivZ_const_mul, realDerivZ_norm_sq hh]; ring
  rw [hin_z]
  have hdenC : ((1 + ε * ‖h z‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden
  push_cast; field_simp [hdenC]

private lemma realDerivZZ_log_one_add_eps_norm_sq {h : ℂ → ℂ} {ε : ℝ} {U : Set ℂ}
    (hUo : IsOpen U) (hh : DifferentiableOn ℂ h U)
    (hden : ∀ z ∈ U, 1 + ε * ‖h z‖ ^ 2 ≠ 0) {z : ℂ} (hz : z ∈ U) :
    realDerivZZ (fun w ↦ Real.log |1 + ε * ‖h w‖ ^ 2|) z =
      ((ε : ℂ) * deriv (deriv h) z * star (h z) * ((1 + ε * ‖h z‖ ^ 2 : ℝ) : ℂ) -
        ((ε : ℂ) * deriv h z * star (h z)) ^ 2) /
          ((1 + ε * ‖h z‖ ^ 2 : ℝ) : ℂ) ^ 2 := by
  have hha : AnalyticAt ℂ h z := hh.analyticAt (hUo.mem_nhds hz)
  have hev : realDerivZ (fun w ↦ Real.log |1 + ε * ‖h w‖ ^ 2|) =ᶠ[𝓝 z]
      fun w ↦ (ε : ℂ) * deriv h w * star (h w) / ((1 + ε * ‖h w‖ ^ 2 : ℝ) : ℂ) := by
    filter_upwards [hUo.mem_nhds hz, hh.eventually_differentiableAt (hUo.mem_nhds hz)]
      with w hwU hhw
    exact realDerivZ_log_one_add_eps_norm_sq hhw (hden w hwU)
  rw [realDerivZZ_def, show derivZZ (fun y ↦ (Real.log |1 + ε * ‖h y‖ ^ 2| : ℂ)) z =
    derivZ (realDerivZ (fun y ↦ Real.log |1 + ε * ‖h y‖ ^ 2|)) z from rfl,
    Filter.EventuallyEq.derivZ_eq hev]
  have hnum_d : DifferentiableAt ℝ (fun w ↦ (ε : ℂ) * deriv h w * star (h w)) z := by
    have h1 : DifferentiableAt ℝ (fun w ↦ (ε : ℂ) * deriv h w) z :=
      (hha.deriv.differentiableAt.restrictScalars ℝ).const_mul (ε : ℂ)
    have h2 : DifferentiableAt ℝ (fun w ↦ star (h w)) z :=
      conjCLE.toContinuousLinearMap.differentiableAt.comp z (hha.differentiableAt.restrictScalars ℝ)
    exact h1.mul h2
  have hden_d : DifferentiableAt ℝ (fun w ↦ ((1 + ε * ‖h w‖ ^ 2 : ℝ) : ℂ)) z :=
    ofRealCLM.differentiableAt.comp z ((differentiableAt_const (1 : ℝ)).add
      ((differentiableAt_const ε).mul (differentiableAt_norm_sq_holo hha.differentiableAt)))
  have hden_ne : ((1 + ε * ‖h z‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hden z hz)
  have hdiv_eq : (fun w ↦ (ε : ℂ) * deriv h w * star (h w) / ((1 + ε * ‖h w‖ ^ 2 : ℝ) : ℂ)) =
      fun w ↦ ((ε : ℂ) * deriv h w * star (h w)) * (((1 + ε * ‖h w‖ ^ 2 : ℝ) : ℂ)⁻¹) :=
    funext fun _ ↦ div_eq_mul_inv _ _
  have hinv_z := derivZ_inv hden_d hden_ne
  have hmul_z := derivZ_mul hnum_d (hden_d.inv hden_ne)
  dsimp only [Pi.inv_apply] at hmul_z
  rw [hdiv_eq, hmul_z, show derivZ (fun w ↦ ((1 + ε * ‖h w‖ ^ 2 : ℝ) : ℂ))⁻¹ z =
    derivZ (fun w ↦ ((1 + ε * ‖h w‖ ^ 2 : ℝ) : ℂ)⁻¹) z from rfl, hinv_z]
  have hnum_z : derivZ (fun w ↦ (ε : ℂ) * deriv h w * star (h w)) z =
      (ε : ℂ) * deriv (deriv h) z * star (h z) := by
    have h1 : DifferentiableAt ℝ (fun w ↦ (ε : ℂ) * deriv h w) z :=
      (hha.deriv.differentiableAt.restrictScalars ℝ).const_mul (ε : ℂ)
    have h2 : DifferentiableAt ℝ (fun w ↦ star (h w)) z :=
      conjCLE.toContinuousLinearMap.differentiableAt.comp z (hha.differentiableAt.restrictScalars ℝ)
    have hdz_mul : derivZ (fun w ↦ (ε : ℂ) * deriv h w) z = (ε : ℂ) * deriv (deriv h) z := by
      rw [show (fun w ↦ (ε : ℂ) * deriv h w) = fun w ↦ (ε : ℂ) • deriv h w from rfl,
        derivZ_const_smul, derivZ_eq_deriv_of_differentiableAt hha.deriv.differentiableAt,
        smul_eq_mul]
    have hdz_star : derivZ (fun w ↦ star (h w)) z = 0 := by
      have hfd : fderiv ℝ (fun w ↦ star (h w)) z =
          conjCLE.toContinuousLinearMap.comp (fderiv ℝ h z) :=
        (conjCLE.toContinuousLinearMap.hasFDerivAt.comp z
          (hha.differentiableAt.restrictScalars ℝ).hasFDerivAt).fderiv
      have hCfd : ((ContinuousLinearMap.toSpanSingleton ℂ (deriv h z)).restrictScalars ℝ) =
          fderiv ℝ h z :=
        (hha.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).unique
          (hha.differentiableAt.restrictScalars ℝ).hasFDerivAt
      rw [derivZ_eq_fderiv, hfd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ← hCfd]
      simp only [ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm, mul_one,
        ContinuousLinearEquiv.coe_coe, ContinuousAlgEquiv.coeCLE_apply, conjCAE_apply, map_mul,
        conj_I, neg_mul, mul_neg, sub_neg_eq_add, mul_eq_zero, inv_eq_zero, OfNat.ofNat_ne_zero,
        false_or]
      rw [← mul_assoc, Complex.I_mul_I]; ring
    rw [derivZ_mul h1 h2, hdz_mul, hdz_star, mul_zero, add_zero]
  have hden_z : derivZ (fun w ↦ ((1 + ε * ‖h w‖ ^ 2 : ℝ) : ℂ)) z =
      (ε : ℂ) * deriv h z * star (h z) := by
    rw [← realDerivZ_def]
    have hadd := realDerivZ_add (differentiableAt_const (1 : ℝ))
      ((differentiableAt_norm_sq_holo hha.differentiableAt).const_mul ε)
    rw [hadd, realDerivZ_const, zero_add, realDerivZ_const_mul,
      realDerivZ_norm_sq hha.differentiableAt]; ring
  rw [hnum_z, hden_z]; field_simp [hden_ne]; ring

private lemma realDerivZ_log_norm_deriv {h : ℂ → ℂ} {z : ℂ}
    (hha : AnalyticAt ℂ h z) (hdh : deriv h z ≠ 0) :
    realDerivZ (fun w ↦ Real.log ‖deriv h w‖) z =
      deriv (deriv h) z / (2 * deriv h z) := by
  have heq : (fun w ↦ Real.log ‖deriv h w‖) = fun w ↦ (1 / 2 : ℝ) * Real.log (‖deriv h w‖ ^ 2) := by
    ext w
    rw [Real.log_pow]; push_cast; ring
  have hpos : 0 < ‖deriv h z‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hdh)
  have hdiff : DifferentiableAt ℝ (fun w ↦ ‖deriv h w‖ ^ 2) z :=
    differentiableAt_norm_sq_holo hha.deriv.differentiableAt
  rw [heq, realDerivZ_const_mul, realDerivZ_log hpos hdiff,
     realDerivZ_norm_sq hha.deriv.differentiableAt]
  have hmul : deriv h z * star (deriv h z) = ((‖deriv h z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hnorm_ne : ((‖deriv h z‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  have hstar_ne : star (deriv h z) ≠ 0 := star_ne_zero.mpr hdh
  rw [← hmul]; push_cast; field_simp [hdh, hstar_ne]

private lemma realDerivZZ_log_norm_deriv {h : ℂ → ℂ} {z : ℂ}
    (hha : AnalyticAt ℂ h z) (hdh : deriv h z ≠ 0) :
    realDerivZZ (fun w ↦ Real.log ‖deriv h w‖) z =
      (deriv (deriv (deriv h)) z * deriv h z - deriv (deriv h) z ^ 2) /
        (2 * deriv h z ^ 2) := by
  have hev : realDerivZ (fun w ↦ Real.log ‖deriv h w‖) =ᶠ[𝓝 z]
      fun w ↦ deriv (deriv h) w / (2 * deriv h w) := by
    filter_upwards [hha.eventually_analyticAt, hha.deriv.continuousAt.eventually_ne hdh]
      with w hwa hdw
    exact realDerivZ_log_norm_deriv hwa hdw
  rw [realDerivZZ_def, show derivZZ (fun y ↦ (Real.log ‖deriv h y‖ : ℂ)) z =
    derivZ (realDerivZ (fun y ↦ Real.log ‖deriv h y‖)) z from rfl,
    Filter.EventuallyEq.derivZ_eq hev, derivZ_eq_deriv_of_differentiableAt]
  · have hnum : HasDerivAt (deriv (deriv h)) (deriv (deriv (deriv h)) z) z :=
      hha.deriv.deriv.differentiableAt.hasDerivAt
    have hden : HasDerivAt (fun w ↦ 2 * deriv h w) (2 * deriv (deriv h) z) z := by
      simpa using hha.deriv.differentiableAt.hasDerivAt.const_mul (2 : ℂ)
    have hdiv := hnum.div hden (mul_ne_zero two_ne_zero hdh)
    rw [show (fun w ↦ deriv (deriv h) w / (2 * deriv h w)) =
      (deriv (deriv h)) / (fun w ↦ 2 * deriv h w) from rfl, hdiv.deriv]
    field_simp [hdh]
  · exact hha.deriv.deriv.differentiableAt.div (hha.deriv.differentiableAt.const_mul 2)
      (mul_ne_zero two_ne_zero hdh)

/-- Core local identity for Lemma 4.7 (`\label{Lem:202602190936PM}`):
for any nonzero `ε : ℝ` (`ε = 1` or `ε = -1`), if `e^{ω(z)} = √c |h'(z)| / |1 + ε |h(z)|²|` on an
open set `U`, then `S(h) = 2 Q` everywhere on `U`. -/
theorem schwarzian_eq_two_mul_hopfDiff_of_signed_formula {c ε : ℝ} (hc : 0 < c)
    {ω : ℂ → ℝ} {h : ℂ → ℂ} {U : Set ℂ} (hUo : IsOpen U) (hω : ContDiffOn ℝ 2 ω U)
    (hh : DifferentiableOn ℂ h U) (hdh : ∀ z ∈ U, deriv h z ≠ 0)
    (hden : ∀ z ∈ U, 1 + ε * ‖h z‖ ^ 2 ≠ 0)
    (hform : ∀ z ∈ U, Real.exp (ω z) = Real.sqrt c * ‖deriv h z‖ / |1 + ε * ‖h z‖ ^ 2|)
    {z : ℂ} (hz : z ∈ U) :
    TauCeti.schwarzian h z =
      2 * hopfDiff (horosphereGraph (fun w ↦ Real.exp (-ω w)))
        (graphGaussMap (fun w ↦ Real.exp (-ω w))) z := by
  rw [hopfDiff_horosphereGraph_exp_neg hUo hω hz]
  have hha : AnalyticAt ℂ h z := hh.analyticAt (hUo.mem_nhds hz)
  have hev_ω : ω =ᶠ[𝓝 z] fun w ↦
      Real.log (Real.sqrt c) + Real.log ‖deriv h w‖ - Real.log |1 + ε * ‖h w‖ ^ 2| := by
    filter_upwards [hUo.mem_nhds hz] with w hw
    have h1 := congrArg Real.log (hform w hw)
    rw [Real.log_exp,
      Real.log_div (mul_ne_zero (Real.sqrt_pos.mpr hc).ne' (norm_ne_zero_iff.mpr (hdh w hw)))
        (abs_ne_zero.mpr (hden w hw)),
      Real.log_mul (Real.sqrt_pos.mpr hc).ne' (norm_ne_zero_iff.mpr (hdh w hw))] at h1
    exact h1
  have hcd_log_dh : ContDiffAt ℝ 2 (fun w ↦ Real.log ‖deriv h w‖) z := by
    have ha_d : AnalyticAt ℂ (deriv h) z := hha.deriv
    have hcd_inf : ContDiffAt ℝ ⊤ (deriv h) z :=
      (ha_d.contDiffAt (n := ⊤)).restrict_scalars ℝ
    have hnsq_eq : (fun w ↦ ‖deriv h w‖ ^ 2) =
        fun w ↦ (deriv h w).re ^ 2 + (deriv h w).im ^ 2 := by
      ext w; rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hnsq_cd : ContDiffAt ℝ 2 (fun w ↦ ‖deriv h w‖ ^ 2) z := by
      rw [hnsq_eq]
      exact ((Complex.reCLM.contDiff.contDiffAt.comp z (hcd_inf.of_le (by norm_num))).pow 2).add
        ((Complex.imCLM.contDiff.contDiffAt.comp z (hcd_inf.of_le (by norm_num))).pow 2)
    have heq : (fun w ↦ Real.log ‖deriv h w‖) =
        fun w ↦ (1 / 2 : ℝ) * (Real.log ∘ fun y ↦ ‖deriv h y‖ ^ 2) w := by
      ext w; simp only [Function.comp_apply]; rw [Real.log_pow]; push_cast; ring
    rw [heq]
    exact contDiffAt_const.mul
      ((Real.contDiffAt_log.mpr (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (hdh z hz))).ne').comp
        z hnsq_cd)
  have hcd_log_den : ContDiffAt ℝ 2 (fun w ↦ Real.log |1 + ε * ‖h w‖ ^ 2|) z := by
    have hcd_inf : ContDiffAt ℝ ⊤ h z := (hha.contDiffAt (n := ⊤)).restrict_scalars ℝ
    have hnsq_eq : (fun w ↦ ‖h w‖ ^ 2) = fun w ↦ (h w).re ^ 2 + (h w).im ^ 2 := by
      ext w; rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hnsq_cd : ContDiffAt ℝ 2 (fun w ↦ ‖h w‖ ^ 2) z := by
      rw [hnsq_eq]
      exact ((Complex.reCLM.contDiff.contDiffAt.comp z (hcd_inf.of_le (by norm_num))).pow 2).add
        ((Complex.imCLM.contDiff.contDiffAt.comp z (hcd_inf.of_le (by norm_num))).pow 2)
    have hsq_cd : ContDiffAt ℝ 2 (fun w ↦ (1 + ε * ‖h w‖ ^ 2) ^ 2) z :=
      (contDiffAt_const.add (contDiffAt_const.mul hnsq_cd)).pow 2
    have heq : (fun w ↦ Real.log |1 + ε * ‖h w‖ ^ 2|) =
        fun w ↦ (1 / 2 : ℝ) * (Real.log ∘ fun y ↦ (1 + ε * ‖h y‖ ^ 2) ^ 2) w := by
      ext w; simp only [Function.comp_apply]
      rw [← sq_abs (1 + ε * ‖h w‖ ^ 2), Real.log_pow]; push_cast; ring
    rw [heq]
    exact contDiffAt_const.mul
      ((Real.contDiffAt_log.mpr (sq_pos_of_ne_zero (hden z hz)).ne').comp z hsq_cd)
  have hω_z : realDerivZ ω z =
      deriv (deriv h) z / (2 * deriv h z) -
        (ε : ℂ) * deriv h z * star (h z) / ((1 + ε * ‖h z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Filter.EventuallyEq.realDerivZ_eq hev_ω]
    have hsub1 : realDerivZ (fun w ↦ Real.log (Real.sqrt c) + Real.log ‖deriv h w‖ -
        Real.log |1 + ε * ‖h w‖ ^ 2|) z =
        realDerivZ (fun w ↦ Real.log (Real.sqrt c) + Real.log ‖deriv h w‖) z -
          realDerivZ (fun w ↦ Real.log |1 + ε * ‖h w‖ ^ 2|) z :=
      realDerivZ_sub
        ((differentiableAt_const (Real.log (Real.sqrt c))).add
          (hcd_log_dh.differentiableAt (by norm_num)))
        (hcd_log_den.differentiableAt (by norm_num))
    have hadd1 : realDerivZ (fun w ↦ Real.log (Real.sqrt c) + Real.log ‖deriv h w‖) z =
        realDerivZ (fun _ ↦ Real.log (Real.sqrt c)) z +
          realDerivZ (fun w ↦ Real.log ‖deriv h w‖) z :=
      realDerivZ_add (differentiableAt_const (Real.log (Real.sqrt c)))
        (hcd_log_dh.differentiableAt (by norm_num))
    rw [hsub1, hadd1, realDerivZ_const, zero_add,
      realDerivZ_log_norm_deriv hha (hdh z hz),
      realDerivZ_log_one_add_eps_norm_sq hha.differentiableAt (hden z hz)]
  have hω_zz : realDerivZZ ω z =
      (deriv (deriv (deriv h)) z * deriv h z - deriv (deriv h) z ^ 2) / (2 * deriv h z ^ 2) -
        ((ε : ℂ) * deriv (deriv h) z * star (h z) * ((1 + ε * ‖h z‖ ^ 2 : ℝ) : ℂ) -
          ((ε : ℂ) * deriv h z * star (h z)) ^ 2) /
            ((1 + ε * ‖h z‖ ^ 2 : ℝ) : ℂ) ^ 2 := by
    rw [Filter.EventuallyEq.realDerivZZ_eq hev_ω]
    have hsub2 := realDerivZZ_sub
      ((contDiffAt_const (c := Real.log (Real.sqrt c))).add hcd_log_dh) hcd_log_den
    have hadd2 := realDerivZZ_add (contDiffAt_const (c := Real.log (Real.sqrt c))) hcd_log_dh
    rw [hsub2, hadd2, realDerivZZ_const, zero_add,
      realDerivZZ_log_norm_deriv hha (hdh z hz),
      realDerivZZ_log_one_add_eps_norm_sq hUo hh hden hz]
  rw [hω_z, hω_zz, TauCeti.schwarzian_def, iteratedDeriv_succ, iteratedDeriv_succ,
    iteratedDeriv_one]
  have hdh_ne : deriv h z ≠ 0 := hdh z hz
  have hden_ne : ((1 + ε * ‖h z‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hden z hz)
  field_simp [hdh_ne, hden_ne]; ring

/-- **Lemma 4.7 (`\label{Lem:202602190936PM}`, spherical case `\eqref{Eq:202602200111AM}`)**:
For any CMC surface given by `\eqref{Eq:202602200111AM}`, `S(g) = 2Q` holds everywhere on `U`
(including poles `g z = ∞`). -/
theorem schwarzian_eq_two_mul_hopfDiff_spherical {c : ℝ} (hc : 0 < c)
    {ω : ℂ → ℝ} {g : ℂ → OnePoint ℂ} {U : Set ℂ} (hUo : IsOpen U) (hω : ContDiffOn ℝ 2 ω U)
    (hdev : TauCeti.RiemannSurface.IsSphericalDevMap
      (fun w ↦ (4 / c) * Real.exp (2 * ω w)) g U)
    {z : ℂ} (hz : z ∈ U) :
    riemannSphereSchwarzian g z =
      2 * hopfDiff (horosphereGraph (fun w ↦ Real.exp (-ω w)))
        (graphGaussMap (fun w ↦ Real.exp (-ω w))) z := by
  have hfin : ∀ {f : ℂ → OnePoint ℂ},
      TauCeti.RiemannSurface.IsSphericalDevMap (fun w ↦ (4 / c) * Real.exp (2 * ω w)) f U →
      f z ≠ ∞ →
      riemannSphereSchwarzian f z =
        2 * hopfDiff (horosphereGraph (fun w ↦ Real.exp (-ω w)))
          (graphGaussMap (fun w ↦ Real.exp (-ω w))) z := by
    intro f hf hne
    obtain ⟨hmer, hform⟩ :=
      (isSphericalDevMap_iff_meromorphicImmersion_and_formula hc hUo hω.continuousOn).mp hf
    let V := U ∩ f ⁻¹' {∞}ᶜ
    have hVo : IsOpen V := isOpen_iff_mem_nhds.mpr fun w ⟨hwU, hwf⟩ ↦ Filter.inter_mem
      (hUo.mem_nhds hwU)
      ((hmer.1.mdifferentiableAt (hUo.mem_nhds hwU)).continuousAt.eventually
        (isOpen_ne.mem_nhds hwf))
    have hdiff : DifferentiableOn ℂ (OnePoint.affineChart ∘ f) V := fun w ⟨hwU, hwf⟩ ↦
      (mdifferentiableAt_iff_differentiableAt.mp
        ((OnePoint.mdifferentiableAt_iff_of_ne_infty hwf).mp
          (hmer.1.mdifferentiableAt (hUo.mem_nhds hwU))).2).differentiableWithinAt
    rw [riemannSphereSchwarzian_of_ne_infty hne]
    exact schwarzian_eq_two_mul_hopfDiff_of_signed_formula (ε := 1) hc hVo
      (hω.mono inter_subset_left) hdiff (fun w ⟨hwU, hwf⟩ ↦ hmer.2.1 w hwU hwf)
      (fun _ _ ↦ by positivity)
      (fun w ⟨hwU, hwf⟩ ↦ by
        rw [one_mul, abs_of_pos (by positivity)]
        exact hform w hwU hwf)
      ⟨hz, hne⟩
  by_cases hgz : g z = ∞
  · have hdev' := hdev.smul_su2 hUo TauCeti.RiemannSurface.isSU2_su2InvGL
    have hne' : TauCeti.RiemannSurface.su2InvGL • g z ≠ ∞ := by
      rw [hgz, TauCeti.RiemannSurface.su2InvGL_smul_infty]; exact OnePoint.coe_ne_infty 0
    have hmer := (isSphericalDevMap_iff_meromorphicImmersion_and_formula hc hUo
      hω.continuousOn).mp hdev |>.1
    rw [← (riemannSphereSchwarzian_smul_gl hUo hmer TauCeti.RiemannSurface.su2InvGL).2 z hz]
    exact hfin hdev' hne'
  · exact hfin hdev hgz

/-- **Lemma 4.7 (`\label{Lem:202602190936PM}`, hyperbolic case `\eqref{Eq:202602200112AM}`)**:
For any CMC surface given by `\eqref{Eq:202602200112AM}`, `S(g) = 2Q` holds everywhere on `U`
(including poles `g z = ∞`). -/
theorem schwarzian_eq_two_mul_hopfDiff_hyperbolic {c : ℝ} (hc : 0 < c)
    {ω : ℂ → ℝ} {g : ℂ → OnePoint ℂ} {U : Set ℂ} (hUo : IsOpen U) (hω : ContDiffOn ℝ 2 ω U)
    (hdev : IsHyperbolicDevMap (fun w ↦ (4 / c) * Real.exp (2 * ω w)) g U)
    {z : ℂ} (hz : z ∈ U) :
    riemannSphereSchwarzian g z =
      2 * hopfDiff (horosphereGraph (fun w ↦ Real.exp (-ω w)))
        (graphGaussMap (fun w ↦ Real.exp (-ω w))) z := by
  have hfin : ∀ {f : ℂ → OnePoint ℂ},
      IsHyperbolicDevMap (fun w ↦ (4 / c) * Real.exp (2 * ω w)) f U →
      f z ≠ ∞ →
      riemannSphereSchwarzian f z =
        2 * hopfDiff (horosphereGraph (fun w ↦ Real.exp (-ω w)))
          (graphGaussMap (fun w ↦ Real.exp (-ω w))) z := by
    intro f hf hne
    obtain ⟨hmer, hne1, hform⟩ :=
      (isHyperbolicDevMap_iff_meromorphicImmersion_and_formula hc hUo hω.continuousOn).mp hf
    let V := U ∩ f ⁻¹' {∞}ᶜ
    have hVo : IsOpen V := isOpen_iff_mem_nhds.mpr fun w ⟨hwU, hwf⟩ ↦ Filter.inter_mem
      (hUo.mem_nhds hwU)
      ((hmer.1.mdifferentiableAt (hUo.mem_nhds hwU)).continuousAt.eventually
        (isOpen_ne.mem_nhds hwf))
    have hdiff : DifferentiableOn ℂ (OnePoint.affineChart ∘ f) V := fun w ⟨hwU, hwf⟩ ↦
      (mdifferentiableAt_iff_differentiableAt.mp
        ((OnePoint.mdifferentiableAt_iff_of_ne_infty hwf).mp
          (hmer.1.mdifferentiableAt (hUo.mem_nhds hwU))).2).differentiableWithinAt
    rw [riemannSphereSchwarzian_of_ne_infty hne]
    refine schwarzian_eq_two_mul_hopfDiff_of_signed_formula (ε := -1) hc hVo
      (hω.mono inter_subset_left) hdiff (fun w ⟨hwU, hwf⟩ ↦ hmer.2.1 w hwU hwf)
      (fun w ⟨hwU, hwf⟩ h0 ↦ ?_) (fun w ⟨hwU, hwf⟩ ↦ ?_) ⟨hz, hne⟩
    · apply hne1 w hwU hwf
      have hsq : ‖(OnePoint.affineChart ∘ f) w‖ ^ 2 = 1 ^ 2 := by linear_combination -h0
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
    · have hsub : 1 + (-1 : ℝ) * ‖(OnePoint.affineChart ∘ f) w‖ ^ 2 =
          1 - ‖OnePoint.affineChart (f w)‖ ^ 2 := by
        dsimp only [Function.comp_apply]; ring
      rw [hsub]
      rcases hform w hwU hwf with ⟨hlt, heq⟩ | ⟨hgt, heq⟩
      · have hpos : 0 < 1 - ‖OnePoint.affineChart (f w)‖ ^ 2 := by
          nlinarith [norm_nonneg (OnePoint.affineChart (f w))]
        rw [abs_of_pos hpos]; exact heq
      · have hneg : 1 - ‖OnePoint.affineChart (f w)‖ ^ 2 < 0 := by
          nlinarith [norm_nonneg (OnePoint.affineChart (f w))]
        have habs : |1 - ‖OnePoint.affineChart (f w)‖ ^ 2| =
            ‖OnePoint.affineChart (f w)‖ ^ 2 - 1 := by
          rw [abs_of_neg hneg]; ring
        rw [habs]; exact heq
  by_cases hgz : g z = ∞
  · have hdev' := isHyperbolicDevMap_smul_swapGL hUo hdev
    have hne' : swapGL • g z ≠ ∞ := by
      rw [hgz, swapGL_smul_infty]; exact OnePoint.coe_ne_infty 0
    have hmer := (isHyperbolicDevMap_iff_meromorphicImmersion_and_formula hc hUo
      hω.continuousOn).mp hdev |>.1
    rw [← (riemannSphereSchwarzian_smul_gl hUo hmer swapGL).2 z hz]
    exact hfin hdev' hne'
  · exact hfin hdev hgz

end SchwarzianHopfIdentity

end Papers.arxiv_2603_17727
