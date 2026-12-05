module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zavier Li, "Optimization Geometrodynamics:
   Variational Reduction and Interaction Curvature", arXiv:2607.06723,
   https://arxiv.org/abs/2607.06723. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.HessianComparison
public import PaperLib.Geometry.Riemannian.IndexForm
public import PaperLib.Geometry.Riemannian.ParallelTransport
public import Mathlib.Analysis.Convex.Strong

import PaperLib.Geometry.Riemannian.SecondVariation
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Variation

/-!
# Hyperbolic Majorant $\psi$ and Squared-Distance Hessian Comparison

This module formalizes the hyperbolic curvature-comparison factor $\psi(s) = s \coth s$
($\psi(0) = 1$) and Lemma 2 of *Optimization
Geometrodynamics: Variational Reduction and Interaction Curvature* (`arXiv:2607.06723`) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), proving the two-sided Hessian
$g_x \preceq \mathrm{Hess}\, h(x) \preceq \psi(\sqrt{\kappa} R) g_x$ and global $1$-strong
geodesic convexity of $h(x) = \frac{1}{2} d(z, x)^2$ on finite-dimensional Hadamard manifolds with
$-\kappa \le \mathrm{sec} \le 0$.

## Main declarations

* `Papers.arxiv_2607_06723.psiMajorant`,
  `Papers.arxiv_2607_06723.continuous_psiMajorant`,
  `Papers.arxiv_2607_06723.strictMonoOn_psiMajorant`,
  `Papers.arxiv_2607_06723.one_le_psiMajorant`,
  `Papers.arxiv_2607_06723.psiMajorant_pos`: hyperbolic curvature-comparison factor $\psi$.
* `Papers.arxiv_2607_06723.squaredDistanceHessianComparison`,
  `Papers.arxiv_2607_06723.strongConvexOn_half_dist_sq`: Lemma 2 squared-distance Hessian
  comparison and global $1$-strong geodesic convexity.

## Source correspondence

* `sections/05_certified_solver.tex`:
   (`psiMajorant`).
* `appendix/f_solver_recovery_proofs.tex`:
  :
  `squaredDistanceHessianComparison`, `strongConvexOn_half_dist_sq`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Function Manifold Matrix Metric Module Set Topology
open TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace Topology

namespace Papers.arxiv_2607_06723

/-! ### Riemannian geodesic and tangent-bundle helpers -/

section ManifoldHelpers

private lemma hasDerivAt_half_mul_sq (c s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (c / 2) * u ^ 2) (c * s) s := by
  convert (hasDerivAt_pow 2 s).const_mul (c / 2) using 1
  norm_num
  ring

section BasicManifoldHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private lemma cast_tangentSpace_heq {p q : M} (h : q = p) (v : TangentSpace I q) :
    HEq (h ▸ v : TangentSpace I p) v := by
  subst h
  rfl

private lemma cast_tangentSpace_eq_of_mk_eq {q₁ q₂ x : M} (h₁ : q₁ = x) (h₂ : q₂ = x)
    {v₁ : TangentSpace I q₁} {v₂ : TangentSpace I q₂}
    (heq : TotalSpace.mk' E q₁ v₁ = TotalSpace.mk' E q₂ v₂) :
    v₁ = h₁.symm ▸ (h₂ ▸ v₂ : TangentSpace I x) := by
  subst h₁
  subst h₂
  exact TotalSpace.mk_inj.mp heq

private lemma cast_section_apply {p q : M} (h : q = p) (V : ∀ y : M, TangentSpace I y) :
    (h ▸ V q : TangentSpace I p) = V p := by
  subst h
  rfl

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

private lemma cast_tangentSpace_norm {p q : M} (h : q = p) (w : TangentSpace I p) :
    ‖(h.symm ▸ w : TangentSpace I q)‖ = ‖w‖ := by
  subst h
  rfl

private lemma cast_tangentSpace_inner {p q : M} (h : q = p) (w : TangentSpace I p)
    (u : TangentSpace I q) :
    inner ℝ (h.symm ▸ w : TangentSpace I q) u = inner ℝ w (h ▸ u : TangentSpace I p) := by
  subst h
  rfl

private lemma linearIndependent_two_of_inner_eq_zero {x : M} {v w : TangentSpace I x}
    (hv : v ≠ 0) (hw : w ≠ 0) (horth : inner ℝ v w = 0) : LinearIndependent ℝ ![v, w] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hc' : c 0 • v + c 1 • w = 0 := by simpa [Fin.sum_univ_two] using hc
  have h0 : c 0 = 0 := by
    have hi := congrArg (fun u ↦ inner ℝ u v) hc'
    simp only [inner_add_left, real_inner_smul_left, (real_inner_comm _ _).trans horth,
      mul_zero, add_zero, inner_zero_left, real_inner_self_eq_norm_sq] at hi
    exact (mul_eq_zero.mp hi).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv))
  have h1 : c 1 = 0 := by
    have hi := congrArg (fun u ↦ inner ℝ u w) hc'
    simp only [inner_add_left, real_inner_smul_left, horth, mul_zero, zero_add, inner_zero_left,
      real_inner_self_eq_norm_sq] at hi
    exact (mul_eq_zero.mp hi).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr hw))
  intro i
  fin_cases i <;> assumption

end BasicManifoldHelpers

section GeodesicHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private lemma contDiff_two_comp_geodesic
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f) {γ : ℝ → M} (hγ : IsGeodesicCurveOn I γ Set.univ) :
    ContDiff ℝ 2 (f ∘ γ) := by
  rw [← contMDiff_iff_contDiff]
  exact hf.comp fun _ ↦ (hγ.contMDiffOn.contMDiffAt Filter.univ_mem).of_le (by simp)

private lemma maximalGeodesic_smul_props [I.Boundaryless]
    (hExpNorm : ∀ p : M, IsNormalDomain I M p Set.univ) (p : M) (w : TangentSpace I p) :
    let γ : ℝ → M := fun t ↦ riemannianExp I M p (t • w)
    IsGeodesicCurveOn I γ Set.univ ∧ (∀ t : ℝ, ‖curveVelocity I γ t‖ = ‖w‖) ∧
      (∀ (h0 : γ 0 = p), (h0 ▸ curveVelocity I γ 0 : TangentSpace I p) = w) := by
  intro γ
  have hγ_eq : γ = maximalGeodesic I M p w := funext fun t ↦ riemannianExp_smul p w t
  have hint : geodesicInterval I M p w = Set.univ := by
    rw [geodesicInterval_eq_preimage_expDomain,
      Set.univ_subset_iff.mp (hExpNorm p).subset_expDomain, preimage_univ]
  have hfrom : IsGeodesicCurveOnFrom I γ Set.univ p w := by
    rw [hγ_eq, ← hint]
    exact isGeodesicCurveOnFrom_maximalGeodesic p w
  refine ⟨hfrom.isGeodesicCurveOn, fun t ↦ ?_, fun h0 ↦ ?_⟩
  · rw [hγ_eq, ← curveVelocityWithin_univ, ← hint]
    exact norm_curveVelocityWithin_maximalGeodesic (hint ▸ Set.mem_univ t)
  · have hvel := hfrom.velocity_heq
    rw [curveVelocityWithin_univ] at hvel
    exact eq_of_heq ((cast_tangentSpace_heq h0 _).trans hvel)

private lemma hasDerivAt_deriv_comp_riemannianExp_smul [I.Boundaryless]
    (hExpNorm : ∀ p : M, IsNormalDomain I M p Set.univ) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f)
    (p : M) (w : TangentSpace I p) (t : ℝ) :
    let γ : ℝ → M := fun s ↦ riemannianExp I M p (s • w)
    HasDerivAt (deriv (f ∘ γ))
      (hessian I f (γ t) (curveVelocity I γ t) (curveVelocity I γ t)) t := by
  intro γ
  obtain ⟨hγ_geo, _, _⟩ := maximalGeodesic_smul_props hExpNorm p w
  have hcomp_c2 := contDiff_two_comp_geodesic hf hγ_geo
  let γ_t : ℝ → M := γ ∘ fun s : ℝ ↦ 1 * s + t
  have hγ_t0 : γ_t 0 = γ t := by simp [γ_t]
  have hd2 := hasDerivAt_deriv_comp_geodesicOn_eq_hessian (hf.contMDiffAt (x := γ t))
    Filter.univ_mem (hγ_geo.comp_affine 1 t uniqueDiffOn_univ (mapsTo_univ _ _)) hγ_t0
  have hderiv_shift : deriv (deriv (f ∘ γ_t)) 0 = deriv (deriv (f ∘ γ)) t := by
    rw [show deriv (f ∘ γ_t) = fun s ↦ deriv (f ∘ γ) (1 * s + t) from funext fun s ↦ by
      simpa [γ_t, Function.comp_def] using (((hcomp_c2.differentiable two_ne_zero)
        (1 * s + t)).hasDerivAt.comp s (((hasDerivAt_id s).const_mul 1).add_const t)).deriv]
    simpa [Function.comp_def] using (((hcomp_c2.differentiable_deriv_two)
      (1 * (0 : ℝ) + t)).hasDerivAt.comp (0 : ℝ)
      (((hasDerivAt_id (0 : ℝ)).const_mul 1).add_const t)).deriv
  have haff : HasDerivAt (fun s : ℝ ↦ 1 * s + t) 1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 1).add_const t
  have hvel_shift : (hγ_t0 ▸ curveVelocity I γ_t 0 : TangentSpace I (γ t)) =
      curveVelocity I γ t := by
    have hvel := curveVelocity_comp haff
      ((hγ_geo.contMDiffOn.contMDiffAt Filter.univ_mem).mdifferentiableAt two_ne_zero)
    rw [one_smul, one_mul, zero_add] at hvel
    exact eq_of_heq ((cast_tangentSpace_heq hγ_t0 _).trans (heq_of_eq hvel))
  have hd2_self := ((hcomp_c2.differentiable_deriv_two) t).hasDerivAt
  rwa [← hderiv_shift, hd2.deriv, hvel_shift] at hd2_self

private lemma hessian_eq_of_eventuallyEq {f g : M → ℝ} {q : M}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f q) (hg : ContMDiffAt I 𝓘(ℝ) 2 g q)
    (hfg : f =ᶠ[𝓝 q] g) (v w : TangentSpace I q) : hessian I f q v w = hessian I g q v w := by
  let _ : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hgrad_ev : mgradient I f =ᶠ[𝓝 q] mgradient I g := by
    filter_upwards [hfg.eventuallyEq_nhds] with x hx
    refine @ext_inner_right ℝ (TangentSpace I x) _ _ _ _ _ fun u ↦ ?_
    rw [inner_mgradient, inner_mgradient, hx.mvfderiv_eq]
  rw [hessian_def, hessian_def, (leviCivitaConnection I
    M).isCovariantDerivativeOnUniv.congr_of_eventuallyEq ((contMDiffAt_mgradient (n := 1) (by
    simpa only [one_add_one_eq_two] using hf)).mdifferentiableAt one_ne_zero)
    ((contMDiffAt_mgradient (n := 1) (by simpa only [one_add_one_eq_two] using
    hg)).mdifferentiableAt one_ne_zero) Filter.univ_mem hgrad_ev]

private lemma hessian_const_mul {f : M → ℝ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (c : ℝ) (v w : TangentSpace I x) :
    hessian I (fun q ↦ c * f q) x v w = c * hessian I f x v w := by
  change hessian I ((fun t : ℝ ↦ c * t) ∘ f) x v w = _
  rw [hessian_comp (I := I) (h := fun t : ℝ ↦ c * t) (f := f) (x := x) (contDiffAt_const.mul
    contDiffAt_id) hf v w,
    show deriv (fun t : ℝ ↦ c * t) (f x) = c by simp,
    show deriv (deriv (fun t : ℝ ↦ c * t)) (f x) = 0 by
      rw [show deriv (fun t : ℝ ↦ c * t) = fun _ ↦ c from funext fun _ ↦ by simp, deriv_const],
    zero_mul, zero_mul, add_zero]

private lemma contMDiffOn_zero_alongCurveWithin_leviCivitaConnection {γ : ℝ → M}
    {V : ∀ t, TangentSpace I (γ t)} {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    (hV : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1 (fun r ↦ TotalSpace.mk' E (γ r) (V r)) s) :
    ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 0
      (fun r ↦ TotalSpace.mk' E (γ r) (alongCurveWithin (leviCivitaConnection I M) γ V s r)) s := by
  let _ : IsManifold I (0 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I (0 + 1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : ContMDiffVectorBundle (0 + 1) E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  exact CovariantDerivative.contMDiffOn_alongCurveWithin (n := 0) (leviCivitaConnection I M) γ V
    (fun x ↦ contMDiffCovariantDerivativeOn_leviCivitaConnection (m := ∞) (k := ∞)
      (trivializationAt E (TangentSpace I) x).open_baseSet (by simp) (by simp)) hs hV

end GeodesicHelpers

end ManifoldHelpers

/-! ### Hyperbolic majorant $\psi$ and squared-distance Hessian comparison (Lemma 2) -/

section SquaredDistanceComparison

/-- The hyperbolic curvature-comparison factor $\psi(s) = s \coth s$ for $s \ne 0$ and
$\psi(0) = 1$. -/
def psiMajorant (s : ℝ) : ℝ := if s = 0 then 1 else s * Real.cosh s / Real.sinh s

/-- Definitional equality for `psiMajorant`. -/
theorem psiMajorant_def (s : ℝ) :
    psiMajorant s = if s = 0 then 1 else s * Real.cosh s / Real.sinh s := by
  rfl

@[simp]
theorem psiMajorant_zero : psiMajorant 0 = 1 :=
  ite_eq_left_iff.mpr fun h ↦ absurd rfl h

/-- For $s \ne 0$, $\psi(s) = s \cosh s / \sinh s$. -/
theorem psiMajorant_of_ne_zero {s : ℝ} (hs : s ≠ 0) :
    psiMajorant s = s * Real.cosh s / Real.sinh s :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hs

/-- Evenness $\psi(-s) = \psi(s)$. -/
theorem psiMajorant_neg (s : ℝ) : psiMajorant (-s) = psiMajorant s := by
  by_cases hs : s = 0
  · subst hs; simp
  · rw [psiMajorant_of_ne_zero (neg_ne_zero.mpr hs), psiMajorant_of_ne_zero hs,
      Real.cosh_neg, Real.sinh_neg]
    ring

/-- The majorant $\psi$ is continuous on $\mathbb{R}$, including at $s = 0$. -/
theorem continuous_psiMajorant : Continuous psiMajorant := by
  rw [continuous_iff_continuousAt]
  intro s
  by_cases hs : s = 0
  · subst hs
    rw [ContinuousAt, psiMajorant_zero]
    have hd0 : HasDerivAt Real.sinh 1 0 := by simpa using Real.hasDerivAt_sinh 0
    have hslope : Tendsto (fun t : ℝ ↦ Real.sinh t / t) (𝓝[≠] 0) (𝓝 1) :=
      (hasDerivAt_iff_tendsto_slope.mp hd0).congr' (by
        filter_upwards [self_mem_nhdsWithin] with t _
        simp [slope_def_field, div_eq_inv_mul])
    have hquot : Tendsto (fun t : ℝ ↦ t / Real.sinh t) (𝓝[≠] 0) (𝓝 1) := by
      have hinv := hslope.inv₀ one_ne_zero
      rw [inv_one] at hinv
      exact hinv.congr' (by
        filter_upwards [self_mem_nhdsWithin] with t _
        simp only [inv_div])
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ', hδ'_pos, hδ'⟩ := Metric.tendsto_nhdsWithin_nhds.mp (by
      simpa [Real.cosh_zero] using hquot.mul
        ((Real.continuous_cosh.tendsto 0).mono_left nhdsWithin_le_nhds) :
      Tendsto (fun t : ℝ ↦ (t / Real.sinh t) * Real.cosh t) (𝓝[≠] 0) (𝓝 1)) ε hε
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ'_pos] with t ht
    by_cases ht0 : t = 0
    · subst ht0; simp [hε]
    · have h1 := hδ' ht0 ht
      rwa [psiMajorant_of_ne_zero ht0, ← div_mul_eq_mul_div]
  · have hcont_away : ContinuousOn (fun t : ℝ ↦ t * Real.cosh t / Real.sinh t) {t | t ≠ 0} :=
      (continuous_id.mul Real.continuous_cosh).continuousOn.div
        Real.continuous_sinh.continuousOn (fun _ hx ↦ Real.sinh_ne_zero.mpr hx)
    refine (hcont_away.continuousAt (isOpen_ne.mem_nhds hs)).congr ?_
    filter_upwards [isOpen_ne.mem_nhds hs] with t ht
    exact (psiMajorant_of_ne_zero ht).symm

/-- $\psi$ is strictly increasing on $[0, \infty)$. -/
theorem strictMonoOn_psiMajorant : StrictMonoOn psiMajorant (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) continuous_psiMajorant.continuousOn fun s hs ↦ ?_
  have hs_pos : 0 < s := by simpa [interior_Ici] using hs
  have hsinh_ne := Real.sinh_ne_zero.mpr hs_pos.ne'
  have hev : psiMajorant =ᶠ[𝓝 s] fun t ↦ t * Real.cosh t / Real.sinh t := by
    filter_upwards [isOpen_ne.mem_nhds hs_pos.ne'] with t ht
    exact psiMajorant_of_ne_zero ht
  have hd_psi : HasDerivAt (fun t : ℝ ↦ t * Real.cosh t / Real.sinh t)
      (((1 * Real.cosh s + s * Real.sinh s) * Real.sinh s -
        (s * Real.cosh s) * Real.cosh s) / Real.sinh s ^ 2) s :=
    (((hasDerivAt_id' s).mul (Real.hasDerivAt_cosh s)).div (Real.hasDerivAt_sinh s) hsinh_ne)
  rw [hev.deriv_eq, hd_psi.deriv]
  refine div_pos ?_ (sq_pos_of_ne_zero hsinh_ne)
  have hstrict : StrictMonoOn (fun t : ℝ ↦ Real.sinh t - t) (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop) fun t ht ↦ by
      have ht_pos : 0 < t := by simpa [interior_Ici] using ht
      have hd : deriv (fun r : ℝ ↦ Real.sinh r - r) t = Real.cosh t - 1 :=
        ((Real.hasDerivAt_sinh t).sub (hasDerivAt_id t)).deriv
      rw [hd, Real.cosh_eq, sub_pos, lt_div_iff₀ zero_lt_two]
      linarith [Real.add_one_lt_exp ht_pos.ne', Real.add_one_lt_exp (neg_ne_zero.mpr ht_pos.ne')]
  have h2s : 0 < Real.sinh (2 * s) - 2 * s := by
    simpa using hstrict (le_rfl : (0 : ℝ) ∈ Set.Ici 0) (Set.mem_Ici.mpr (by linarith))
      (by linarith : (0 : ℝ) < 2 * s)
  rw [show (1 * Real.cosh s + s * Real.sinh s) * Real.sinh s -
      (s * Real.cosh s) * Real.cosh s = Real.sinh s * Real.cosh s - s by
    linear_combination -s * Real.cosh_sq_sub_sinh_sq s]
  rw [Real.sinh_two_mul] at h2s
  linarith

/-- Lower bound $1 \le \psi(s)$ for all $s \in \mathbb{R}$. -/
theorem one_le_psiMajorant (s : ℝ) : 1 ≤ psiMajorant s := by
  rcases le_total 0 s with hs | hs
  · rw [← psiMajorant_zero]
    exact strictMonoOn_psiMajorant.monotoneOn (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hs hs
  · rw [← psiMajorant_neg, ← psiMajorant_zero]
    exact strictMonoOn_psiMajorant.monotoneOn (le_rfl : (0 : ℝ) ∈ Set.Ici 0)
      (neg_nonneg.mpr hs) (neg_nonneg.mpr hs)

/-- Positivity $0 < \psi(s)$ for all $s \in \mathbb{R}$. -/
theorem psiMajorant_pos (s : ℝ) : 0 < psiMajorant s :=
  zero_lt_one.trans_le (one_le_psiMajorant s)

private lemma strongConvexOn_Icc_of_deriv2_ge {f : ℝ → ℝ} {a b μ : ℝ}
    (hf : ContDiff ℝ 2 f) (h2 : ∀ t ∈ Icc a b, μ ≤ deriv (deriv f) t) :
    StrongConvexOn (Icc a b) μ f := by
  let g : ℝ → ℝ := fun s ↦ f s - (μ / 2) * s ^ 2
  have hg : ContDiff ℝ 2 g := hf.sub ((contDiff_id.pow 2).const_smul (μ / 2))
  have hg1 : deriv g = fun r ↦ deriv f r - μ * r := funext fun r ↦
    (((hf.differentiable two_ne_zero) r).hasDerivAt.sub (hasDerivAt_half_mul_sq μ r)).deriv
  have hg_conv : ConvexOn ℝ (Icc a b) g := convexOn_of_deriv2_nonneg (convex_Icc a b)
    hg.continuous.continuousOn (hg.differentiable two_ne_zero).differentiableOn
    hg.differentiable_deriv_two.differentiableOn fun s hs ↦ by
      have hmul : HasDerivAt (fun u : ℝ ↦ μ * u) μ s := by
        simpa using (hasDerivAt_id s).const_mul μ
      have hg2 : deriv^[2] g s = deriv (deriv f) s - μ := by
        change deriv (deriv g) s = deriv (deriv f) s - μ
        rw [hg1]
        exact ((hf.differentiable_deriv_two s).hasDerivAt.sub hmul).deriv
      rw [hg2]
      linarith [h2 s (interior_subset hs)]
  refine ⟨convex_Icc a b, fun x hx y hy u v hu hv huv ↦ ?_⟩
  have hc := hg_conv.2 hx hy hu hv huv
  simp only [g, smul_eq_mul] at hc
  dsimp only
  have hsq : u * ((μ / 2) * x ^ 2) + v * ((μ / 2) * y ^ 2) -
      (μ / 2) * (u * x + v * y) ^ 2 = (μ / 2) * u * v * (x - y) ^ 2 := by
    calc u * ((μ / 2) * x ^ 2) + v * ((μ / 2) * y ^ 2) - (μ / 2) * (u * x + v * y) ^ 2
        = (u + v) * (u * ((μ / 2) * x ^ 2) + v * ((μ / 2) * y ^ 2)) -
            (μ / 2) * (u * x + v * y) ^ 2 := by rw [huv, one_mul]
      _ = (μ / 2) * u * v * (x - y) ^ 2 := by ring
  rw [Real.norm_eq_abs, sq_abs]
  simp only [smul_eq_mul]
  linarith only [hc, hsq]

private lemma radialComparisonEnergy_props {κ s : ℝ} (hκ : 0 ≤ κ) (hs_pos : 0 < s) :
    let φ : ℝ → ℝ := if κ = 0 then fun t ↦ t / s else
      fun t ↦ Real.sinh (Real.sqrt κ * t) / Real.sinh (Real.sqrt κ * s)
    ContDiff ℝ ∞ φ ∧ φ 0 = 0 ∧ φ s = 1 ∧
      (∫ t in (0 : ℝ)..s, (deriv φ t ^ 2 + κ * φ t ^ 2)) = psiMajorant (Real.sqrt κ * s) / s := by
  intro φ
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp [φ]
    split_ifs
    · exact contDiff_id.div_const s
    · exact (Real.contDiff_sinh.comp (contDiff_const.mul contDiff_id)).div_const _
  · dsimp [φ]
    split_ifs <;> simp
  · dsimp [φ]
    split_ifs with h0
    · exact div_self hs_pos.ne'
    · exact div_self (Real.sinh_ne_zero.mpr
        (mul_pos (Real.sqrt_pos.mpr (lt_of_le_of_ne hκ (Ne.symm h0))) hs_pos).ne')
  · dsimp [φ]
    split_ifs with h0
    · subst h0
      simp only [Real.sqrt_zero, zero_mul, psiMajorant_zero, add_zero]
      have hd_lin (t : ℝ) : deriv (fun x : ℝ ↦ x / s) t = 1 / s := by simp
      simp_rw [hd_lin]
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      field_simp [hs_pos.ne']
    · set μ : ℝ := Real.sqrt κ
      have hμ_pos := Real.sqrt_pos.mpr (lt_of_le_of_ne hκ (Ne.symm h0))
      set denom : ℝ := Real.sinh (μ * s)
      have hdenom_ne := Real.sinh_ne_zero.mpr (mul_pos hμ_pos hs_pos).ne'
      have ha (t : ℝ) : HasDerivAt (fun x ↦ Real.sinh (μ * x) / denom)
          (μ * Real.cosh (μ * t) / denom) t := by
        convert ((((hasDerivAt_id' t).const_mul μ).sinh).div_const denom) using 1
        ring
      have hb (t : ℝ) : HasDerivAt (fun x ↦ μ * Real.cosh (μ * x) / denom)
          (μ ^ 2 * Real.sinh (μ * t) / denom) t := by
        convert (((((hasDerivAt_id' t).const_mul μ).cosh).const_mul μ).div_const denom) using 1
        ring
      simp_rw [fun t ↦ (ha t).deriv]
      have hint_val := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := s)
        (f := fun t ↦ (Real.sinh (μ * t) / denom) * (μ * Real.cosh (μ * t) / denom))
        (f' := fun t ↦ (μ * Real.cosh (μ * t) / denom) ^ 2 + κ * (Real.sinh (μ * t) / denom) ^ 2)
        (fun t _ ↦ by
          convert (ha t).mul (hb t) using 1
          dsimp [μ]
          rw [Real.sq_sqrt hκ]
          ring)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      rw [hint_val, show (Real.sinh (μ * 0) / denom) * (μ * Real.cosh (μ * 0) / denom) = 0 by
        simp, sub_zero, div_self hdenom_ne, one_mul,
        psiMajorant_of_ne_zero (mul_pos hμ_pos hs_pos).ne']
      dsimp [denom, μ]
      field_simp [hs_pos.ne', hdenom_ne]

section HadamardComparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] in
private lemma cast_tangentSpace_zero {p q : M} (h : p = q) :
    (h ▸ (0 : TangentSpace I p) : TangentSpace I q) = 0 := by
  cases h
  rfl

omit [I.Boundaryless] [IsRiemannianManifold I M] in
private lemma transport_jacobi_along_eq {f g : ℝ → M} (hfg : f = g) {s val : ℝ} {x : M}
    {X : TangentSpace I x} (J : ∀ t, TangentSpace I (f t))
    (h1 : IsJacobiFieldOn I f J (Icc 0 s)) (h2 : J 0 = 0) (h3 : f s = x)
    (h4 : J s = h3.symm ▸ X) (h5 : val = geodesicIndexForm I f J J 0 s) :
    ∃ (hgs : g s = x) (J' : ∀ t, TangentSpace I (g t)),
      IsJacobiFieldOn I g J' (Icc 0 s) ∧ J' 0 = 0 ∧ J' s = hgs.symm ▸ X ∧
        val = geodesicIndexForm I g J' J' 0 s := by
  cases hfg
  exact ⟨h3, J, h1, h2, h4, h5⟩

private lemma hessian_dist_orth_eq_indexForm
    (hExpNorm : ∀ p : M, IsNormalDomain I M p Set.univ) {z x : M} (hnez : x ≠ z)
    {X : TangentSpace I x} (hX_orth : inner ℝ (mgradient I (dist z) x) X = 0) :
    let s : ℝ := dist z x
    let r : ℝ := s + 1
    let w₀ : TangentSpace I z := riemannianLog I M z (Metric.ball 0 r) x
    let γ : ℝ → M := fun t ↦ riemannianExp I M z (t • (‖w₀‖⁻¹ • w₀))
    ∃ (hγs : γ s = x) (J : ∀ t, TangentSpace I (γ t)),
      IsJacobiFieldOn I γ J (Icc 0 s) ∧ J 0 = 0 ∧ J s = hγs.symm ▸ X ∧
        hessian I (dist z) x X X = geodesicIndexForm I γ J J 0 s := by
  intro s r w₀ γ
  have hs_pos := dist_pos.mpr hnez.symm
  have hr : 0 < r := by positivity
  have hBall := (hExpNorm z).ball (Set.subset_univ _) hr
  have hx_ball : x ∈ Metric.ball z r := by
    rw [Metric.mem_ball, dist_comm]; dsimp [r, s]; linarith
  have hdist_c2 : ContMDiffAt I 𝓘(ℝ) 2 (dist z) x :=
    (contMDiffAt_dist_of_mem_ball_ne hBall hx_ball hnez).of_le (by simp)
  have hw₀_norm := norm_riemannianLog_eq_dist hBall hx_ball
  let η : ℝ → M := maximalGeodesic I M x X
  let w_log : ℝ → TangentSpace I z := fun ε ↦ riemannianLog I M z (Metric.ball 0 r) (η ε)
  let F : ℝ → ℝ → M := fun ε t ↦ riemannianExp I M z ((t / s) • w_log ε)
  have hη_geo := (isGeodesicCurveOnFrom_maximalGeodesic x X).isGeodesicCurveOn
  have hη0 := maximalGeodesic_zero x X
  have hη0' : η 0 = x := hη0
  have hη_vel0 : (hη0 ▸ curveVelocity I η 0 : TangentSpace I x) = X := by
    have hvel := (isGeodesicCurveOnFrom_maximalGeodesic x X).velocity_heq
    rw [curveVelocityWithin_of_mem_nhds (isOpen_geodesicInterval.mem_nhds
      zero_mem_geodesicInterval)] at hvel
    exact eq_of_heq ((cast_tangentSpace_heq hη0 _).trans hvel)
  have hF0_eq : F 0 = γ := funext fun t ↦ by
    change riemannianExp I M z ((t / s) • riemannianLog I M z (Metric.ball 0 r) (η 0)) = _
    rw [hη0']; dsimp [γ]; rw [hw₀_norm, smul_smul, div_eq_mul_inv]
  obtain ⟨hγ_geo_base, _, _⟩ := maximalGeodesic_smul_props hExpNorm z (‖w₀‖⁻¹ • w₀)
  have hγs : γ s = x := by
    dsimp [γ]
    rw [hw₀_norm, smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]
    exact riemannianExp_riemannianLog (mem_image_riemannianExp_ball_of_mem_ball hBall hx_ball)
  let J : ∀ t, TangentSpace I (F 0 t) := variationField I F
  have hF_smooth (τ : ℝ) : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (Function.uncurry F) (0, τ) :=
    (contMDiffAt_riemannianExp ((hExpNorm z).subset_expDomain
      (Set.mem_univ _))).comp (0, τ) ((contMDiffAt_iff_contDiffAt.mpr
        (contDiffAt_snd.div_const s)).smul (ContMDiffAt.comp (g := w_log) (f := Prod.fst) (0, τ)
          ((hBall.contMDiffOn_riemannianLog.contMDiffAt (hBall.isOpen_image.mem_nhds
            (mem_image_riemannianExp_ball_of_mem_ball hBall
              (by rwa [hη0'] : η 0 ∈ Metric.ball z r)))).comp 0
            (hη_geo.contMDiffOn_infty.contMDiffAt (isOpen_geodesicInterval.mem_nhds
              zero_mem_geodesicInterval))) (contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst)))
  have hF_right_ev : (fun ε ↦ F ε s) =ᶠ[𝓝 (0 : ℝ)] η := by
    filter_upwards [(hη_geo.contMDiffOn.contMDiffAt
      (isOpen_geodesicInterval.mem_nhds zero_mem_geodesicInterval)).continuousAt.preimage_mem_nhds
      (Metric.isOpen_ball.mem_nhds (by rwa [hη0'] : η 0 ∈ Metric.ball z r))] with ε hε
    dsimp [F, w_log]
    rw [div_self hs_pos.ne', one_smul]
    exact riemannianExp_riemannianLog (mem_image_riemannianExp_ball_of_mem_ball hBall hε)
  have hJ_jacobi := (isJacobiFieldOn_variationField isOpen_univ
    (fun τ _ ↦ (hF_smooth τ).of_le (by simp)) fun τ _ ↦ Filter.Eventually.of_forall fun ε ↦ by
      rw [show F ε = maximalGeodesic I M z (s⁻¹ • w_log ε) from funext fun u' ↦ by
        dsimp [F, w_log]; rw [← riemannianExp_smul, smul_smul, div_eq_mul_inv]]
      exact acceleration_maximalGeodesic_eq_zero (by
        rw [geodesicInterval_eq_preimage_expDomain,
          Set.univ_subset_iff.mp (hExpNorm z).subset_expDomain]
        exact Set.mem_univ τ)).mono
    (uniqueDiffOn_Icc hs_pos) (subset_univ _)
  have hJ0 : J 0 = 0 := by
    dsimp [J]
    rw [variationField_apply, show (fun q ↦ F q 0) = fun _ ↦ z from funext fun ε ↦ by simp [F]]
    exact curveVelocity_const z
  have hFs0 : F 0 s = x := hF0_eq ▸ hγs
  have hJs : J s = hFs0.symm ▸ X := (cast_tangentSpace_eq_of_mk_eq hFs0 hη0 (by
    simpa only [curveVelocityLiftWithin_apply, curveVelocityWithin_univ, variationField_apply, J]
      using Filter.EventuallyEq.curveVelocityLiftWithin_eq (I := I) (γ := fun ε ↦ F ε s) (δ := η)
        (s := univ) (t := (0 : ℝ)) (by rw [nhdsWithin_univ]; exact hF_right_ev)
        hF_right_ev.self_of_nhds)).trans (by rw [hη_vel0])
  have hhess_idx : hessian I (dist z) x X X = geodesicIndexForm I (F 0) J J 0 s := by
    let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
    let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    have hacc_right : acceleration (leviCivitaConnection I M) (fun ε ↦ F ε s) 0 = 0 := by
      obtain ⟨U₀, hU₀_sub, hU₀_open, h0U₀⟩ := _root_.mem_nhds_iff.mp (by
        filter_upwards [hF_right_ev.eventuallyEq_nhds] with ε hε
        simpa only [curveVelocityLiftWithin_apply, curveVelocityWithin_univ] using
          Filter.EventuallyEq.curveVelocityLiftWithin_eq (I := I) (γ := fun r ↦ F r s) (δ := η)
            (s := univ) (t := ε) (by rw [nhdsWithin_univ]; exact hε) hε.self_of_nhds :
        ∀ᶠ ε in 𝓝 (0 : ℝ), TotalSpace.mk' E (F ε s) (curveVelocity I (fun r ↦ F r s) ε) =
          TotalSpace.mk' E (η ε) (curveVelocity I η ε))
      have htot := totalSpace_alongCurveWithin_eq_of_eqOn (leviCivitaConnection I M)
        (V₁ := curveVelocity I (fun r ↦ F r s)) (V₂ := curveVelocity I η)
        (s := U₀) (fun ε hε ↦ hU₀_sub hε) h0U₀
      rw [alongCurveWithin_of_mem_nhds _ _ _ (hU₀_open.mem_nhds h0U₀),
        alongCurveWithin_of_mem_nhds _ _ _ (hU₀_open.mem_nhds h0U₀), ← acceleration_def,
        ← acceleration_def, acceleration_maximalGeodesic_eq_zero zero_mem_geodesicInterval] at htot
      have hcast := cast_tangentSpace_eq_of_mk_eq hFs0 hη0 htot
      rwa [cast_tangentSpace_zero, cast_tangentSpace_zero] at hcast
    have henergy_ev : (fun ε ↦ energy I (F ε) 0 s) =ᶠ[𝓝 (0 : ℝ)]
        fun ε ↦ (dist z (η ε)) ^ 2 / (2 * s) := by
      filter_upwards [(hη_geo.contMDiffOn.contMDiffAt
        (isOpen_geodesicInterval.mem_nhds zero_mem_geodesicInterval)).continuousAt.preimage_mem_nhds
        (Metric.isOpen_ball.mem_nhds (by rwa [hη0'] : η 0 ∈ Metric.ball z r))] with ε hε
      rw [show F ε = maximalGeodesic I M z (s⁻¹ • w_log ε) from funext fun τ ↦ by
            dsimp [F, w_log]; rw [← riemannianExp_smul, smul_smul, div_eq_mul_inv],
        energy_maximalGeodesic zero_mem_geodesicInterval (by
          rw [geodesicInterval_eq_preimage_expDomain,
            Set.univ_subset_iff.mp (hExpNorm z).subset_expDomain]
          exact Set.mem_univ s),
        sub_zero, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs_pos,
        norm_riemannianLog_eq_dist hBall hε]
      dsimp [η, s]
      field_simp [hs_pos.ne']
    have hhess_sq : hessian I (fun q ↦ (dist z q) ^ 2 / (2 * s)) x X X =
        hessian I (dist z) x X X := by
      rw [show (fun q ↦ (dist z q) ^ 2 / (2 * s)) = fun q ↦ (2 * s)⁻¹ * (dist z q) ^ 2 from
        funext fun _ ↦ div_eq_inv_mul _ _, hessian_const_mul (hdist_c2.pow 2),
        hessian_sq hdist_c2 X X, ← inner_mgradient, hX_orth, mul_zero, zero_add, inv_mul_eq_div]
      change 2 * s * hessian I (dist z) x X X / (2 * s) = hessian I (dist z) x X X
      exact mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero hs_pos.ne')
    have hd_eta : HasDerivAt (deriv (fun ε ↦ (dist z (η ε)) ^ 2 / (2 * s)))
        (hessian I (dist z) x X X) 0 := by
      have hd0 := hasDerivAt_deriv_comp_geodesicOn_eq_hessian ((hdist_c2.pow 2).div_const (2 * s))
        (isOpen_geodesicInterval.mem_nhds zero_mem_geodesicInterval) hη_geo hη0
      simpa only [Function.comp_def, η, hη_vel0, hhess_sq] using hd0
    exact hd_eta.unique ((hasDerivAt_deriv_energy_of_transverse_acceleration_eq_zero
      (fun t _ ↦ (hF_smooth t).of_le (by simp))
      (by rw [uIoo_of_le hs_pos.le, hF0_eq]
          exact hγ_geo_base.mono isOpen_Ioo.uniqueDiffOn (subset_univ _))
      (by rw [show (fun ε ↦ F ε 0) = fun _ ↦ z from funext fun ε ↦ by simp [F], acceleration_def,
            show curveVelocity I (fun _ : ℝ ↦ z) = fun _ ↦
              (0 : TangentSpace I z) from funext fun _ ↦ curveVelocity_const (I := I) z]
          exact alongCurve_zero _ _ _) hacc_right).congr_of_eventuallyEq
      (henergy_ev.symm.eventuallyEq_nhds.mono fun _ h ↦ h.deriv_eq))
  exact transport_jacobi_along_eq hF0_eq J hJ_jacobi hJ0 hFs0 hJs hhess_idx

private lemma indexForm_le_psiMajorant
    (hExpNorm : ∀ p : M, IsNormalDomain I M p Set.univ) {κ : ℝ} (hκ : 0 ≤ κ)
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      -κ ≤ (leviCivitaConnection I M).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection I) x u v ∧
        (leviCivitaConnection I M).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    {z x : M} (hnez : x ≠ z) {X : TangentSpace I x}
    (hX_orth : inner ℝ (mgradient I (dist z) x) X = 0) :
    hessian I (dist z) x X X ≤ (psiMajorant (Real.sqrt κ * dist z x) / dist z x) * ‖X‖ ^ 2 := by
  let s : ℝ := dist z x
  have hs_pos : 0 < s := dist_pos.mpr hnez.symm
  let r : ℝ := s + 1
  have hr : 0 < r := by positivity
  have hBall := (hExpNorm z).ball (Set.subset_univ _) hr
  have hx_ball : x ∈ Metric.ball z r := by
    rw [Metric.mem_ball, dist_comm]; dsimp [r, s]; linarith
  let w₀ : TangentSpace I z := riemannianLog I M z (Metric.ball 0 r) x
  have hw₀_norm := norm_riemannianLog_eq_dist hBall hx_ball
  let u : TangentSpace I z := ‖w₀‖⁻¹ • w₀
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, hw₀_norm, inv_mul_cancel₀ hs_pos.ne']
  let γ : ℝ → M := fun t ↦ riemannianExp I M z (t • u)
  obtain ⟨hγ_geo, hγ_vel_base, _⟩ := maximalGeodesic_smul_props hExpNorm z u
  have hγ_vel (t : ℝ) : ‖curveVelocity I γ t‖ = 1 := (hγ_vel_base t).trans hu_norm
  obtain ⟨hγs, J, hJ_jacobi, hJ0, hJs, hhess_idx⟩ :=
    hessian_dist_orth_eq_indexForm hExpNorm hnez hX_orth
  have hγs' : γ s = x := hγs
  have hγ_Icc : IsGeodesicCurveOn I γ (Icc 0 s) :=
    hγ_geo.mono (uniqueDiffOn_Icc hs_pos) (subset_univ _)
  let lc := leviCivitaConnection I M
  let Tw : ∀ t, TangentSpace I (γ t) := curveVelocityWithin I γ (Icc 0 s)
  let τ_par := geodesicParallelTransport hγ_Icc hs_pos.le
  let P : ∀ t, TangentSpace I (γ t) :=
    geodesicParallelSection hγ_Icc hs_pos.le (τ_par.symm (hγs'.symm ▸ X))
  have hP_smooth := contMDiffOn_geodesicParallelSection hγ_Icc hs_pos.le
    (τ_par.symm (hγs'.symm ▸ X))
  have hPs : P s = hγs'.symm ▸ X := by
    dsimp [P, τ_par]
    rw [← geodesicParallelTransport_apply, LinearIsometryEquiv.apply_symm_apply]
  have hP_norm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) s) : ‖P t‖ = ‖X‖ := by
    rw [norm_geodesicParallelSection hγ_Icc hs_pos.le _ ht, LinearIsometryEquiv.norm_map]
    exact cast_tangentSpace_norm hγs' X
  have hvel_Icc (t : ℝ) (ht : t ∈ Icc (0 : ℝ) s) : Tw t = curveVelocity I γ t := by
    dsimp [Tw]
    rw [curveVelocityWithin_subset (subset_univ _) (uniqueDiffOn_Icc hs_pos t ht)
      ((hγ_geo.contMDiffOn.contMDiffAt (isOpen_univ.mem_nhds (mem_univ t))).mdifferentiableAt
        two_ne_zero).mdifferentiableWithinAt, curveVelocityWithin_univ]
  have hP_orth (t : ℝ) (ht : t ∈ Icc (0 : ℝ) s) : inner ℝ (P t) (curveVelocity I γ t) = 0 := by
    have hT_c0 := hγ_Icc.contMDiffOn_curveVelocityLiftWithin_infty.congr
      fun r _ ↦ (curveVelocityLiftWithin_apply γ (Icc 0 s) r).symm
    have hvel_par_sec (r : ℝ) (hr' : r ∈ Icc (0 : ℝ) s) :
        Tw r = geodesicParallelSection hγ_Icc hs_pos.le (Tw 0) r :=
      eq_geodesicParallelSection_of_alongCurveWithin_eq_zero hγ_Icc hs_pos.le
        (fun u hu ↦ differentiableWithinAt_sectionCoord γ Tw
          ((hT_c0 u hu).mdifferentiableWithinAt (by simp))
          (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _))
        (fun τ hτ ↦ by rw [← accelerationWithin_def]; exact hγ_Icc.accelerationWithin_eq_zero τ hτ)
        rfl hr'
    have hconst : inner ℝ (P t) (curveVelocity I γ t) = inner ℝ (P s) (curveVelocity I γ s) := by
      rw [← hvel_Icc t ht, ← hvel_Icc s (right_mem_Icc.mpr hs_pos.le),
        hvel_par_sec t ht, hvel_par_sec s (right_mem_Icc.mpr hs_pos.le)]
      dsimp [P]
      rw [inner_geodesicParallelSection hγ_Icc hs_pos.le _ _ ht,
        inner_geodesicParallelSection hγ_Icc hs_pos.le _ _ (right_mem_Icc.mpr hs_pos.le)]
    rw [hconst, ← mgradient_dist_eq_curveVelocity hBall hu_norm hs_pos (by dsimp [r]; linarith),
      hPs, cast_tangentSpace_inner hγs' X, real_inner_comm,
      cast_section_apply hγs' (mgradient I (dist z)), hX_orth]
  let φ : ℝ → ℝ := if κ = 0 then fun t ↦ t / s else
    fun t ↦ Real.sinh (Real.sqrt κ * t) / Real.sinh (Real.sqrt κ * s)
  obtain ⟨hφ_smooth, hφ0, hφs, hφ_int⟩ : ContDiff ℝ ∞ φ ∧ φ 0 = 0 ∧ φ s = 1 ∧
      (∫ t in (0 : ℝ)..s, (deriv φ t ^ 2 + κ * φ t ^ 2)) = psiMajorant (Real.sqrt κ * s) / s :=
    radialComparisonEnergy_props hκ hs_pos
  let V : ∀ t, TangentSpace I (γ t) := fun t ↦ φ t • P t
  let W : ∀ t, TangentSpace I (γ t) := fun t ↦ V t - J t
  have hV_c1 : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1 (fun t ↦ TotalSpace.mk' E (γ t) (V t)) (Icc 0 s) :=
    (((contMDiff_iff_contDiff.mpr hφ_smooth).contMDiffOn).smul_totalSpace hP_smooth).of_le (by simp)
  have hW_c1 := hV_c1.sub_sectionAlong (hJ_jacobi.contMDiffOn.of_le (by norm_num))
  have hidx_JJ_le_VV : geodesicIndexForm I γ J J 0 s ≤ geodesicIndexForm I γ V V 0 s := by
    have hV_c1' : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1
        (fun t ↦ TotalSpace.mk' E (γ t) (J t + W t)) (uIcc 0 s) := by
      rw [uIcc_of_le hs_pos.le]
      exact (hJ_jacobi.contMDiffOn.of_le (by norm_num)).add_sectionAlong hW_c1
    have hW_c1' : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1 (fun t ↦ TotalSpace.mk' E (γ t) (W t))
        (uIcc 0 s) := by
      rwa [uIcc_of_le hs_pos.le]
    have hJ_c1' : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1 (fun t ↦ TotalSpace.mk' E (γ t) (J t))
        (uIcc 0 s) := by
      rw [uIcc_of_le hs_pos.le]
      exact hJ_jacobi.contMDiffOn.of_le (by norm_num)
    have hV_split := geodesicIndexForm_congr (I := I) (γ := γ) (a := 0) (b := s)
      (V₁ := V) (V₂ := fun t ↦ J t + W t) (W₁ := V) (W₂ := fun t ↦ J t + W t)
      (fun _ _ ↦ by dsimp [W]; abel) (fun _ _ ↦ by dsimp [W]; abel)
    rw [hV_split, geodesicIndexForm_add_left hJ_c1' hW_c1' hV_c1', geodesicIndexForm_add_right
      hJ_c1' hJ_c1' hW_c1', geodesicIndexForm_add_right hW_c1' hJ_c1' hW_c1',
      hJ_jacobi.geodesicIndexForm_eq_zero_of_eq_zero hs_pos.le hW_c1
        (by dsimp only [W, V]; rw [hφ0, zero_smul ℝ (P 0), hJ0, sub_zero])
        (by dsimp only [W, V]; rw [hφs, one_smul ℝ (P s), hPs, hJs, sub_self]),
      geodesicIndexForm_comm γ W J 0 s, hJ_jacobi.geodesicIndexForm_eq_zero_of_eq_zero hs_pos.le
        hW_c1
        (by dsimp only [W, V]; rw [hφ0, zero_smul ℝ (P 0), hJ0, sub_zero])
        (by dsimp only [W, V]; rw [hφs, one_smul ℝ (P s), hPs, hJs, sub_self])]
    have hWW_nonneg : 0 ≤ geodesicIndexForm I γ W W 0 s := by
      rw [geodesicIndexForm_def, uIcc_of_le hs_pos.le]
      refine intervalIntegral.integral_nonneg hs_pos.le fun t _ ↦ ?_
      rw [sub_nonneg]
      by_cases hli : LinearIndependent ℝ ![W t, Tw t]
      · have hsec := (hK (γ t) (W t) (Tw t) hli).2
        rw [sectionalCurvature_apply, Matrix.real_det_gram_fin_two,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hsec
        have hT_pos := norm_pos_iff.mpr fun h0 ↦ hli.ne_zero (1 : Fin 2) (by simpa using h0)
        have hgram : 0 < ‖W t‖ ^ 2 * ‖Tw t‖ ^ 2 - inner ℝ (W t) (Tw t) ^ 2 := by
          have hne_eq : |inner ℝ (W t) (Tw t)| ≠ ‖W t‖ * ‖Tw t‖ := by
            intro heq
            let lam : ℝ := inner ℝ (W t) (Tw t) / ‖Tw t‖ ^ 2
            have hsq_eq : inner ℝ (W t) (Tw t) ^ 2 = ‖W t‖ ^ 2 * ‖Tw t‖ ^ 2 := by
              rw [← sq_abs, heq]; ring
            have hcomb : W t - lam • Tw t = 0 := by
              rw [← norm_eq_zero, ← sq_eq_zero_iff, norm_sub_sq_real, norm_smul,
                Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]
              dsimp [lam]; field_simp [hT_pos.ne']; linarith
            exact one_ne_zero (Fintype.linearIndependent_iff.mp hli ![1, -lam] (by
              simpa [Fin.sum_univ_two, neg_smul, sub_eq_add_neg] using hcomb) 0)
          have hlt := lt_of_le_of_ne (abs_real_inner_le_norm (W t) (Tw t)) hne_eq
          nlinarith [sq_abs (inner ℝ (W t) (Tw t)), abs_nonneg (inner ℝ (W t) (Tw t)),
            norm_nonneg (W t), norm_nonneg (Tw t)]
        exact ((div_nonpos_iff.mp hsec).elim (fun h ↦ by linarith [h.1, h.2]) (fun h ↦ h.1)).trans
          real_inner_self_nonneg
      · rw [Fintype.linearIndependent_iff] at hli
        push Not at hli
        obtain ⟨c, hc, hne⟩ := hli
        have hc' : c 0 • W t + c 1 • Tw t = 0 := by simpa [Fin.sum_univ_two] using hc
        have hzero : lc.curvatureTensor (γ t) (W t) (Tw t) (Tw t) = 0 := by
          by_cases hc0 : c 0 = 0
          · have hc1 : c 1 ≠ 0 := by rcases hne with ⟨i, hi⟩; fin_cases i <;> simp_all
            rw [hc0, zero_smul, zero_add] at hc'
            simp [(smul_eq_zero.mp hc').resolve_left hc1]
          · rw [show W t = (-(c 0)⁻¹ * c 1) • Tw t by
                calc W t = (c 0)⁻¹ • (c 0 • W t) := (inv_smul_smul₀ hc0 _).symm
                  _ = (c 0)⁻¹ • (-(c 1 • Tw t)) := by rw [eq_neg_of_add_eq_zero_left hc']
                  _ = (-(c 0)⁻¹ * c 1) • Tw t := by rw [smul_neg, ← mul_smul, neg_mul, neg_smul],
              map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
              curvatureTensor_self, LinearMap.zero_apply, smul_zero]
        rw [hzero, inner_zero_left]
        exact real_inner_self_nonneg
    linarith only [hV_split, hWW_nonneg]
  rw [hhess_idx]
  refine hidx_JJ_le_VV.trans ?_
  rw [geodesicIndexForm_def, uIcc_of_le hs_pos.le]
  let DV : ∀ t, TangentSpace I (γ t) := alongCurveWithin lc γ V (Icc 0 s)
  have hpoint : ∀ t ∈ Icc (0 : ℝ) s,
      inner ℝ (DV t) (DV t) - inner ℝ (lc.curvatureTensor (γ t) (V t) (Tw t) (Tw t)) (V t) ≤
        (deriv φ t ^ 2 + κ * φ t ^ 2) * ‖X‖ ^ 2 := by
    intro t ht
    have hφ_diff := (hφ_smooth.differentiable (by simp)) t
    have hDV : DV t = deriv φ t • P t := by
      dsimp [DV]
      rw [alongCurveWithin_smul lc γ P φ (Icc 0 s)
          hφ_diff.differentiableWithinAt (differentiableWithinAt_sectionCoord γ P
            ((hP_smooth t ht).mdifferentiableWithinAt (by simp))
            (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)),
        alongCurveWithin_geodesicParallelSection hγ_Icc hs_pos.le _ ht, smul_zero, add_zero,
        hφ_diff.hasDerivAt.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Icc hs_pos) t ht)]
    have hterm1 : inner ℝ (DV t) (DV t) = deriv φ t ^ 2 * ‖X‖ ^ 2 := by
      rw [hDV, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
        hP_norm t ht]
      ring
    have hterm2 : -inner ℝ (lc.curvatureTensor (γ t) (V t) (Tw t) (Tw t)) (V t) ≤
        κ * φ t ^ 2 * ‖X‖ ^ 2 := by
      by_cases hφX : φ t = 0 ∨ X = 0
      · rcases hφX with hφ0' | hX0
        · simp [V, hφ0']
        · simp [V, norm_eq_zero.mp (by rw [hP_norm t ht, hX0, norm_zero]), hX0]
      · push Not at hφX
        obtain ⟨hφne, hXne⟩ := hφX
        have hT_norm : ‖Tw t‖ = 1 := (congrArg norm (hvel_Icc t ht)).trans (hγ_vel t)
        have hVT_orth : inner ℝ (V t) (Tw t) = 0 := by
          dsimp [V]; rw [real_inner_smul_left, hvel_Icc t ht, hP_orth t ht, mul_zero]
        have hV_norm : ‖V t‖ = |φ t| * ‖X‖ := by
          dsimp [V]; rw [norm_smul, Real.norm_eq_abs, hP_norm t ht]
        have hsec := (hK (γ t) (V t) (Tw t) (linearIndependent_two_of_inner_eq_zero
          (norm_ne_zero_iff.mp (hV_norm.trans_ne (mul_ne_zero (abs_ne_zero.mpr hφne)
            (norm_ne_zero_iff.mpr hXne))))
          (norm_ne_zero_iff.mp (hT_norm.trans_ne one_ne_zero)) hVT_orth)).1
        rw [sectionalCurvature_apply, Matrix.real_det_gram_fin_two, hVT_orth,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hT_norm, hV_norm,
          show (|φ t| * ‖X‖) ^ 2 * 1 ^ 2 - 0 ^ 2 = φ t ^ 2 * ‖X‖ ^ 2 by rw [mul_pow, sq_abs]; ring,
          le_div_iff₀ (by positivity)] at hsec
        linarith only [hsec]
    rw [hterm1]
    linarith only [hterm2]
  have hcont_lhs : ContinuousOn (fun t ↦
      inner ℝ (DV t) (DV t) - inner ℝ (lc.curvatureTensor (γ t) (V t) (Tw t) (Tw t)) (V t))
      (Icc 0 s) := by
    have hDV_c0 := contMDiffOn_zero_alongCurveWithin_leviCivitaConnection (uniqueDiffOn_Icc
        hs_pos) hV_c1
    have hR_c0 := contMDiffOn_curvatureTensor_sectionAlong lc (hV_c1.of_le zero_le_one)
      ((hγ_Icc.contMDiffOn_curveVelocityLiftWithin_infty.of_le (m := 0) (by simp)).congr
        fun t _ ↦ (curveVelocityLiftWithin_apply γ (Icc 0 s) t).symm)
      ((hγ_Icc.contMDiffOn_curveVelocityLiftWithin_infty.of_le (m := 0) (by simp)).congr
        fun t _ ↦ (curveVelocityLiftWithin_apply γ (Icc 0 s) t).symm)
    exact (continuousOn_inner_sectionAlong hDV_c0.continuousOn hDV_c0.continuousOn).sub
      (continuousOn_inner_sectionAlong hR_c0.continuousOn (hV_c1.of_le zero_le_one).continuousOn)
  calc (∫ t in (0 : ℝ)..s,
        (inner ℝ (DV t) (DV t) - inner ℝ (lc.curvatureTensor (γ t) (V t) (Tw t) (Tw t)) (V t)))
      ≤ ∫ t in (0 : ℝ)..s, (deriv φ t ^ 2 + κ * φ t ^ 2) * ‖X‖ ^ 2 :=
        intervalIntegral.integral_mono_on hs_pos.le (hcont_lhs.intervalIntegrable_of_Icc hs_pos.le)
          ((((hφ_smooth.continuous_deriv (by simp)).pow 2).add
            (continuous_const.mul (hφ_smooth.continuous.pow 2)) |>.mul
            continuous_const).continuousOn.intervalIntegrable_of_Icc hs_pos.le) hpoint
    _ = (∫ t in (0 : ℝ)..s, (deriv φ t ^ 2 + κ * φ t ^ 2)) * ‖X‖ ^ 2 :=
        intervalIntegral.integral_mul_const _ _
    _ = (psiMajorant (Real.sqrt κ * s) / s) * ‖X‖ ^ 2 := by rw [hφ_int]

/-- **Lemma 2.** Squared-distance Hessian comparison on a
finite-dimensional Hadamard manifold with sectional curvature bounds
$-\kappa \le \mathrm{sec} \le 0$ ($0 \le \kappa$). -/
theorem squaredDistanceHessianComparison
    (hExpNorm : ∀ p : M, IsNormalDomain I M p Set.univ) {κ : ℝ} (hκ : 0 ≤ κ)
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      -κ ≤ (leviCivitaConnection I M).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection I) x u v ∧
        (leviCivitaConnection I M).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0) (z : M) :
    let h : M → ℝ := fun x ↦ (1 / 2 : ℝ) * dist z x ^ 2
    ContMDiff I 𝓘(ℝ) ∞ h ∧
      (∀ (x : M) (v : TangentSpace I x), ‖v‖ ^ 2 ≤ hessian I h x v v) ∧
      (∀ {x : M} {R : ℝ}, dist z x ≤ R → ∀ v : TangentSpace I x,
        hessian I h x v v ≤ psiMajorant (Real.sqrt κ * R) * ‖v‖ ^ 2) := by
  intro h
  let rad := radialPotentialOnNormalBall I M 0
  have hBall (p : M) {r : ℝ} (hr : 0 < r) := (hExpNorm p).ball (Set.subset_univ _) hr
  have hPotEq (p : M) {r : ℝ} (hr : 0 < r) :
      EqOn (fun q ↦ (1 / 2 : ℝ) * dist p q ^ 2) (fun q ↦ (1 / 2 : ℝ) * rad p r q)
        (Metric.ball p r) := fun q hq ↦ by
    dsimp only [rad]
    rw [radialPotentialOnNormalBall_eq_radialDistancePotential (hBall p hr) hq,
      TauCeti.radialDistancePotential_zero_left]
  have hSmooth : ContMDiff I 𝓘(ℝ) ∞ h := fun x ↦ by
    set r : ℝ := dist z x + 1
    have hr : 0 < r := by positivity
    have hx : x ∈ Metric.ball z r := by
      rw [Metric.mem_ball, dist_comm]; dsimp [r]; linarith
    exact (((contMDiffAt_const (c := (1 / 2 : ℝ))).mul
      ((contMDiffOn_radialPotentialOnNormalBall (hBall z hr)).contMDiffAt
        (Metric.isOpen_ball.mem_nhds hx)))).congr_of_eventuallyEq
      (by filter_upwards [Metric.isOpen_ball.mem_nhds hx] with q hq; exact hPotEq z hr hq)
  have hHessHalfEq (p : M) {r : ℝ} (hr : 0 < r) {x : M} (hx : x ∈ Metric.ball p r)
      (v : TangentSpace I x) :
      hessian I (fun q ↦ (1 / 2 : ℝ) * dist p q ^ 2) x v v =
        (1 / 2 : ℝ) * hessian I (rad p r) x v v := by
    have hev : (fun q ↦ (1 / 2 : ℝ) * dist p q ^ 2) =ᶠ[𝓝 x] fun q ↦ (1 / 2 : ℝ) * rad p r q := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx] with q hq
      exact hPotEq p hr hq
    have hpot_c2 : ContMDiffAt I 𝓘(ℝ) 2 (rad p r) x :=
      ((contMDiffOn_radialPotentialOnNormalBall (hBall p hr)).contMDiffAt
        (Metric.isOpen_ball.mem_nhds hx)).of_le (by simp)
    rw [hessian_eq_of_eventuallyEq
      (((contMDiffAt_const (c := (1 / 2 : ℝ))).mul hpot_c2).congr_of_eventuallyEq hev)
      ((contMDiffAt_const (c := (1 / 2 : ℝ))).mul hpot_c2) hev v v]
    change hessian I (fun q ↦ (1 / 2 : ℝ) * rad p r q) x v v = _
    rw [hessian_const_mul hpot_c2]
  refine ⟨hSmooth, fun x v ↦ ?_, fun {x R} hxR v ↦ ?_⟩
  · set r : ℝ := dist z x + 1
    have hr : 0 < r := by positivity
    have hx : x ∈ Metric.ball z r := by
      rw [Metric.mem_ball, dist_comm]; dsimp [r]; linarith
    change hessian I (fun q ↦ (1 / 2 : ℝ) * dist z q ^ 2) x v v ≥ _
    rw [hHessHalfEq z hr hx v]
    have hcomp := hessian_radialPotentialOnNormalBall_ge (hBall z hr)
      (TauCeti.InRadialComparisonDomain.of_nonpos le_rfl hr)
      (fun u _ t _ w hli ↦ (hK _ w _ hli).2) hx v
    rw [TauCeti.radialDistancePotentialSecondDeriv_zero_left] at hcomp
    linarith only [hcomp]
  · rcases eq_or_ne x z with rfl | hnez
    · have hself := hessian_radialPotentialOnNormalBall_self (b := 0) (hBall x zero_lt_one) v
      rw [TauCeti.radialDistancePotentialSecondDeriv_zero_right, ite_eq_left_iff.mpr (by simp)]
        at hself
      have hhz : hessian I h x v v = ‖v‖ ^ 2 := by
        change hessian I (fun q ↦ (1 / 2 : ℝ) * dist x q ^ 2) x v v = ‖v‖ ^ 2
        rw [hHessHalfEq x zero_lt_one (Metric.mem_ball_self zero_lt_one) v, hself]
        ring
      rw [hhz]
      exact le_mul_of_one_le_left (sq_nonneg _) (one_le_psiMajorant _)
    · set s : ℝ := dist z x
      have hs_pos := dist_pos.mpr hnez.symm
      set r : ℝ := s + 1
      have hr : 0 < r := by positivity
      have hx_ball : x ∈ Metric.ball z r := by
        rw [Metric.mem_ball, dist_comm]; dsimp [r, s]; linarith
      have hdist_c2 : ContMDiffAt I 𝓘(ℝ) 2 (dist z) x :=
        (contMDiffAt_dist_of_mem_ball_ne (hBall z hr) hx_ball hnez).of_le (by simp)
      let g : TangentSpace I x := mgradient I (dist z) x
      have hg_norm := norm_mgradient_dist_eq_one (hBall z hr) hx_ball hnez
      let c : ℝ := inner ℝ g v
      let X : TangentSpace I x := v - c • g
      have hX_orth : inner ℝ g X = 0 := by
        dsimp [X, c]
        rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
          hg_norm, one_pow, mul_one, sub_self]
      have hX_norm_sq : ‖X‖ ^ 2 + c ^ 2 = ‖v‖ ^ 2 := by
        dsimp [X, c]
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hg_norm, mul_one,
          sq_abs, real_inner_smul_right, real_inner_comm g v]
        ring
      have hgX := hessian_dist_mgradient_eq_zero (hBall z hr) hx_ball hnez X
      have hXg := (hessian_symm x hdist_c2 X g).trans hgX
      have hgg := hessian_dist_mgradient_eq_zero (hBall z hr) hx_ball hnez g
      have hhess_vv : hessian I (dist z) x v v = hessian I (dist z) x X X := by
        conv_lhs => rw [show v = X + c • g by dsimp [X]; abel]
        rw [hessian_add_left, hessian_add_right, hessian_add_right,
          hessian_smul_left, hessian_smul_left, hessian_smul_right, hessian_smul_right,
          hgX, hXg, hgg]
        ring
      have hhess_h_eq : hessian I h x v v = c ^ 2 + s * hessian I (dist z) x X X := by
        change hessian I ((fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) ∘ dist z) x v v = _
        rw [hessian_comp (I := I) (h := fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) (f := dist z) (x := x)
          ((contDiffAt_id.pow 2).const_smul (1 / 2 : ℝ)) hdist_c2 v v,
          show mvfderiv I (dist z) x v = c from by rw [← inner_mgradient],
          show deriv (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) s = s by simp,
          show deriv (deriv (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2)) s = 1 by
            rw [show deriv (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) = fun t : ℝ ↦ t from
              funext fun t ↦ by simp, deriv_id''],
          hhess_vv]
        ring
      have hidx_le := indexForm_le_psiMajorant hExpNorm hκ hK hnez hX_orth
      have h1 : hessian I h x v v ≤
          c ^ 2 + s * ((psiMajorant (Real.sqrt κ * s) / s) * ‖X‖ ^ 2) := by
        rw [hhess_h_eq]
        nlinarith only [hs_pos, hidx_le]
      have h2 : s * ((psiMajorant (Real.sqrt κ * s) / s) * ‖X‖ ^ 2) =
          psiMajorant (Real.sqrt κ * s) * ‖X‖ ^ 2 := by
        rw [← mul_assoc, mul_div_cancel₀ _ hs_pos.ne']
      have h3 : c ^ 2 ≤ psiMajorant (Real.sqrt κ * s) * c ^ 2 :=
        le_mul_of_one_le_left (sq_nonneg c) (one_le_psiMajorant _)
      have h4 : psiMajorant (Real.sqrt κ * s) * (‖X‖ ^ 2 + c ^ 2) =
          psiMajorant (Real.sqrt κ * s) * ‖v‖ ^ 2 := by rw [hX_norm_sq]
      exact (by linarith : hessian I h x v v ≤ psiMajorant (Real.sqrt κ * s) * ‖v‖ ^ 2).trans
        (mul_le_mul_of_nonneg_right (strictMonoOn_psiMajorant.monotoneOn
          (mul_nonneg (Real.sqrt_nonneg κ) hs_pos.le)
          (mul_nonneg (Real.sqrt_nonneg κ) (hs_pos.le.trans hxR))
          (mul_le_mul_of_nonneg_left hxR (Real.sqrt_nonneg κ))) (sq_nonneg ‖v‖))

/-- On any finite-dimensional Hadamard manifold, the half-squared distance function
$x \mapsto \frac{1}{2} d(z, x)^2$ is $1$-strongly geodesically convex along every constant-speed
geodesic $t \mapsto \mathrm{Exp}_x(t w)$ (in the sense that $t \mapsto \frac{1}{2}
d(z, \mathrm{Exp}_x(t w))^2$ is $\|w\|^2$-strongly convex on every $[a, b]$). -/
theorem strongConvexOn_half_dist_sq
    (hExpNorm : ∀ p : M, IsNormalDomain I M p Set.univ) {κ : ℝ} (hκ : 0 ≤ κ)
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      -κ ≤ (leviCivitaConnection I M).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection I) x u v ∧
        (leviCivitaConnection I M).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (z x : M) (w : TangentSpace I x) (a b : ℝ) :
    StrongConvexOn (Icc a b) (‖w‖ ^ 2)
      (fun t : ℝ ↦ (1 / 2 : ℝ) * dist z (riemannianExp I M x (t • w)) ^ 2) := by
  obtain ⟨hSmooth, hLower, _⟩ := squaredDistanceHessianComparison hExpNorm hκ hK z
  let h : M → ℝ := fun q ↦ (1 / 2 : ℝ) * dist z q ^ 2
  let γ : ℝ → M := fun t ↦ riemannianExp I M x (t • w)
  obtain ⟨hγ_geo, hγ_vel, _⟩ := maximalGeodesic_smul_props hExpNorm x w
  have hSmooth2 : ContMDiff I 𝓘(ℝ) 2 h := hSmooth.of_le (by simp)
  refine strongConvexOn_Icc_of_deriv2_ge
    (contDiff_two_comp_geodesic hSmooth2 hγ_geo) fun t _ ↦ ?_
  have hd2 := hasDerivAt_deriv_comp_riemannianExp_smul hExpNorm hSmooth2 x w t
  change deriv (deriv (h ∘ γ)) t ≥ _
  rw [hd2.deriv, ← hγ_vel t]
  exact hLower _ _

end HadamardComparison

end SquaredDistanceComparison

end Papers.arxiv_2607_06723
