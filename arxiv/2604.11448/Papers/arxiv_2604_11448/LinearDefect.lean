module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vicente Vergara, "$p$-variational capacity
   of interior condensers and geometric reduction by a fixed phase", arXiv:2604.11448v1,
   https://arxiv.org/abs/2604.11448v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2604_11448/README.md.
-/

public import Papers.arxiv_2604_11448.Defs

import Mathlib.Analysis.Calculus.Rademacher
import Papers.arxiv_2604_11448.FiberedGradient
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

/-!
# Linear Tangential Defect and Obstruction to Fibered Exactness

Formalization of the linear ($p = 2$) variational defect identity, tangential gradient lower bound,
and sufficient criteria for non-exactness and exactness of fibered reduction.

## Main declarations

- `norm_phaseUnitNormal`, `inner_normalGradPart_tangentialGradPart`,
  `norm_sq_eq_normal_add_tangential`, `norm_sub_sq_eq_normal_add_tangential`: pointwise
  Hilbert-space orthogonal decomposition of vector fields into normal and tangential parts
  relative to the level fibers of $\theta$ on
  $R_\theta = \{x \in \Omega : \nabla\theta(x) \neq 0\}$.
- `ae_gradient_eq_smul_of_lipschitz_comp`: almost-everywhere collinearity of
  $\nabla(v \circ \theta)$ with $\nabla\theta$ on $R_\theta$ for Lipschitz profiles $v$ and
  Lipschitz phases $\theta$.
- `inner_gradient_minimizer_eq_zero`, `dirichletEnergy_sub_minimizer_eq`: Euler--Lagrange
  orthogonality and quadratic defect identity for Dirichlet energy minimizers in
  $\mathcal{K}_{E,F}(\Omega)$.
- `linear_fibered_defect_eq`, `linear_fibered_defect_ge_tangential`: exact defect identity and
  tangential lower bound $\int_\Omega |\nabla u_f|^2 - \mathrm{Cap}_{2,\Omega}(E,F) \ge
  \int_{R_\theta} |\nabla_\Sigma u_*|^2$.
- `fiberedGap_ge_tangential`, `relativeCapacity_lt_sInf_fiberedKernelClass`,
  `fibered_exactness_of_minimizer_mem`, `fiberedGap_eq_zero_of_minimizer_mem`: tangential lower
  bound on $\mathrm{Gap}_\theta(E,F)$, strict gap criterion when
  $\int_{R_\theta} |\nabla_\Sigma u_*|^2 > 0$, and exactness when $u_* \in
  \mathcal{A}_{E,F}^{\mathrm{fib}}(\Omega;\theta)$.

## Source correspondence

- `50_ejemplos.tex` (Proposition 6.6, Corollary 6.7, Corollary 6.8, Remark 6.9).
-/

public section

namespace Papers.arxiv_2604_11448

open scoped ENNReal NNReal Topology
open MeasureTheory Set Filter TopologicalSpace TauCeti

section OrthogonalDecomposition

variable {n : ℕ}

/-- On the regular phase set $R_\theta = \{x \in \Omega : \nabla\theta(x) \neq 0\}$, the unit
normal vector field $\nu_\theta(x) = \nabla\theta(x) / |\nabla\theta(x)|$ has Euclidean norm $1$.
-/
theorem norm_phaseUnitNormal {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ regularPhaseSet Ω θ) :
    ‖phaseUnitNormal θ x‖ = 1 := by
  have hgrad : _root_.gradient θ x ≠ 0 := (mem_regularPhaseSet_iff.mp hx).2
  have hnorm : ‖_root_.gradient θ x‖ ≠ 0 := norm_ne_zero_iff.mpr hgrad
  rw [phaseUnitNormal_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ hnorm]

/-- On $R_\theta$, the unit normal $\nu_\theta(x)$ satisfies
$\langle \nu_\theta(x), \nu_\theta(x) \rangle = 1$. -/
theorem inner_phaseUnitNormal_self {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ regularPhaseSet Ω θ) :
    inner ℝ (phaseUnitNormal θ x) (phaseUnitNormal θ x) = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_phaseUnitNormal hx, one_pow]

/-- On $R_\theta$, the normal part $\nabla_\perp g(x)$ and the tangential part
$\nabla_\Sigma g(x) = g(x) - \nabla_\perp g(x)$ are orthogonal. -/
theorem inner_normalGradPart_tangentialGradPart {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {θ : EuclideanSpace ℝ (Fin n) → ℝ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ regularPhaseSet Ω θ) :
    inner ℝ (normalGradPart θ g x) (tangentialGradPart θ g x) = 0 := by
  rw [normalGradPart_def, tangentialGradPart_def, normalGradPart_def,
    inner_smul_left, inner_sub_right, inner_smul_right,
    inner_phaseUnitNormal_self hx, real_inner_comm]
  simp

/-- Pointwise Pythagorean identity $|g(x)|^2 = |\nabla_\perp g(x)|^2 + |\nabla_\Sigma g(x)|^2$ on
$R_\theta$. -/
theorem norm_sq_eq_normal_add_tangential {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {θ : EuclideanSpace ℝ (Fin n) → ℝ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ regularPhaseSet Ω θ) :
    ‖g x‖ ^ 2 = ‖normalGradPart θ g x‖ ^ 2 + ‖tangentialGradPart θ g x‖ ^ 2 := by
  have hsum : g x = normalGradPart θ g x + tangentialGradPart θ g x := by
    rw [tangentialGradPart_def, add_sub_cancel]
  rw [hsum, norm_add_sq_real, inner_normalGradPart_tangentialGradPart g hx]
  ring

/-- If $g_f(x) = c\,\nabla\theta(x)$ is normal to the fibers of $\theta$ at $x \in R_\theta$, then
$|g_f(x) - g_*(x)|^2 = |g_f(x) - \nabla_\perp g_*(x)|^2 + |\nabla_\Sigma g_*(x)|^2$. -/
theorem norm_sub_sq_eq_normal_add_tangential {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {θ : EuclideanSpace ℝ (Fin n) → ℝ}
    {g_f gStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {c : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ regularPhaseSet Ω θ)
    (hgf : g_f x = c • _root_.gradient θ x) :
    ‖g_f x - gStar x‖ ^ 2 =
      ‖g_f x - normalGradPart θ gStar x‖ ^ 2 + ‖tangentialGradPart θ gStar x‖ ^ 2 := by
  have hgrad : _root_.gradient θ x ≠ 0 := (mem_regularPhaseSet_iff.mp hx).2
  have hnorm : ‖_root_.gradient θ x‖ ≠ 0 := norm_ne_zero_iff.mpr hgrad
  have horth_nu : inner ℝ (phaseUnitNormal θ x) (tangentialGradPart θ gStar x) = 0 := by
    rw [tangentialGradPart_def, normalGradPart_def, inner_sub_right, inner_smul_right,
      inner_phaseUnitNormal_self hx, real_inner_comm]
    simp
  have horth_grad : inner ℝ (_root_.gradient θ x) (tangentialGradPart θ gStar x) = 0 := by
    have h1 : ‖_root_.gradient θ x‖⁻¹ *
        inner ℝ (_root_.gradient θ x) (tangentialGradPart θ gStar x) = 0 := by
      simpa [phaseUnitNormal_def, inner_smul_left] using horth_nu
    exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero hnorm)
  have horth : inner ℝ (g_f x - normalGradPart θ gStar x) (tangentialGradPart θ gStar x) = 0 := by
    rw [inner_sub_left, hgf, inner_smul_left, horth_grad,
      inner_normalGradPart_tangentialGradPart gStar hx]
    simp
  have hdecomp : g_f x - gStar x =
      (g_f x - normalGradPart θ gStar x) - tangentialGradPart θ gStar x := by
    rw [tangentialGradPart_def]
    abel
  rw [hdecomp, norm_sub_sq_real, horth]
  ring

end OrthogonalDecomposition

section FiberedGradientNormal

variable {n : ℕ}

private theorem measurableSet_regularPhaseSet {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) :
    MeasurableSet (regularPhaseSet (Ω : Set _) θ) := by
  rw [regularPhaseSet_def]
  exact Ω.isOpen.measurableSet.inter
    ((TauCeti.measurable_gradient θ) (measurableSet_singleton 0).compl)

/-- If $v : \mathbb{R} \to \mathbb{R}$ and $\theta : \mathbb{R}^n \to \mathbb{R}$ are Lipschitz
and $u_f \in W^{1,2}(\Omega)$ agrees a.e. in $\Omega$ with $v \circ \theta$, then $\nabla u_f(x)$
is collinear with $\nabla\theta(x)$ almost everywhere on $R_\theta$. -/
theorem ae_gradient_eq_smul_of_lipschitz_comp {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} {v : ℝ → ℝ} {Kθ Kv : ℝ≥0}
    (hθ : LipschitzWith Kθ θ) (hv : LipschitzWith Kv v)
    {u_f : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2}
    (hu_f : (W1p.value u_f : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
      fun x => v (θ x)) :
    ∃ c : EuclideanSpace ℝ (Fin n) → ℝ,
      ∀ᵐ x ∂volume.restrict (regularPhaseSet (Ω : Set _) θ),
        W1p.gradient u_f x = c x • _root_.gradient θ x := by
  have hcomp : LipschitzWith (Kv * Kθ) (v ∘ θ) := hv.comp hθ
  have hw1 : HasWeakFDerivOn volume Ω (v ∘ θ) (fun x => innerSL ℝ (W1p.gradient u_f x)) :=
    (W1p.hasWeakFDerivOn u_f).congr_ae hu_f
  have hw2 : HasWeakFDerivOn volume Ω (v ∘ θ) (fderiv ℝ (v ∘ θ)) :=
    LocallyLipschitzOn.hasWeakFDerivOn_fderiv hcomp.locallyLipschitz.locallyLipschitzOn
  have hae_fd : (fun x => innerSL ℝ (W1p.gradient u_f x)) =ᵐ[volume.restrict (Ω : Set _)]
      fderiv ℝ (v ∘ θ) :=
    hw1.ae_eq hw2
  have hae_fd_R : (fun x => innerSL ℝ (W1p.gradient u_f x)) =ᵐ[
      volume.restrict (regularPhaseSet (Ω : Set _) θ)] fderiv ℝ (v ∘ θ) :=
    ae_restrict_of_ae_restrict_of_subset (fun _ hx => (mem_regularPhaseSet_iff.mp hx).1) hae_fd
  have hae_dθ : ∀ᵐ x ∂volume.restrict (regularPhaseSet (Ω : Set _) θ),
      DifferentiableAt ℝ θ x :=
    ae_restrict_of_ae hθ.ae_differentiableAt
  have hae_dc : ∀ᵐ x ∂volume.restrict (regularPhaseSet (Ω : Set _) θ),
      DifferentiableAt ℝ (v ∘ θ) x :=
    ae_restrict_of_ae hcomp.ae_differentiableAt
  refine ⟨fun x => fderiv ℝ (v ∘ θ) x (_root_.gradient θ x) / ‖_root_.gradient θ x‖ ^ 2, ?_⟩
  filter_upwards [ae_restrict_mem (measurableSet_regularPhaseSet θ), hae_fd_R, hae_dθ, hae_dc]
    with x hx hfd hdθ hdc
  have hgrad : _root_.gradient θ x ≠ 0 := (mem_regularPhaseSet_iff.mp hx).2
  have hnorm_sq : ‖_root_.gradient θ x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hgrad)
  have hker : ∀ h : EuclideanSpace ℝ (Fin n),
      inner ℝ (_root_.gradient θ x) h = 0 → fderiv ℝ (v ∘ θ) x h = 0 := by
    intro h hh
    have hline : HasDerivAt (fun t : ℝ => x + t • h) h 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add x
    have hθ_dir : HasDerivAt (fun t : ℝ => θ (x + t • h)) 0 0 := by
      have hfd0 : HasFDerivAt θ (fderiv ℝ θ x) (x + (0 : ℝ) • h) := by
        simpa using hdθ.hasFDerivAt
      have hcomp1 : HasDerivAt (fun t : ℝ => θ (x + t • h)) (fderiv ℝ θ x h) 0 :=
        hfd0.comp_hasDerivAt 0 hline
      have hfd_h : fderiv ℝ θ x h = 0 := by
        rw [HasFDerivAt.fderiv hdθ.hasGradientAt, InnerProductSpace.toDual_apply_apply,
          real_inner_comm] at *
        exact hh
      rwa [hfd_h] at hcomp1
    have hc_dir : HasDerivAt (fun t : ℝ => (v ∘ θ) (x + t • h)) (fderiv ℝ (v ∘ θ) x h) 0 := by
      have hfd0 : HasFDerivAt (v ∘ θ) (fderiv ℝ (v ∘ θ) x) (x + (0 : ℝ) • h) := by
        simpa using hdc.hasFDerivAt
      exact hfd0.comp_hasDerivAt 0 hline
    have hlim_θ : Tendsto (fun t : ℝ => |t|⁻¹ * ‖θ (x + t • h) - θ x‖) (𝓝[≠] 0) (𝓝 0) := by
      have h1 := (hasDerivAt_iff_tendsto_slope_zero.mp hθ_dir).norm
      simpa [slope_def_field, norm_smul, Real.norm_eq_abs, abs_inv] using h1
    have hlim_c : Tendsto (fun t : ℝ => |t|⁻¹ * ‖(v ∘ θ) (x + t • h) - (v ∘ θ) x‖)
        (𝓝[≠] 0) (𝓝 0) := by
      have hmul0 : Tendsto (fun t : ℝ => (Kv : ℝ) * (|t|⁻¹ * ‖θ (x + t • h) - θ x‖))
          (𝓝[≠] 0) (𝓝 0) := by
        simpa using hlim_θ.const_mul (Kv : ℝ)
      refine squeeze_zero_norm' ?_ hmul0
      filter_upwards [self_mem_nhdsWithin] with t _
      rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (abs_nonneg _)) (norm_nonneg _))]
      have hlip : ‖v (θ (x + t • h)) - v (θ x)‖ ≤ (Kv : ℝ) * ‖θ (x + t • h) - θ x‖ := by
        have hed := hv (θ (x + t • h)) (θ x)
        rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_mul NNReal.zero_le_coe] at hed
        have hdist := (ENNReal.ofReal_le_ofReal_iff
          (mul_nonneg NNReal.zero_le_coe dist_nonneg)).mp hed
        simpa [dist_eq_norm] using hdist
      calc
        |t|⁻¹ * ‖(v ∘ θ) (x + t • h) - (v ∘ θ) x‖
            ≤ |t|⁻¹ * ((Kv : ℝ) * ‖θ (x + t • h) - θ x‖) :=
          mul_le_mul_of_nonneg_left hlip (inv_nonneg.mpr (abs_nonneg _))
        _ = (Kv : ℝ) * (|t|⁻¹ * ‖θ (x + t • h) - θ x‖) := by ring
    have hlim_c2 : Tendsto (fun t : ℝ => |t|⁻¹ * ‖(v ∘ θ) (x + t • h) - (v ∘ θ) x‖)
        (𝓝[≠] 0) (𝓝 ‖fderiv ℝ (v ∘ θ) x h‖) := by
      have h1 := (hasDerivAt_iff_tendsto_slope_zero.mp hc_dir).norm
      simpa [slope_def_field, norm_smul, Real.norm_eq_abs, abs_inv] using h1
    have hnorm0 : ‖fderiv ℝ (v ∘ θ) x h‖ = 0 := tendsto_nhds_unique hlim_c2 hlim_c
    exact norm_eq_zero.mp hnorm0
  let g := _root_.gradient θ x
  let c₀ := fderiv ℝ (v ∘ θ) x g / ‖g‖ ^ 2
  have hinner_eq : ∀ y : EuclideanSpace ℝ (Fin n),
      inner ℝ (W1p.gradient u_f x) y = inner ℝ (c₀ • g) y := by
    intro y
    let α := inner ℝ y g / ‖g‖ ^ 2
    let h := y - α • g
    have hh_orth : inner ℝ g h = 0 := by
      dsimp [h, α]
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
        div_mul_cancel₀ _ hnorm_sq, real_inner_comm, sub_self]
    have hy_decomp : y = α • g + h := by
      dsimp [h]
      abel
    have hfd_y : inner ℝ (W1p.gradient u_f x) y = fderiv ℝ (v ∘ θ) x y := by
      simpa [innerSL_apply_apply] using DFunLike.congr_fun hfd y
    rw [hfd_y, hy_decomp, map_add, map_smul, hker h hh_orth, add_zero, smul_eq_mul,
      inner_smul_left, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
      hh_orth, add_zero]
    simp only [c₀, α, g, RCLike.conj_to_real]
    field_simp [norm_ne_zero_iff.mpr hgrad]
  have hdiff_zero : W1p.gradient u_f x - c₀ • g = 0 := by
    have hsq : ‖W1p.gradient u_f x - c₀ • g‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, sub_eq_zero]
      exact hinner_eq _
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  exact sub_eq_zero.mp hdiff_zero

end FiberedGradientNormal

section EulerLagrangeMinimizer

variable {n : ℕ}

private theorem sobolevCapacity_union_le {p : ℝ} (hp : 1 ≤ p)
    (A B : Set (EuclideanSpace ℝ (Fin n))) :
    sobolevCapacity p (A ∪ B) ≤ sobolevCapacity p A + sobolevCapacity p B := by
  by_cases hA : sobolevCapacity p A = ⊤
  · simp [hA]
  by_cases hB : sobolevCapacity p B = ⊤
  · simp [hB]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε2 : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 2) :=
    ENNReal.ofReal_pos.mpr (half_pos (NNReal.coe_pos.mpr hε))
  have hAlt : sobolevCapacity p A < sobolevCapacity p A + ENNReal.ofReal (ε / 2) :=
    ENNReal.lt_add_right hA hε2.ne'
  have hBlt : sobolevCapacity p B < sobolevCapacity p B + ENNReal.ofReal (ε / 2) :=
    ENNReal.lt_add_right hB hε2.ne'
  rw [sobolevCapacity_def, sInf_lt_iff] at hAlt hBlt
  rcases hAlt with ⟨c₁, ⟨_, w₁, V₁, hV₁, hAV₁, hw₁, rfl⟩, hc₁⟩
  rcases hBlt with ⟨c₂, ⟨_, w₂, V₂, hV₂, hBV₂, hw₂, rfl⟩, hc₂⟩
  have : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp
  generalize hw_eq : w₁ + W1p.posPart ENNReal.ofReal_ne_top (w₂ - w₁) = w
  have hval_ae : (W1p.value w : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume]
      fun x => max (W1p.value w₁ x) (W1p.value w₂ x) := by
    have hadd : (W1p.value w : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume]
        ⇑(W1p.value w₁) + ⇑(W1p.value (W1p.posPart ENNReal.ofReal_ne_top (w₂ - w₁))) := by
      rw [← hw_eq]
      simpa using W1p.value_add_ae w₁ (W1p.posPart ENNReal.ofReal_ne_top (w₂ - w₁))
    have hpos_ae : (W1p.value (W1p.posPart ENNReal.ofReal_ne_top (w₂ - w₁)) :
        EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] fun x => max (W1p.value (w₂ - w₁) x) 0 := by
      rw [W1p.value_posPart ENNReal.ofReal_ne_top (w₂ - w₁)]
      simpa using Lp.coeFn_posPart (W1p.value (w₂ - w₁))
    have hsub : (W1p.value (w₂ - w₁) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume]
        ⇑(W1p.value w₂) - ⇑(W1p.value w₁) := by
      simpa using W1p.value_sub_ae w₂ w₁
    filter_upwards [hadd, hpos_ae, hsub] with x hx1 hx2 hx3
    have hx1' : W1p.value w x = W1p.value w₁ x +
        W1p.value (W1p.posPart ENNReal.ofReal_ne_top (w₂ - w₁)) x := hx1
    have hx3' : W1p.value (w₂ - w₁) x = W1p.value w₂ x - W1p.value w₁ x := hx3
    rw [hx1', hx2, hx3']
    simp only [max_def]
    split_ifs <;> linarith
  have hgrad_ae : ∀ᵐ x ∂volume,
      ‖W1p.gradient w x‖ ^ p ≤ ‖W1p.gradient w₁ x‖ ^ p + ‖W1p.gradient w₂ x‖ ^ p := by
    have hadd : (W1p.gradient w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume]
        ⇑(W1p.gradient w₁) + ⇑(W1p.gradient (W1p.posPart ENNReal.ofReal_ne_top (w₂ - w₁))) := by
      rw [← hw_eq, W1p.gradient_add]
      simpa using Lp.coeFn_add (W1p.gradient w₁)
        (W1p.gradient (W1p.posPart ENNReal.ofReal_ne_top (w₂ - w₁)))
    have hpos : (W1p.gradient (W1p.posPart ENNReal.ofReal_ne_top (w₂ - w₁)) :
        EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume]
        {y | 0 < W1p.value (w₂ - w₁) y}.indicator (⇑(W1p.gradient (w₂ - w₁))) := by
      simpa using W1p.gradient_posPart_ae ENNReal.ofReal_ne_top (w₂ - w₁)
    have hsub : (W1p.gradient (w₂ - w₁) : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        =ᵐ[volume] ⇑(W1p.gradient w₂) - ⇑(W1p.gradient w₁) := by
      rw [W1p.gradient_sub]
      simpa using Lp.coeFn_sub (W1p.gradient w₂) (W1p.gradient w₁)
    filter_upwards [hadd, hpos, hsub] with x hx1 hx2 hx3
    have hx1' : W1p.gradient w x = W1p.gradient w₁ x +
        W1p.gradient (W1p.posPart ENNReal.ofReal_ne_top (w₂ - w₁)) x := hx1
    have hx2' : W1p.gradient (W1p.posPart ENNReal.ofReal_ne_top (w₂ - w₁)) x =
        {y | 0 < W1p.value (w₂ - w₁) y}.indicator (⇑(W1p.gradient (w₂ - w₁))) x := hx2
    have hx3' : W1p.gradient (w₂ - w₁) x = W1p.gradient w₂ x - W1p.gradient w₁ x := hx3
    rw [hx1', hx2']
    by_cases hgt : 0 < W1p.value (w₂ - w₁) x
    · have hmem : x ∈ {y | 0 < W1p.value (w₂ - w₁) y} := hgt
      rw [Set.indicator_of_mem hmem, hx3', add_sub_cancel]
      exact le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _)
    · have hnmem : x ∉ {y | 0 < W1p.value (w₂ - w₁) y} := hgt
      rw [Set.indicator_of_notMem hnmem, add_zero]
      exact le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _)
  have hwV : ∀ᵐ x ∂volume.restrict (V₁ ∪ V₂), 1 ≤ W1p.value w x := by
    rw [ae_restrict_union_iff]
    refine ⟨?_, ?_⟩
    · filter_upwards [hw₁, ae_restrict_of_ae hval_ae] with x hx1 hx2
      rw [hx2]
      exact le_max_of_le_left hx1
    · filter_upwards [hw₂, ae_restrict_of_ae hval_ae] with x hx1 hx2
      rw [hx2]
      exact le_max_of_le_right hx1
  have hle_sInf : sobolevCapacity p (A ∪ B) ≤
      ∫⁻ x, ENNReal.ofReal (|W1p.value w x| ^ p + ‖W1p.gradient w x‖ ^ p) := by
    rw [sobolevCapacity_def]
    exact sInf_le ⟨hp, w, V₁ ∪ V₂, hV₁.union hV₂, union_subset_union hAV₁ hBV₂, hwV, rfl⟩
  have henergy : ∫⁻ x, ENNReal.ofReal (|W1p.value w x| ^ p + ‖W1p.gradient w x‖ ^ p) ≤
      (∫⁻ x, ENNReal.ofReal (|W1p.value w₁ x| ^ p + ‖W1p.gradient w₁ x‖ ^ p)) +
      (∫⁻ x, ENNReal.ofReal (|W1p.value w₂ x| ^ p + ‖W1p.gradient w₂ x‖ ^ p)) := by
    rw [← lintegral_add_left']
    · refine lintegral_mono_ae ?_
      filter_upwards [hval_ae, hgrad_ae] with x hvx hgx
      have hv_pow : |W1p.value w x| ^ p ≤ |W1p.value w₁ x| ^ p + |W1p.value w₂ x| ^ p := by
        rw [hvx]
        rcases le_total (W1p.value w₁ x) (W1p.value w₂ x) with hle | hle
        · rw [max_eq_right hle]
          exact le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) _)
        · rw [max_eq_left hle]
          exact le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _)
      calc
        ENNReal.ofReal (|W1p.value w x| ^ p + ‖W1p.gradient w x‖ ^ p)
            ≤ ENNReal.ofReal ((|W1p.value w₁ x| ^ p + ‖W1p.gradient w₁ x‖ ^ p) +
              (|W1p.value w₂ x| ^ p + ‖W1p.gradient w₂ x‖ ^ p)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          linarith
        _ = ENNReal.ofReal (|W1p.value w₁ x| ^ p + ‖W1p.gradient w₁ x‖ ^ p) +
              ENNReal.ofReal (|W1p.value w₂ x| ^ p + ‖W1p.gradient w₂ x‖ ^ p) := by
          refine ENNReal.ofReal_add ?_ ?_
          · exact add_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
              (Real.rpow_nonneg (norm_nonneg _) _)
          · exact add_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
              (Real.rpow_nonneg (norm_nonneg _) _)
    · have hm1 := (Lp.aestronglyMeasurable
        (W1p.value w₁)).aemeasurable.norm.pow_const p
      have hm2 := (Lp.aestronglyMeasurable
        (W1p.gradient w₁)).aemeasurable.norm.pow_const p
      exact ((by simpa using hm1 : AEMeasurable (fun x => |W1p.value w₁ x| ^ p) volume).add
        (by simpa using hm2)).ennreal_ofReal
  calc
    sobolevCapacity p (A ∪ B)
        ≤ (∫⁻ x, ENNReal.ofReal (|W1p.value w₁ x| ^ p + ‖W1p.gradient w₁ x‖ ^ p)) +
          (∫⁻ x, ENNReal.ofReal (|W1p.value w₂ x| ^ p + ‖W1p.gradient w₂ x‖ ^ p)) :=
      le_trans hle_sInf henergy
    _ ≤ (sobolevCapacity p A + ENNReal.ofReal (ε / 2)) +
          (sobolevCapacity p B + ENNReal.ofReal (ε / 2)) :=
      add_le_add (le_of_lt hc₁) (le_of_lt hc₂)
    _ = sobolevCapacity p A + sobolevCapacity p B +
          (ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2)) := by
      ac_rfl
    _ = sobolevCapacity p A + sobolevCapacity p B + (ε : ℝ≥0∞) := by
      congr 1
      rw [← ENNReal.ofReal_add (half_pos (NNReal.coe_pos.mpr hε)).le
        (half_pos (NNReal.coe_pos.mpr hε)).le, add_halves, ENNReal.ofReal_coe_nnreal]

private theorem sobolevCapacity_union_eq_zero {p : ℝ} (hp : 1 ≤ p)
    {N₁ N₂ : Set (EuclideanSpace ℝ (Fin n))}
    (hN₁ : sobolevCapacity p N₁ = 0) (hN₂ : sobolevCapacity p N₂ = 0) :
    sobolevCapacity p (N₁ ∪ N₂) = 0 := by
  rw [← nonpos_iff_eq_zero]
  calc
    sobolevCapacity p (N₁ ∪ N₂) ≤ sobolevCapacity p N₁ + sobolevCapacity p N₂ :=
      sobolevCapacity_union_le hp N₁ N₂
    _ = 0 := by simp [hN₁, hN₂]

private theorem quasiEverywhereOn_and {p : ℝ} (hp : 1 ≤ p)
    {S : Set (EuclideanSpace ℝ (Fin n))} {P₁ P₂ : EuclideanSpace ℝ (Fin n) → Prop}
    (h₁ : QuasiEverywhereOn p S P₁) (h₂ : QuasiEverywhereOn p S P₂) :
    QuasiEverywhereOn p S (fun x => P₁ x ∧ P₂ x) := by
  rcases h₁ with ⟨N₁, hN₁_cap, hN₁⟩
  rcases h₂ with ⟨N₂, hN₂_cap, hN₂⟩
  refine ⟨N₁ ∪ N₂, sobolevCapacity_union_eq_zero hp hN₁_cap hN₂_cap, fun x hx => ?_⟩
  exact ⟨hN₁ x ⟨hx.1, fun hx1 => hx.2 (Or.inl hx1)⟩,
    hN₂ x ⟨hx.1, fun hx2 => hx.2 (Or.inr hx2)⟩⟩

private theorem isQuasiContinuousRep_affine {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {u₁ u₂ : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2}
    {ut₁ ut₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hut₁ : IsQuasiContinuousRep 2 u₁ ut₁) (hut₂ : IsQuasiContinuousRep 2 u₂ ut₂) (t : ℝ) :
    IsQuasiContinuousRep 2 ((1 - t) • u₁ + t • u₂)
      (fun x => (1 - t) * ut₁ x + t * ut₂ x) := by
  refine ⟨?_, fun ε hε => ?_⟩
  · have hadd := W1p.value_add_ae ((1 - t) • u₁) (t • u₂)
    have hsm1 := W1p.value_smul_ae (1 - t) u₁
    have hsm2 := W1p.value_smul_ae t u₂
    filter_upwards [hadd, hsm1, hsm2, hut₁.1, hut₂.1] with x hx1 hx2 hx3 hx4 hx5
    have hx1' : W1p.value ((1 - t) • u₁ + t • u₂) x =
        W1p.value ((1 - t) • u₁) x + W1p.value (t • u₂) x := hx1
    have hx2' : W1p.value ((1 - t) • u₁) x = (1 - t) * W1p.value u₁ x := hx2
    have hx3' : W1p.value (t • u₂) x = t * W1p.value u₂ x := hx3
    rw [hx1', hx2', hx3', hx4, hx5]
  · rcases hut₁.2 (ε / 2) (half_pos hε) with ⟨G₁, hG₁_open, hG₁Ω, hG₁_cap, hG₁_cont⟩
    rcases hut₂.2 (ε / 2) (half_pos hε) with ⟨G₂, hG₂_open, hG₂Ω, hG₂_cap, hG₂_cont⟩
    refine ⟨G₁ ∪ G₂, hG₁_open.union hG₂_open, union_subset hG₁Ω hG₂Ω, ?_, ?_⟩
    · calc
        sobolevCapacity 2 (G₁ ∪ G₂) ≤ sobolevCapacity 2 G₁ + sobolevCapacity 2 G₂ :=
          sobolevCapacity_union_le one_le_two G₁ G₂
        _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
          ENNReal.add_lt_add hG₁_cap hG₂_cap
        _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]
    · have hsub1 : (Ω : Set _) \ (G₁ ∪ G₂) ⊆ (Ω : Set _) \ G₁ :=
        sdiff_subset_sdiff_right subset_union_left
      have hsub2 : (Ω : Set _) \ (G₁ ∪ G₂) ⊆ (Ω : Set _) \ G₂ :=
        sdiff_subset_sdiff_right subset_union_right
      exact (continuousOn_const.mul (hG₁_cont.mono hsub1)).add
        (continuousOn_const.mul (hG₂_cont.mono hsub2))

private theorem affine_mem_dirichletKernelClass {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {E F : Set (EuclideanSpace ℝ (Fin n))}
    {u₁ u₂ : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2}
    (hu₁ : u₁ ∈ DirichletKernelClass Ω E F) (hu₂ : u₂ ∈ DirichletKernelClass Ω E F) (t : ℝ) :
    (1 - t) • u₁ + t • u₂ ∈ DirichletKernelClass Ω E F := by
  rcases mem_dirichletKernelClass_iff.mp hu₁ with ⟨ut₁, hut₁_qc, hut₁_E, hut₁_F⟩
  rcases mem_dirichletKernelClass_iff.mp hu₂ with ⟨ut₂, hut₂_qc, hut₂_E, hut₂_F⟩
  rw [mem_dirichletKernelClass_iff]
  refine ⟨fun x => (1 - t) * ut₁ x + t * ut₂ x,
    isQuasiContinuousRep_affine hut₁_qc hut₂_qc t, ?_, ?_⟩
  · rcases quasiEverywhereOn_and one_le_two hut₁_E hut₂_E with ⟨N, hN_cap, hN⟩
    refine ⟨N, hN_cap, fun x hx => ?_⟩
    rcases hN x hx with ⟨h1, h2⟩
    simp [h1, h2]
  · rcases quasiEverywhereOn_and one_le_two hut₁_F hut₂_F with ⟨N, hN_cap, hN⟩
    refine ⟨N, hN_cap, fun x hx => ?_⟩
    rcases hN x hx with ⟨h1, h2⟩
    simp [h1, h2]

private theorem integrable_norm_gradient_sq {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (u : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2) :
    Integrable (fun x => ‖W1p.gradient u x‖ ^ 2) (volume.restrict (Ω : Set _)) := by
  have h := (Lp.memLp (W1p.gradient u)).integrable_norm_rpow (by norm_num) (by norm_num)
  simpa [Real.rpow_two] using h

private theorem dirichletEnergy_two_lt_top {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (u : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2) :
    dirichletEnergy 2 u < ⊤ := by
  rw [dirichletEnergy_def]
  have hint := integrable_norm_gradient_sq u
  have hfin := (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)).mp
    hint.hasFiniteIntegral
  simpa using hfin

private theorem dirichletEnergy_two_toReal_eq_integral {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (u : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2) :
    (dirichletEnergy 2 u).toReal = ∫ x in (Ω : Set _), ‖W1p.gradient u x‖ ^ 2 := by
  rw [dirichletEnergy_def]
  have hint := integrable_norm_gradient_sq u
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ω : Set _)] fun x => ‖W1p.gradient u x‖ ^ 2 :=
    Eventually.of_forall fun _ => sq_nonneg _
  rw [integral_eq_lintegral_of_nonneg_ae hnonneg hint.aestronglyMeasurable]
  simp

private theorem ennreal_le_sub_of_add_le_right {a b c : ℝ≥0∞} (hc : c ≠ ⊤) (h : a + c ≤ b) :
    a ≤ b - c := by
  by_cases hb : b = ⊤
  · subst hb
    rw [ENNReal.top_sub hc]
    exact le_top
  · have ha : a ≠ ⊤ := fun ha_top => hb (top_unique (by simpa [ha_top] using h))
    have htoReal : a.toReal + c.toReal ≤ b.toReal := by
      rw [← ENNReal.toReal_add ha hc]
      exact ENNReal.toReal_mono hb h
    have hsub : a.toReal ≤ (b - c).toReal := by
      rw [ENNReal.toReal_sub_of_le (le_trans le_add_self h) hb]
      linarith
    exact (ENNReal.toReal_le_toReal ha (ENNReal.sub_ne_top hb)).mp hsub

/-- Euler--Lagrange orthogonality in $\mathcal{K}_{E,F}(\Omega)$: if $u_* \in
\mathcal{K}_{E,F}(\Omega)$ minimizes the $2$-Dirichlet energy on $\mathcal{K}_{E,F}(\Omega)$ and
$u_f \in \mathcal{K}_{E,F}(\Omega)$, then
$\int_\Omega \langle \nabla u_*(x), \nabla(u_f - u_*)(x) \rangle\,\mathrm{d}x = 0$. -/
theorem inner_gradient_minimizer_eq_zero {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {E F : Set (EuclideanSpace ℝ (Fin n))}
    {uStar u_f : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2}
    (huStar : uStar ∈ DirichletKernelClass Ω E F)
    (hmin : ∀ u ∈ DirichletKernelClass Ω E F, dirichletEnergy 2 uStar ≤ dirichletEnergy 2 u)
    (hu_f : u_f ∈ DirichletKernelClass Ω E F) :
    ∫ x in (Ω : Set _), inner ℝ (W1p.gradient uStar x) (W1p.gradient (u_f - uStar) x) = 0 := by
  let ψ := u_f - uStar
  have hint_u : Integrable (fun x => ‖W1p.gradient uStar x‖ ^ 2) (volume.restrict (Ω : Set _)) :=
    integrable_norm_gradient_sq uStar
  have hint_ψ : Integrable (fun x => ‖W1p.gradient ψ x‖ ^ 2) (volume.restrict (Ω : Set _)) :=
    integrable_norm_gradient_sq ψ
  have hint_inner : Integrable (fun x => inner ℝ (W1p.gradient uStar x) (W1p.gradient ψ x))
      (volume.restrict (Ω : Set _)) := by
    refine (hint_u.add hint_ψ).mono'
      ((Lp.aestronglyMeasurable _).inner (Lp.aestronglyMeasurable _)) ?_
    refine Eventually.of_forall fun x => ?_
    calc
      ‖inner ℝ (W1p.gradient uStar x) (W1p.gradient ψ x)‖
          ≤ ‖W1p.gradient uStar x‖ * ‖W1p.gradient ψ x‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖W1p.gradient uStar x‖ ^ 2 + ‖W1p.gradient ψ x‖ ^ 2 := by
        nlinarith [sq_nonneg (‖W1p.gradient uStar x‖ - ‖W1p.gradient ψ x‖)]
  let B := ∫ x in (Ω : Set _), inner ℝ (W1p.gradient uStar x) (W1p.gradient ψ x)
  let C := ∫ x in (Ω : Set _), ‖W1p.gradient ψ x‖ ^ 2
  have hC_nonneg : 0 ≤ C := integral_nonneg fun _ => sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ 2 * t * B + t ^ 2 * C := by
    intro t
    let u_t := (1 - t) • uStar + t • u_f
    have hu_t_mem : u_t ∈ DirichletKernelClass Ω E F :=
      affine_mem_dirichletKernelClass huStar hu_f t
    have hle_ene : (dirichletEnergy 2 uStar).toReal ≤ (dirichletEnergy 2 u_t).toReal :=
      ENNReal.toReal_mono (dirichletEnergy_two_lt_top u_t).ne (hmin u_t hu_t_mem)
    have hg_t : (W1p.gradient u_t : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        =ᵐ[volume.restrict (Ω : Set _)]
        fun x => W1p.gradient uStar x + t • W1p.gradient ψ x := by
      have hg_eq : W1p.gradient u_t = W1p.gradient uStar + t • W1p.gradient ψ := by
        have h1 : W1p.gradient u_t = (1 - t) • W1p.gradient uStar + t • W1p.gradient u_f := by
          dsimp [u_t]
          rw [← W1p.gradientL_apply, map_add, map_smul, map_smul,
            W1p.gradientL_apply, W1p.gradientL_apply]
        have h2 : W1p.gradient ψ = W1p.gradient u_f - W1p.gradient uStar :=
          W1p.gradient_sub u_f uStar
        rw [h1, h2]
        module
      rw [hg_eq]
      have hadd := Lp.coeFn_add (W1p.gradient uStar) (t • W1p.gradient ψ)
      have hsm := Lp.coeFn_smul t (W1p.gradient ψ)
      filter_upwards [hadd, hsm] with x hx1 hx2
      exact hx1.trans (congrArg (W1p.gradient uStar x + ·) hx2)
    have hint_12 : Integrable (fun x => ‖W1p.gradient uStar x‖ ^ 2 +
        2 * t * inner ℝ (W1p.gradient uStar x) (W1p.gradient ψ x))
        (volume.restrict (Ω : Set _)) :=
      hint_u.add (hint_inner.const_mul (2 * t))
    have hcongr : ∫ x in (Ω : Set _), ‖W1p.gradient u_t x‖ ^ 2 =
        ∫ x in (Ω : Set _), (‖W1p.gradient uStar x‖ ^ 2 +
          2 * t * inner ℝ (W1p.gradient uStar x) (W1p.gradient ψ x) +
          t ^ 2 * ‖W1p.gradient ψ x‖ ^ 2) := by
      refine integral_congr_ae ?_
      filter_upwards [hg_t] with x hx
      rw [hx, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right]
      ring
    rw [dirichletEnergy_two_toReal_eq_integral uStar,
      dirichletEnergy_two_toReal_eq_integral u_t, hcongr,
      integral_add hint_12 (hint_ψ.const_mul (t ^ 2)),
      integral_add hint_u (hint_inner.const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at hle_ene
    dsimp [B, C]
    linarith
  have hspec := hquad (-B / (C + 1))
  have hC1 : 0 < C + 1 := by linarith
  have hne : C + 1 ≠ 0 := hC1.ne'
  have hrew : 2 * (-B / (C + 1)) * B + (-B / (C + 1)) ^ 2 * C =
      -(B ^ 2 * (C + 2)) / (C + 1) ^ 2 := by
    field_simp [hne]
    ring
  rw [hrew] at hspec
  have hnum : B ^ 2 * (C + 2) ≤ 0 := by
    have h1 : 0 ≤ -(B ^ 2 * (C + 2)) :=
      (div_nonneg_iff.mp hspec).resolve_right (fun h => by linarith [sq_pos_of_pos hC1]) |>.1
    linarith
  have hC2 : 0 < C + 2 := by linarith
  have hB2 : B ^ 2 ≤ 0 := nonpos_of_mul_nonpos_left hnum hC2
  exact sq_eq_zero_iff.mp (le_antisymm hB2 (sq_nonneg B))

/-- Quadratic energy difference identity for a minimizer $u_* \in \mathcal{K}_{E,F}(\Omega)$:
$\int_\Omega |\nabla u_f|^2 - \int_\Omega |\nabla u_*|^2 = \int_\Omega |\nabla u_f - \nabla u_*|^2$.
-/
theorem dirichletEnergy_sub_minimizer_eq {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {E F : Set (EuclideanSpace ℝ (Fin n))}
    {uStar u_f : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2}
    (huStar : uStar ∈ DirichletKernelClass Ω E F)
    (hmin : ∀ u ∈ DirichletKernelClass Ω E F, dirichletEnergy 2 uStar ≤ dirichletEnergy 2 u)
    (hu_f : u_f ∈ DirichletKernelClass Ω E F) :
    dirichletEnergy 2 u_f - dirichletEnergy 2 uStar =
      ∫⁻ x in (Ω : Set _),
        ENNReal.ofReal (‖W1p.gradient u_f x - W1p.gradient uStar x‖ ^ (2 : ℕ)) := by
  have horth := inner_gradient_minimizer_eq_zero huStar hmin hu_f
  have hu_f_fin : dirichletEnergy 2 u_f < ⊤ := dirichletEnergy_two_lt_top u_f
  have hgrad_sub :
      (W1p.gradient (u_f - uStar) : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        =ᵐ[volume.restrict (Ω : Set _)] fun x => W1p.gradient u_f x - W1p.gradient uStar x := by
    rw [W1p.gradient_sub]
    exact Lp.coeFn_sub _ _
  have hint_uf : Integrable (fun x => ‖W1p.gradient u_f x‖ ^ 2) (volume.restrict (Ω : Set _)) :=
    integrable_norm_gradient_sq u_f
  have hint_u : Integrable (fun x => ‖W1p.gradient uStar x‖ ^ 2) (volume.restrict (Ω : Set _)) :=
    integrable_norm_gradient_sq uStar
  have hint_inner : Integrable (fun x => inner ℝ (W1p.gradient uStar x) (W1p.gradient u_f x))
      (volume.restrict (Ω : Set _)) := by
    refine (hint_u.add hint_uf).mono'
      ((Lp.aestronglyMeasurable _).inner (Lp.aestronglyMeasurable _)) ?_
    refine Eventually.of_forall fun x => ?_
    calc
      ‖inner ℝ (W1p.gradient uStar x) (W1p.gradient u_f x)‖
          ≤ ‖W1p.gradient uStar x‖ * ‖W1p.gradient u_f x‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖W1p.gradient uStar x‖ ^ 2 + ‖W1p.gradient u_f x‖ ^ 2 := by
        nlinarith [sq_nonneg (‖W1p.gradient uStar x‖ - ‖W1p.gradient u_f x‖)]
  have hinner_eq : ∫ x in (Ω : Set _), inner ℝ (W1p.gradient uStar x) (W1p.gradient u_f x) =
      ∫ x in (Ω : Set _), ‖W1p.gradient uStar x‖ ^ 2 := by
    have hcongr :
        ∫ x in (Ω : Set _), inner ℝ (W1p.gradient uStar x) (W1p.gradient (u_f - uStar) x) =
        ∫ x in (Ω : Set _), (inner ℝ (W1p.gradient uStar x) (W1p.gradient u_f x) -
          ‖W1p.gradient uStar x‖ ^ 2) := by
      refine integral_congr_ae ?_
      filter_upwards [hgrad_sub] with x hx
      rw [hx, inner_sub_right, real_inner_self_eq_norm_sq]
    rw [hcongr, integral_sub hint_inner hint_u] at horth
    linarith
  have hdiff_int : ∫ x in (Ω : Set _), ‖W1p.gradient (u_f - uStar) x‖ ^ 2 =
      (∫ x in (Ω : Set _), ‖W1p.gradient u_f x‖ ^ 2) -
      ∫ x in (Ω : Set _), ‖W1p.gradient uStar x‖ ^ 2 := by
    have hcongr : ∫ x in (Ω : Set _), ‖W1p.gradient (u_f - uStar) x‖ ^ 2 =
        ∫ x in (Ω : Set _), (‖W1p.gradient u_f x‖ ^ 2 + ‖W1p.gradient uStar x‖ ^ 2 -
          2 * inner ℝ (W1p.gradient uStar x) (W1p.gradient u_f x)) := by
      refine integral_congr_ae ?_
      filter_upwards [hgrad_sub] with x hx
      rw [hx, norm_sub_sq_real, real_inner_comm]
      ring
    have hsub1 := integral_sub (hint_uf.add hint_u) (hint_inner.const_mul 2)
    have hadd1 := integral_add hint_uf hint_u
    have hmul1 : ∫ x in (Ω : Set _),
        2 * inner ℝ (W1p.gradient uStar x) (W1p.gradient u_f x) =
        2 * ∫ x in (Ω : Set _),
          inner ℝ (W1p.gradient uStar x) (W1p.gradient u_f x) :=
      integral_const_mul _ _
    dsimp only [Pi.add_apply] at hsub1
    calc
      ∫ x in (Ω : Set _), ‖W1p.gradient (u_f - uStar) x‖ ^ 2
          = ∫ x in (Ω : Set _), (‖W1p.gradient u_f x‖ ^ 2 + ‖W1p.gradient uStar x‖ ^ 2 -
              2 * inner ℝ (W1p.gradient uStar x) (W1p.gradient u_f x)) := hcongr
      _ = (∫ x in (Ω : Set _), ‖W1p.gradient u_f x‖ ^ 2) +
            (∫ x in (Ω : Set _), ‖W1p.gradient uStar x‖ ^ 2) -
            2 * ∫ x in (Ω : Set _), inner ℝ (W1p.gradient uStar x) (W1p.gradient u_f x) := by
        rw [hsub1, hadd1, hmul1]
      _ = (∫ x in (Ω : Set _), ‖W1p.gradient u_f x‖ ^ 2) -
            ∫ x in (Ω : Set _), ‖W1p.gradient uStar x‖ ^ 2 := by
        rw [hinner_eq]
        ring
  have hrhs_eq : (∫⁻ x in (Ω : Set _),
      ENNReal.ofReal (‖W1p.gradient u_f x - W1p.gradient uStar x‖ ^ (2 : ℕ))) =
      dirichletEnergy 2 (u_f - uStar) := by
    rw [dirichletEnergy_def]
    refine lintegral_congr_ae ?_
    filter_upwards [hgrad_sub] with x hx
    rw [hx]
    norm_num
  have htoReal_eq : (dirichletEnergy 2 u_f - dirichletEnergy 2 uStar).toReal =
      (dirichletEnergy 2 (u_f - uStar)).toReal := by
    rw [ENNReal.toReal_sub_of_le (hmin u_f hu_f) hu_f_fin.ne,
      dirichletEnergy_two_toReal_eq_integral u_f,
      dirichletEnergy_two_toReal_eq_integral uStar,
      dirichletEnergy_two_toReal_eq_integral (u_f - uStar), hdiff_int]
  rw [hrhs_eq, ← ENNReal.ofReal_toReal (ENNReal.sub_ne_top hu_f_fin.ne),
    ← ENNReal.ofReal_toReal (dirichletEnergy_two_lt_top (u_f - uStar)).ne, htoReal_eq]

end EulerLagrangeMinimizer

section LinearDefectAndExactness

variable {n : ℕ}

/-- Exact linear ($p = 2$) fibered defect identity (`\label{prop:defecto-fibrado-lineal}`):
if $u_* \in \mathcal{K}_{E,F}(\Omega)$ realizes $\mathrm{Cap}_{2,\Omega}(E,F)$ and
$u_f \in \mathcal{A}_{E,F}^{\mathrm{fib}}(\Omega;\theta)$, then
$\int_\Omega |\nabla u_f|^2 - \mathrm{Cap}_{2,\Omega}(E,F) =
\int_\Omega |\nabla u_f - \nabla u_*|^2$. -/
theorem linear_fibered_defect_eq {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} {E F : Set (EuclideanSpace ℝ (Fin n))}
    {uStar u_f : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2}
    (huStar : uStar ∈ DirichletKernelClass Ω E F)
    (hmin : ∀ u ∈ DirichletKernelClass Ω E F, dirichletEnergy 2 uStar ≤ dirichletEnergy 2 u)
    (hcap : @relativeCapacity n 2 fact_one_le_ofReal_two Ω E F = dirichletEnergy 2 uStar)
    (hu_f : u_f ∈ FiberedKernelClass Ω θ E F) :
    dirichletEnergy 2 u_f - @relativeCapacity n 2 fact_one_le_ofReal_two Ω E F =
      ∫⁻ x in (Ω : Set _),
        ENNReal.ofReal (‖W1p.gradient u_f x - W1p.gradient uStar x‖ ^ (2 : ℕ)) := by
  rw [hcap]
  exact dirichletEnergy_sub_minimizer_eq huStar hmin (mem_fiberedKernelClass_iff.mp hu_f).1

/-- Tangential lower bound for the linear ($p = 2$) fibered defect
(`\label{prop:defecto-fibrado-lineal}`): when $\theta$ is Lipschitz on $\overline{\Omega}$,
$\int_{R_\theta} |\nabla_\Sigma u_*|^2 \le
\int_\Omega |\nabla u_f|^2 - \mathrm{Cap}_{2,\Omega}(E,F)$. -/
theorem linear_fibered_defect_ge_tangential {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} {E F : Set (EuclideanSpace ℝ (Fin n))}
    {uStar u_f : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2}
    (huStar : uStar ∈ DirichletKernelClass Ω E F)
    (hmin : ∀ u ∈ DirichletKernelClass Ω E F, dirichletEnergy 2 uStar ≤ dirichletEnergy 2 u)
    (hcap : @relativeCapacity n 2 fact_one_le_ofReal_two Ω E F = dirichletEnergy 2 uStar)
    {Kθ : ℝ≥0} (hθ : LipschitzOnWith Kθ θ (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hu_f : u_f ∈ FiberedKernelClass Ω θ E F) :
    ∫⁻ x in regularPhaseSet (Ω : Set _) θ,
        ENNReal.ofReal (‖tangentialGradPart θ (W1p.gradient uStar) x‖ ^ (2 : ℕ)) ≤
      dirichletEnergy 2 u_f - @relativeCapacity n 2 fact_one_le_ofReal_two Ω E F := by
  rw [linear_fibered_defect_eq huStar hmin hcap hu_f]
  rcases ae_gradient_eq_smul_of_mem_fibered hθ hu_f with ⟨c, hc_ae⟩
  calc
    ∫⁻ x in regularPhaseSet (Ω : Set _) θ,
        ENNReal.ofReal (‖tangentialGradPart θ (W1p.gradient uStar) x‖ ^ (2 : ℕ))
        ≤ ∫⁻ x in regularPhaseSet (Ω : Set _) θ,
            ENNReal.ofReal (‖W1p.gradient u_f x - W1p.gradient uStar x‖ ^ (2 : ℕ)) := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem (measurableSet_regularPhaseSet θ), hc_ae] with x hx hcx
      refine ENNReal.ofReal_le_ofReal ?_
      rw [norm_sub_sq_eq_normal_add_tangential hx hcx]
      exact le_add_of_nonneg_left (sq_nonneg _)
    _ ≤ ∫⁻ x in (Ω : Set _),
          ENNReal.ofReal (‖W1p.gradient u_f x - W1p.gradient uStar x‖ ^ (2 : ℕ)) :=
      lintegral_mono_set (fun _ hx => (mem_regularPhaseSet_iff.mp hx).1)

/-- Tangential control of the fibered reduction gap (`\label{cor:gap-control-tangencial}`):
$\mathrm{Gap}_\theta(E,F) \ge \int_{R_\theta} |\nabla_\Sigma u_*|^2$. -/
theorem fiberedGap_ge_tangential {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} {E F : Set (EuclideanSpace ℝ (Fin n))}
    {uStar : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2}
    (huStar : uStar ∈ DirichletKernelClass Ω E F)
    (hmin : ∀ u ∈ DirichletKernelClass Ω E F, dirichletEnergy 2 uStar ≤ dirichletEnergy 2 u)
    (hcap : @relativeCapacity n 2 fact_one_le_ofReal_two Ω E F = dirichletEnergy 2 uStar)
    {Kθ : ℝ≥0} (hθ : LipschitzOnWith Kθ θ (closure (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    ∫⁻ x in regularPhaseSet (Ω : Set _) θ,
        ENNReal.ofReal (‖tangentialGradPart θ (W1p.gradient uStar) x‖ ^ (2 : ℕ)) ≤
      fiberedGap Ω θ E F := by
  rw [fiberedGap_def]
  have hcap_ne_top : @relativeCapacity n 2 fact_one_le_ofReal_two Ω E F ≠ ⊤ := by
    rw [hcap]
    exact (dirichletEnergy_two_lt_top uStar).ne
  refine ennreal_le_sub_of_add_le_right hcap_ne_top (le_sInf ?_)
  rintro b ⟨u_f, hu_f, rfl⟩
  have hle1 := linear_fibered_defect_ge_tangential huStar hmin hcap hθ hu_f
  have hcap_le : @relativeCapacity n 2 fact_one_le_ofReal_two Ω E F ≤ dirichletEnergy 2 u_f := by
    rw [hcap]
    exact hmin u_f (mem_fiberedKernelClass_iff.mp hu_f).1
  calc
    (∫⁻ x in regularPhaseSet (Ω : Set _) θ,
        ENNReal.ofReal (‖tangentialGradPart θ (W1p.gradient uStar) x‖ ^ (2 : ℕ))) +
        @relativeCapacity n 2 fact_one_le_ofReal_two Ω E F
        ≤ (dirichletEnergy 2 u_f - @relativeCapacity n 2 fact_one_le_ofReal_two Ω E F) +
            @relativeCapacity n 2 fact_one_le_ofReal_two Ω E F :=
      add_le_add_left hle1 (@relativeCapacity n 2 fact_one_le_ofReal_two Ω E F)
    _ = dirichletEnergy 2 u_f := tsub_add_cancel_of_le hcap_le

/-- Sufficient criterion for non-exact fibered reduction
(`\label{cor:criterio-suficiente-no-exactitud-fibrada}`): if
$\mathcal{A}_{E,F}^{\mathrm{fib}}(\Omega;\theta) \neq \varnothing$ and
$\int_{R_\theta} |\nabla_\Sigma u_*|^2 > 0$, then
$\mathrm{Cap}_{2,\Omega}(E,F) < \inf_{u_f \in \mathcal{A}_{E,F}^{\mathrm{fib}}(\Omega;\theta)}
\int_\Omega |\nabla u_f|^2 < \infty$. -/
theorem relativeCapacity_lt_sInf_fiberedKernelClass {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} {E F : Set (EuclideanSpace ℝ (Fin n))}
    {uStar : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2}
    (huStar : uStar ∈ DirichletKernelClass Ω E F)
    (hmin : ∀ u ∈ DirichletKernelClass Ω E F, dirichletEnergy 2 uStar ≤ dirichletEnergy 2 u)
    (hcap : @relativeCapacity n 2 fact_one_le_ofReal_two Ω E F = dirichletEnergy 2 uStar)
    {Kθ : ℝ≥0} (hθ : LipschitzOnWith Kθ θ (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hne : (FiberedKernelClass Ω θ E F).Nonempty)
    (htang : 0 < ∫⁻ x in regularPhaseSet (Ω : Set _) θ,
      ENNReal.ofReal (‖tangentialGradPart θ (W1p.gradient uStar) x‖ ^ (2 : ℕ))) :
    @relativeCapacity n 2 fact_one_le_ofReal_two Ω E F <
      sInf { c : ℝ≥0∞ | ∃ uf ∈ FiberedKernelClass Ω θ E F, c = dirichletEnergy 2 uf } ∧
    sInf { c : ℝ≥0∞ | ∃ uf ∈ FiberedKernelClass Ω θ E F, c = dirichletEnergy 2 uf } < ⊤ := by
  have hcap_ne_top : @relativeCapacity n 2 fact_one_le_ofReal_two Ω E F ≠ ⊤ := by
    rw [hcap]
    exact (dirichletEnergy_two_lt_top uStar).ne
  have hsum : (∫⁻ x in regularPhaseSet (Ω : Set _) θ,
      ENNReal.ofReal (‖tangentialGradPart θ (W1p.gradient uStar) x‖ ^ (2 : ℕ))) +
      @relativeCapacity n 2 fact_one_le_ofReal_two Ω E F ≤
      sInf { c : ℝ≥0∞ | ∃ uf ∈ FiberedKernelClass Ω θ E F, c = dirichletEnergy 2 uf } := by
    refine le_sInf ?_
    rintro b ⟨u_f, hu_f, rfl⟩
    have hle1 := linear_fibered_defect_ge_tangential huStar hmin hcap hθ hu_f
    have hcap_le : @relativeCapacity n 2 fact_one_le_ofReal_two Ω E F ≤ dirichletEnergy 2 u_f := by
      rw [hcap]
      exact hmin u_f (mem_fiberedKernelClass_iff.mp hu_f).1
    calc
      (∫⁻ x in regularPhaseSet (Ω : Set _) θ,
          ENNReal.ofReal (‖tangentialGradPart θ (W1p.gradient uStar) x‖ ^ (2 : ℕ))) +
          @relativeCapacity n 2 fact_one_le_ofReal_two Ω E F
          ≤ (dirichletEnergy 2 u_f - @relativeCapacity n 2 fact_one_le_ofReal_two Ω E F) +
              @relativeCapacity n 2 fact_one_le_ofReal_two Ω E F :=
        add_le_add_left hle1 (@relativeCapacity n 2 fact_one_le_ofReal_two Ω E F)
      _ = dirichletEnergy 2 u_f := tsub_add_cancel_of_le hcap_le
  refine ⟨?_, ?_⟩
  · calc
      @relativeCapacity n 2 fact_one_le_ofReal_two Ω E F
          = 0 + @relativeCapacity n 2 fact_one_le_ofReal_two Ω E F := (zero_add _).symm
      _ < (∫⁻ x in regularPhaseSet (Ω : Set _) θ,
            ENNReal.ofReal (‖tangentialGradPart θ (W1p.gradient uStar) x‖ ^ (2 : ℕ))) +
            @relativeCapacity n 2 fact_one_le_ofReal_two Ω E F :=
        ENNReal.add_lt_add_right hcap_ne_top htang
      _ ≤ sInf { c : ℝ≥0∞ | ∃ uf ∈ FiberedKernelClass Ω θ E F, c = dirichletEnergy 2 uf } := hsum
  · rcases hne with ⟨u₀, hu₀⟩
    have hle_u₀ :
        sInf { c : ℝ≥0∞ | ∃ uf ∈ FiberedKernelClass Ω θ E F, c = dirichletEnergy 2 uf } ≤
          dirichletEnergy 2 u₀ :=
      sInf_le ⟨u₀, hu₀, rfl⟩
    exact hle_u₀.trans_lt (dirichletEnergy_two_lt_top u₀)

/-- Sufficient criterion for fibered exactness
(`\label{rem:criterio-suficiente-exactitud-fibrada}`): if the geometric minimizer $u_*$ belongs to
$\mathcal{A}_{E,F}^{\mathrm{fib}}(\Omega;\theta)$, then
$\mathrm{Cap}_{2,\Omega}(E,F) = \inf_{u_f \in \mathcal{A}_{E,F}^{\mathrm{fib}}(\Omega;\theta)}
\int_\Omega |\nabla u_f|^2$. -/
theorem fibered_exactness_of_minimizer_mem {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} {E F : Set (EuclideanSpace ℝ (Fin n))}
    {uStar : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2}
    (hmin : ∀ u ∈ DirichletKernelClass Ω E F, dirichletEnergy 2 uStar ≤ dirichletEnergy 2 u)
    (hcap : @relativeCapacity n 2 fact_one_le_ofReal_two Ω E F = dirichletEnergy 2 uStar)
    (huStar_fib : uStar ∈ FiberedKernelClass Ω θ E F) :
    @relativeCapacity n 2 fact_one_le_ofReal_two Ω E F =
      sInf { c : ℝ≥0∞ | ∃ uf ∈ FiberedKernelClass Ω θ E F, c = dirichletEnergy 2 uf } := by
  apply le_antisymm
  · refine le_sInf ?_
    rintro c ⟨u_f, hu_f, rfl⟩
    rw [hcap]
    exact hmin u_f (mem_fiberedKernelClass_iff.mp hu_f).1
  · rw [hcap]
    exact sInf_le ⟨uStar, huStar_fib, rfl⟩

/-- When $u_* \in \mathcal{A}_{E,F}^{\mathrm{fib}}(\Omega;\theta)$, the fibered reduction gap
vanishes: $\mathrm{Gap}_\theta(E,F) = 0$. -/
theorem fiberedGap_eq_zero_of_minimizer_mem {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} {E F : Set (EuclideanSpace ℝ (Fin n))}
    {uStar : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2}
    (hmin : ∀ u ∈ DirichletKernelClass Ω E F, dirichletEnergy 2 uStar ≤ dirichletEnergy 2 u)
    (hcap : @relativeCapacity n 2 fact_one_le_ofReal_two Ω E F = dirichletEnergy 2 uStar)
    (huStar_fib : uStar ∈ FiberedKernelClass Ω θ E F) :
    fiberedGap Ω θ E F = 0 := by
  rw [fiberedGap_def, ← fibered_exactness_of_minimizer_mem hmin hcap huStar_fib, tsub_self]

end LinearDefectAndExactness

end Papers.arxiv_2604_11448
