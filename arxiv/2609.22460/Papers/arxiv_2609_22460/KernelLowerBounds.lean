module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michel Crouzeix, Anne Greenbaum, "Update
   to: Spectral sets: Numerical range and beyond", arXiv:2609.22460,
   https://arxiv.org/abs/2609.22460. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CrouzeixPalencia.OperatorDoubleLayer

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Lower Bounds on the Minimum Eigenvalue of the Double-Layer Potential Kernel

This module formalizes Section 3 (`Lemma \ref{lem:lambdamin}`, lines 227–260) of Michel Crouzeix
and Anne Greenbaum, *Update to: Spectral sets: Numerical range and beyond* (`arXiv:2609.22460`).

## Main declarations

- `Papers.arxiv_2609_22460.Complex.outwardHalfPlane`: the closed supporting half-plane
  $\Pi_0 = \{z \in \mathbb{C} : \Im(\sigma_0'(\overline{\sigma_0} - \bar{z})) \ge 0\}$ at
  $\sigma_0 \in \partial \Omega$ with unit tangent $\sigma_0'$.
- `Papers.arxiv_2609_22460.ContinuousLinearMap.minSpectrumDoubleLayerKernel`:
  $\lambda_{\min} = \min \mathrm{Sp}(\mu(\sigma_0, A))$.
- `Papers.arxiv_2609_22460.ContinuousLinearMap.`
  `doubleLayerKernel_isPositive_of_numericalRange_subset`
  and `minSpectrumDoubleLayerKernel_eq_zero_of_mem_frontier`: Lemma 2, part (1).
- `Papers.arxiv_2609_22460.ContinuousLinearMap.doubleLayerKernel_sub_inv_two_pi_mul_isPositive`
  and `le_minSpectrumDoubleLayerKernel_of_norm_sub_le`: Lemma 2, part (2).
- `Papers.arxiv_2609_22460.ContinuousLinearMap.doubleLayerKernel_add_inv_two_pi_mul_isPositive`
  and `le_minSpectrumDoubleLayerKernel_of_norm_resolvent_le`: Lemma 2, part (3).
- `Papers.arxiv_2609_22460.ContinuousLinearMap.doubleLayerKernel_add_inv_pi_mul_isPositive`
  and `le_minSpectrumDoubleLayerKernel_of_numericalRadius_resolvent_le`: Lemma 2, part (4).

## Source correspondence

- `CR_GR_n5more.tex`, Section 3 (lines 227–260):
  - Definition of $\Pi_0$ (line 230): `Complex.outwardHalfPlane`.
  - Definition of $\lambda_{\min}$ (line 234): `ContinuousLinearMap.minSpectrumDoubleLayerKernel`.
  - `Lemma \ref{lem:lambdamin}` part (1) (lines 246–248):
    `ContinuousLinearMap.doubleLayerKernel_isPositive_of_numericalRange_subset`,
    `ContinuousLinearMap.le_minSpectrumDoubleLayerKernel_of_numericalRange_subset`,
    `ContinuousLinearMap.minSpectrumDoubleLayerKernel_eq_zero_of_mem_frontier`.
  - `Lemma \ref{lem:lambdamin}` part (2) (lines 249–251):
    `ContinuousLinearMap.doubleLayerKernel_sub_inv_two_pi_mul_isPositive`,
    `ContinuousLinearMap.le_minSpectrumDoubleLayerKernel_of_norm_sub_le`.
  - `Lemma \ref{lem:lambdamin}` part (3) (lines 252–254):
    `ContinuousLinearMap.doubleLayerKernel_add_inv_two_pi_mul_isPositive`,
    `ContinuousLinearMap.le_minSpectrumDoubleLayerKernel_of_norm_resolvent_le`.
  - `Lemma \ref{lem:lambdamin}` part (4) (lines 255–258):
    `ContinuousLinearMap.doubleLayerKernel_add_inv_pi_mul_isPositive`,
    `ContinuousLinearMap.le_minSpectrumDoubleLayerKernel_of_numericalRadius_resolvent_le`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped Real InnerProductSpace
open Complex

namespace Papers.arxiv_2609_22460

section OutwardHalfPlane

/-- Closed supporting half-plane $\Pi_0 = \{z \in \mathbb{C} :
\Im(\sigma_0'(\overline{\sigma_0} - \bar{z})) \ge 0\}$ at $\sigma_0$ with tangent $\sigma_0'$. -/
def Complex.outwardHalfPlane (σ₀ σ₀' : ℂ) : Set ℂ :=
  {z : ℂ | 0 ≤ (σ₀' * star (σ₀ - z)).im}

/-- Definitional expansion of `Complex.outwardHalfPlane`. -/
theorem Complex.outwardHalfPlane_def (σ₀ σ₀' : ℂ) :
    Complex.outwardHalfPlane σ₀ σ₀' = {z : ℂ | 0 ≤ (σ₀' * star (σ₀ - z)).im} := by rfl

@[simp, grind =]
theorem Complex.mem_outwardHalfPlane_iff {σ₀ σ₀' z : ℂ} :
    z ∈ Complex.outwardHalfPlane σ₀ σ₀' ↔ 0 ≤ (σ₀' * star (σ₀ - z)).im := by rfl

/-- Equivalence between `Complex.outwardHalfPlane σ₀ σ₀'` and the nonnegativity condition
`0 ≤ ((σ₀' / Complex.I) * star (σ₀ - z)).re`. -/
theorem Complex.mem_outwardHalfPlane_iff_re_outwardNormal {σ₀ σ₀' z : ℂ} :
    z ∈ Complex.outwardHalfPlane σ₀ σ₀' ↔ 0 ≤ ((σ₀' / Complex.I) * star (σ₀ - z)).re := by
  rw [Complex.mem_outwardHalfPlane_iff]
  have h : (σ₀' / Complex.I) * star (σ₀ - z) = -(Complex.I * (σ₀' * star (σ₀ - z))) := by
    field_simp [Complex.I_ne_zero]
    rw [Complex.I_sq]; ring
  rw [h, Complex.neg_re, Complex.I_mul_re]
  constructor <;> intro h1 <;> linarith

/-- The open tangent half-plane `Complex.tangentHalfPlane σ₀ (σ₀' / Complex.I)` is contained in
`Complex.outwardHalfPlane σ₀ σ₀'`. -/
theorem Complex.tangentHalfPlane_subset_outwardHalfPlane (σ₀ σ₀' : ℂ) :
    Complex.tangentHalfPlane σ₀ (σ₀' / Complex.I) ⊆ Complex.outwardHalfPlane σ₀ σ₀' := by
  intro z hz
  rw [Complex.mem_outwardHalfPlane_iff_re_outwardNormal]
  exact hz.le

/-- The closure of `Complex.tangentHalfPlane σ₀ (σ₀' / Complex.I)` is contained in
`Complex.outwardHalfPlane σ₀ σ₀'`. -/
theorem Complex.closure_tangentHalfPlane_subset_outwardHalfPlane (σ₀ σ₀' : ℂ) :
    closure (Complex.tangentHalfPlane σ₀ (σ₀' / Complex.I)) ⊆ Complex.outwardHalfPlane σ₀ σ₀' := by
  have hcl : IsClosed (Complex.outwardHalfPlane σ₀ σ₀') := by
    have hcont : Continuous (fun z : ℂ ↦ (σ₀' * star (σ₀ - z)).im) := by fun_prop
    exact isClosed_le continuous_const hcont
  exact closure_minimal (Complex.tangentHalfPlane_subset_outwardHalfPlane σ₀ σ₀') hcl

end OutwardHalfPlane

section SpectralLowerBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Minimum real part of the spectrum $\lambda_{\min} = \min \mathrm{Sp}(\mu(\sigma_0, A))$
where $\nu_0 = \sigma_0' / i$. -/
noncomputable def ContinuousLinearMap.minSpectrumDoubleLayerKernel
    (A : H →L[ℂ] H) (σ₀ σ₀' : ℂ) : ℝ :=
  sInf (Complex.re '' spectrum ℂ (A.operatorDoubleLayerKernel σ₀ (σ₀' / Complex.I)))

/-- Definitional expansion of `ContinuousLinearMap.minSpectrumDoubleLayerKernel`. -/
theorem ContinuousLinearMap.minSpectrumDoubleLayerKernel_def
    (A : H →L[ℂ] H) (σ₀ σ₀' : ℂ) :
    ContinuousLinearMap.minSpectrumDoubleLayerKernel A σ₀ σ₀' =
      sInf (Complex.re '' spectrum ℂ (A.operatorDoubleLayerKernel σ₀ (σ₀' / Complex.I))) := by
  rfl

/-- Self-adjointness of `M - (c : ℂ) • 1` when `M` is self-adjoint and `c : ℝ`. -/
private theorem isSelfAdjoint_sub_real_smul_one {M : H →L[ℂ] H} (hM : IsSelfAdjoint M) (c : ℝ) :
    IsSelfAdjoint (M - (c : ℂ) • (1 : H →L[ℂ] H)) := by
  rw [IsSelfAdjoint, star_sub, star_smul, Complex.star_def, Complex.conj_ofReal, star_one]
  exact congrArg (· - (c : ℂ) • (1 : H →L[ℂ] H)) hM

/-- Positive semi-definiteness criterion for `M - (c : ℂ) • 1` via the quadratic form
`c * ‖x‖ ^ 2 ≤ (⟪x, M x⟫_ℂ).re`. -/
private theorem isPositive_sub_real_smul_one_iff {M : H →L[ℂ] H} (hM : IsSelfAdjoint M) (c : ℝ) :
    (M - (c : ℂ) • (1 : H →L[ℂ] H)).IsPositive ↔
      ∀ x : H, c * ‖x‖ ^ 2 ≤ (⟪x, M x⟫_ℂ).re := by
  rw [ContinuousLinearMap.isPositive_def']
  refine ⟨fun ⟨_, hpos⟩ x ↦ ?_, fun hq ↦ ⟨isSelfAdjoint_sub_real_smul_one hM c, fun x ↦ ?_⟩⟩
  · have hx := hpos x
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, sub_apply,
      smul_apply, one_apply_eq_self, inner_sub_left,
      inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
      ← ContinuousLinearMap.adjoint_inner_right, hM.adjoint_eq] at hx
    change 0 ≤ (⟪x, M x⟫_ℂ - (c : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ)).re at hx
    rw [Complex.sub_re, ← Complex.ofReal_mul, Complex.ofReal_re] at hx
    linarith
  · rw [ContinuousLinearMap.reApplyInnerSelf_apply, sub_apply,
      smul_apply, one_apply_eq_self, inner_sub_left,
      inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
      ← ContinuousLinearMap.adjoint_inner_right, hM.adjoint_eq]
    change 0 ≤ (⟪x, M x⟫_ℂ - (c : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ)).re
    rw [Complex.sub_re, ← Complex.ofReal_mul, Complex.ofReal_re]
    linarith [hq x]

/-- If `M` is self-adjoint and `M - (c : ℂ) • 1` is positive semi-definite on a nontrivial
Hilbert space `H`, then `c ≤ sInf (Complex.re '' spectrum ℂ M)`. -/
private theorem le_sInf_re_spectrum_of_isPositive [Nontrivial H] {M : H →L[ℂ] H}
    (hM : IsSelfAdjoint M) {c : ℝ}
    (hpos : (M - (c : ℂ) • (1 : H →L[ℂ] H)).IsPositive) :
    c ≤ sInf (Complex.re '' spectrum ℂ M) := by
  have hquad := (isPositive_sub_real_smul_one_iff hM c).mp hpos
  have hne : (Complex.re '' spectrum ℂ M).Nonempty := (spectrum.nonempty M).image _
  refine le_csInf hne ?_
  rintro _ ⟨μ, hμ_sp, rfl⟩
  by_contra hlt
  push Not at hlt
  have hδ : 0 < c - μ.re := sub_pos.mpr hlt
  have hbd : ∀ T : H →L[ℂ] H, (∀ x : H, (c - μ.re) * ‖x‖ ^ 2 ≤ (⟪x, T x⟫_ℂ).re) →
      ∀ x : H, (c - μ.re) * ‖x‖ ≤ ‖T x‖ := by
    intro T hT x
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have h1 : (c - μ.re) * ‖x‖ ^ 2 ≤ ‖x‖ * ‖T x‖ :=
        (hT x).trans ((Complex.re_le_norm _).trans (norm_inner_le_norm x (T x)))
      have h2 : ‖x‖ * ((c - μ.re) * ‖x‖) ≤ ‖x‖ * ‖T x‖ := by
        linarith [show ‖x‖ ^ 2 = ‖x‖ * ‖x‖ by ring]
      exact (mul_le_mul_iff_right₀ hx_pos).mp h2
  let S : H →L[ℂ] H := algebraMap ℂ (H →L[ℂ] H) μ - M
  have hS_quad : ∀ x : H, (c - μ.re) * ‖x‖ ^ 2 ≤ (⟪x, (-S) x⟫_ℂ).re := by
    intro x
    have hneg : (-S) x = M x - μ • x := by
      simp [S, Algebra.algebraMap_eq_smul_one]
    rw [hneg, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
      Complex.sub_re]
    change (c - μ.re) * ‖x‖ ^ 2 ≤ (⟪x, M x⟫_ℂ).re - (μ * ((‖x‖ ^ 2 : ℝ) : ℂ)).re
    have hre : (μ * ((‖x‖ ^ 2 : ℝ) : ℂ)).re = μ.re * ‖x‖ ^ 2 := by
      rw [mul_comm, Complex.re_ofReal_mul, mul_comm]
    rw [hre]
    nlinarith [hquad x]
  have hS_bound : ∀ x : H, (c - μ.re) * ‖x‖ ≤ ‖S x‖ := fun x ↦ by
    simpa [norm_neg] using hbd (-S) hS_quad x
  have hS_inj : Function.Injective S := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h0 := hS_bound x
    rw [hx, norm_zero] at h0
    exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right h0 hδ)
  have hS_anti : AntilipschitzWith (Real.toNNReal (c - μ.re)⁻¹) S :=
    AntilipschitzWith.of_le_mul_dist fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      rw [Real.coe_toNNReal _ (inv_nonneg.mpr hδ.le)]
      exact (le_inv_mul_iff₀ hδ).mpr (hS_bound (x - y))
  have hS_closed : IsClosed (Set.range S) :=
    hS_anti.isClosed_range S.uniformContinuous
  have hS_adj_bound : ∀ x : H, (c - μ.re) * ‖x‖ ≤ ‖S.adjoint x‖ := by
    intro x
    have h := hbd (-S.adjoint) (fun y ↦ ?_) x
    · simpa [norm_neg] using h
    · have hadj : S.adjoint = algebraMap ℂ (H →L[ℂ] H) (star μ) - M := by
        rw [← ContinuousLinearMap.star_eq_adjoint]
        simp only [S, Algebra.algebraMap_eq_smul_one, star_sub, star_smul, star_one, hM.star_eq]
      have hneg : (-S.adjoint) y = M y - star μ • y := by
        rw [neg_apply, hadj, sub_apply,
          Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self]
        abel
      rw [hneg, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
        Complex.sub_re]
      change (c - μ.re) * ‖y‖ ^ 2 ≤ (⟪y, M y⟫_ℂ).re - (star μ * ((‖y‖ ^ 2 : ℝ) : ℂ)).re
      have hre : (star μ * ((‖y‖ ^ 2 : ℝ) : ℂ)).re = μ.re * ‖y‖ ^ 2 := by
        rw [mul_comm, Complex.re_ofReal_mul, Complex.star_def, Complex.conj_re, mul_comm]
      rw [hre]
      nlinarith [hquad y]
  have hS_adj_inj : Function.Injective S.adjoint := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h0 := hS_adj_bound x
    rw [hx, norm_zero] at h0
    exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right h0 hδ)
  have hS_dense : DenseRange S := by
    change Dense ((LinearMap.range S.toLinearMap : Submodule ℂ H) : Set H)
    have horth : (LinearMap.range S.toLinearMap).topologicalClosureᗮ = ⊥ := by
      refine eq_bot_iff.mpr fun x hx ↦ ?_
      rw [Submodule.mem_bot]
      apply hS_adj_inj
      rw [map_zero]
      apply ext_inner_left ℂ
      intro y
      rw [ContinuousLinearMap.adjoint_inner_right, inner_zero_right]
      exact hx (S y) (Submodule.le_topologicalClosure _ ⟨y, rfl⟩)
    have htop : (LinearMap.range S.toLinearMap).topologicalClosure = ⊤ :=
      Submodule.orthogonal_eq_bot_iff.mp horth
    exact Submodule.dense_iff_topologicalClosure_eq_top.mpr htop
  have hS_surj : Function.Surjective S := by
    rw [← Set.range_eq_univ, ← hS_closed.closure_eq, hS_dense.closure_range]
  let leq : H ≃ₗ[ℂ] H := LinearEquiv.ofBijective S.toLinearMap ⟨hS_inj, hS_surj⟩
  let e : H ≃L[ℂ] H :=
    leq.toContinuousLinearEquivOfBounds
      ‖S‖ (c - μ.re)⁻¹ (fun x ↦ S.le_opNorm x) fun x ↦ by
        have h1 := hS_bound (leq.symm x)
        have h2 : S (leq.symm x) = x := leq.apply_symm_apply x
        rw [h2] at h1
        exact (le_inv_mul_iff₀ hδ).mpr h1
  have hu : IsUnit S := ⟨⟨S, e.symm.toContinuousLinearMap,
    by ext x; exact e.apply_symm_apply x, by ext x; exact e.symm_apply_apply x⟩, rfl⟩
  exact hμ_sp (spectrum.mem_resolventSet_iff.mpr hu)

omit [CompleteSpace H] in
/-- Resolvent-parameterization identity: for $\sigma_0 \in \rho(A)$ and $x = (\sigma_0 I - A) y$,
$y = (\sigma_0 I - A)^{-1} x$. -/
private theorem resolvent_apply_sub_smul_one_sub {A : H →L[ℂ] H} {σ₀ : ℂ}
    (hσ₀ : σ₀ ∈ resolventSet ℂ A) (y : H) :
    resolvent A σ₀ ((σ₀ • (1 : H →L[ℂ] H) - A) y) = y := by
  have hu : IsUnit (algebraMap ℂ (H →L[ℂ] H) σ₀ - A) := spectrum.mem_resolventSet_iff.mp hσ₀
  have hmul : resolvent A σ₀ * (algebraMap ℂ (H →L[ℂ] H) σ₀ - A) = 1 :=
    Ring.inverse_mul_cancel _ hu
  have happ := congrArg (fun T : H →L[ℂ] H ↦ T y) hmul
  simpa [Algebra.algebraMap_eq_smul_one] using happ

omit [CompleteSpace H] in
/-- Surjectivity of $y \mapsto (\sigma_0 I - A) y$ when $\sigma_0 \in \rho(A)$. -/
private theorem exists_sub_smul_one_sub_eq {A : H →L[ℂ] H} {σ₀ : ℂ}
    (hσ₀ : σ₀ ∈ resolventSet ℂ A) (x : H) :
    ∃ y : H, (σ₀ • (1 : H →L[ℂ] H) - A) y = x := by
  refine ⟨resolvent A σ₀ x, ?_⟩
  have hu : IsUnit (algebraMap ℂ (H →L[ℂ] H) σ₀ - A) := spectrum.mem_resolventSet_iff.mp hσ₀
  have hmul : (algebraMap ℂ (H →L[ℂ] H) σ₀ - A) * resolvent A σ₀ = 1 :=
    Ring.mul_inverse_cancel _ hu
  have happ := congrArg (fun T : H →L[ℂ] H ↦ T x) hmul
  simpa [Algebra.algebraMap_eq_smul_one] using happ

/-- Quadratic form of $\mu(\sigma_0, A)$ evaluated at $x = (\sigma_0 I - A) y$ for
$\sigma_0 \in \rho(A)$ and $\nu_0 = \sigma_0' / i$. -/
private theorem re_inner_doubleLayerKernel_apply_sub {A : H →L[ℂ] H} {σ₀ σ₀' : ℂ}
    (hσ₀ : σ₀ ∈ resolventSet ℂ A) (y : H) :
    (⟪(σ₀ • (1 : H →L[ℂ] H) - A) y,
      A.operatorDoubleLayerKernel σ₀ (σ₀' / Complex.I) ((σ₀ • (1 : H →L[ℂ] H) - A) y)⟫_ℂ).re =
      (1 / Real.pi) *
        ((σ₀' / Complex.I) * star ⟪y, (σ₀ • (1 : H →L[ℂ] H) - A) y⟫_ℂ).re := by
  let x := (σ₀ • (1 : H →L[ℂ] H) - A) y
  have hy : resolvent A σ₀ x = y := resolvent_apply_sub_smul_one_sub hσ₀ y
  change (⟪x, A.operatorDoubleLayerKernel σ₀ (σ₀' / Complex.I) x⟫_ℂ).re =
    (1 / Real.pi) * ((σ₀' / Complex.I) * star ⟪y, x⟫_ℂ).re
  rw [A.re_inner_operatorDoubleLayerKernel_eq (σ₀' / Complex.I) hσ₀ x, hy]
  congr 2
  have hx_eq : x = σ₀ • y - A y := by simp [x]
  rw [hx_eq, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K]

/-- **Lemma 2, part (1) (Operator positivity)**: if $\sigma_0 \notin \mathrm{Sp}(A)$ and
$W(A) \subseteq \Pi_0$, then $\mu(\sigma_0, A) \succeq 0$. -/
theorem ContinuousLinearMap.doubleLayerKernel_isPositive_of_numericalRange_subset
    (A : H →L[ℂ] H) {σ₀ σ₀' : ℂ} (hσ₀ : σ₀ ∉ spectrum ℂ A)
    (hW : A.numericalRange ⊆ Complex.outwardHalfPlane σ₀ σ₀') :
    (A.operatorDoubleLayerKernel σ₀ (σ₀' / Complex.I)).IsPositive := by
  have hres : σ₀ ∈ resolventSet ℂ A := spectrum.notMem_iff.mp hσ₀
  rw [ContinuousLinearMap.isPositive_def']
  refine ⟨A.isSelfAdjoint_operatorDoubleLayerKernel σ₀ (σ₀' / Complex.I), fun x ↦ ?_⟩
  obtain ⟨y, rfl⟩ := exists_sub_smul_one_sub_eq hres x
  rw [ContinuousLinearMap.reApplyInnerSelf_apply]
  have hsym : ⟪A.operatorDoubleLayerKernel σ₀ (σ₀' / Complex.I) ((σ₀ • (1 : H →L[ℂ] H) - A) y),
      (σ₀ • (1 : H →L[ℂ] H) - A) y⟫_ℂ =
    ⟪(σ₀ • (1 : H →L[ℂ] H) - A) y,
      A.operatorDoubleLayerKernel σ₀ (σ₀' / Complex.I) ((σ₀ • (1 : H →L[ℂ] H) - A) y)⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right,
      (A.isSelfAdjoint_operatorDoubleLayerKernel σ₀ (σ₀' / Complex.I)).adjoint_eq]
  rw [hsym]
  change 0 ≤ (⟪(σ₀ • (1 : H →L[ℂ] H) - A) y,
    A.operatorDoubleLayerKernel σ₀ (σ₀' / Complex.I) ((σ₀ • (1 : H →L[ℂ] H) - A) y)⟫_ℂ).re
  rw [re_inner_doubleLayerKernel_apply_sub hres y]
  rcases eq_or_ne y 0 with rfl | hy0
  · simp
  · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    let u : H := ((‖y‖⁻¹ : ℝ) : ℂ) • y
    have hu_norm : ‖u‖ = 1 := by
      dsimp only [u]
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hy_pos),
        inv_mul_cancel₀ hy_pos.ne']
    have hu_mem : ⟪u, A u⟫_ℂ ∈ Complex.outwardHalfPlane σ₀ σ₀' :=
      hW (A.inner_apply_self_mem_numericalRange hu_norm)
    rw [Complex.mem_outwardHalfPlane_iff_re_outwardNormal] at hu_mem
    have hy_u : y = ((‖y‖ : ℝ) : ℂ) • u := by
      dsimp only [u]
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hy_pos.ne', Complex.ofReal_one, one_smul]
    have hscale : ⟪y, (σ₀ • (1 : H →L[ℂ] H) - A) y⟫_ℂ =
        ((‖y‖ ^ 2 : ℝ) : ℂ) * (σ₀ - ⟪u, A u⟫_ℂ) := by
      conv_lhs => rw [hy_u]
      rw [map_smul, inner_smul_left, inner_smul_right, sub_apply,
        smul_apply, one_apply_eq_self, inner_sub_right,
        inner_smul_right, inner_self_eq_norm_sq_to_K, hu_norm, Complex.conj_ofReal]
      push_cast; ring
    rw [hscale, star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
    have hre_scale : ((σ₀' / Complex.I) *
        (star (σ₀ - ⟪u, A u⟫_ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ))).re =
        ‖y‖ ^ 2 * ((σ₀' / Complex.I) * star (σ₀ - ⟪u, A u⟫_ℂ)).re := by
      have hc : (σ₀' / Complex.I) * (star (σ₀ - ⟪u, A u⟫_ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ)) =
          ((‖y‖ ^ 2 : ℝ) : ℂ) * ((σ₀' / Complex.I) * star (σ₀ - ⟪u, A u⟫_ℂ)) := by ring
      rw [hc, Complex.re_ofReal_mul]
    rw [hre_scale]
    positivity

/-- **Lemma 2, part (1) (Nonnegativity of $\lambda_{\min}$)**: if $[Nontrivial H]$,
$\sigma_0 \notin \mathrm{Sp}(A)$, and $W(A) \subseteq \Pi_0$, then $\lambda_{\min} \ge 0$. -/
theorem ContinuousLinearMap.le_minSpectrumDoubleLayerKernel_of_numericalRange_subset
    [Nontrivial H] (A : H →L[ℂ] H) {σ₀ σ₀' : ℂ} (hσ₀ : σ₀ ∉ spectrum ℂ A)
    (hW : A.numericalRange ⊆ Complex.outwardHalfPlane σ₀ σ₀') :
    0 ≤ ContinuousLinearMap.minSpectrumDoubleLayerKernel A σ₀ σ₀' := by
  have hpos :=
    ContinuousLinearMap.doubleLayerKernel_isPositive_of_numericalRange_subset A hσ₀ hW
  have hsub : A.operatorDoubleLayerKernel σ₀ (σ₀' / Complex.I) - (0 : ℂ) • (1 : H →L[ℂ] H) =
      A.operatorDoubleLayerKernel σ₀ (σ₀' / Complex.I) := by simp
  rw [ContinuousLinearMap.minSpectrumDoubleLayerKernel_def]
  exact le_sInf_re_spectrum_of_isPositive
    (A.isSelfAdjoint_operatorDoubleLayerKernel σ₀ (σ₀' / Complex.I))
    (by simpa [hsub] using hpos)

/-- **Lemma 2, part (1) (Sharpness at boundary points)**: if $[Nontrivial H]$,
$\sigma_0 \notin \mathrm{Sp}(A)$, $W(A) \subseteq \Pi_0$, and $\sigma_0 \in \partial W(A)$, then
$\lambda_{\min} = 0$. -/
theorem ContinuousLinearMap.minSpectrumDoubleLayerKernel_eq_zero_of_mem_frontier
    [Nontrivial H] (A : H →L[ℂ] H) {σ₀ σ₀' : ℂ} (hσ₀ : σ₀ ∉ spectrum ℂ A)
    (hW : A.numericalRange ⊆ Complex.outwardHalfPlane σ₀ σ₀')
    (hfr : σ₀ ∈ frontier A.numericalRange) :
    ContinuousLinearMap.minSpectrumDoubleLayerKernel A σ₀ σ₀' = 0 := by
  apply le_antisymm _
    (ContinuousLinearMap.le_minSpectrumDoubleLayerKernel_of_numericalRange_subset A hσ₀ hW)
  let M := A.operatorDoubleLayerKernel σ₀ (σ₀' / Complex.I)
  have hM_sa : IsSelfAdjoint M := A.isSelfAdjoint_operatorDoubleLayerKernel σ₀ (σ₀' / Complex.I)
  have hM_pos : M.IsPositive :=
    ContinuousLinearMap.doubleLayerKernel_isPositive_of_numericalRange_subset A hσ₀ hW
  have hres : σ₀ ∈ resolventSet ℂ A := spectrum.notMem_iff.mp hσ₀
  have h0_sp : (0 : ℂ) ∈ spectrum ℂ M := by
    by_contra h0_not
    have hu : IsUnit (algebraMap ℂ (H →L[ℂ] H) 0 - M) :=
      spectrum.mem_resolventSet_iff.mp (spectrum.notMem_iff.mp h0_not)
    have hM_unit : IsUnit M := by
      have hneg : IsUnit (-M) := by simpa using hu
      simpa using hneg.neg
    obtain ⟨uM, huM⟩ := hM_unit
    let C₁ : ℝ := max ‖(↑uM⁻¹ : H →L[ℂ] H)‖ 1
    have hC₁ : 0 < C₁ := lt_max_of_lt_right zero_lt_one
    have hM_lower : ∀ z : H, ‖z‖ ≤ C₁ * ‖M z‖ := by
      intro z
      have hz : z = (↑uM⁻¹ : H →L[ℂ] H) (M z) := by
        have h1 : (↑uM⁻¹ : H →L[ℂ] H) * M = 1 := by rw [← huM]; exact Units.inv_mul uM
        calc z = (1 : H →L[ℂ] H) z := rfl
          _ = ((↑uM⁻¹ : H →L[ℂ] H) * M) z := by rw [h1]
          _ = (↑uM⁻¹ : H →L[ℂ] H) (M z) := rfl
      calc ‖z‖ = ‖(↑uM⁻¹ : H →L[ℂ] H) (M z)‖ := by conv_lhs => rw [hz]
        _ ≤ ‖(↑uM⁻¹ : H →L[ℂ] H)‖ * ‖M z‖ := (↑uM⁻¹ : H →L[ℂ] H).le_opNorm (M z)
        _ ≤ C₁ * ‖M z‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    let C₂ : ℝ := max ‖resolvent A σ₀‖ 1
    have hC₂ : 0 < C₂ := lt_max_of_lt_right zero_lt_one
    let ε : ℝ := Real.pi / (2 * (‖σ₀' / Complex.I‖ + 1) * C₁ ^ 2 * (‖M‖ + 1) * C₂ ^ 2)
    have hε : 0 < ε := by positivity
    obtain ⟨w, hwW, hdist⟩ := Metric.mem_closure_iff.mp hfr.1 ε hε
    obtain ⟨u, hu1, rfl⟩ := A.mem_numericalRange_iff.mp hwW
    let x : H := (σ₀ • (1 : H →L[ℂ] H) - A) u
    have hu_eq : resolvent A σ₀ x = u := resolvent_apply_sub_smul_one_sub hres u
    have hx_lower : 1 ≤ C₂ * ‖x‖ := by
      calc (1 : ℝ) = ‖u‖ := hu1.symm
        _ = ‖resolvent A σ₀ x‖ := by rw [hu_eq]
        _ ≤ ‖resolvent A σ₀‖ * ‖x‖ := (resolvent A σ₀).le_opNorm x
        _ ≤ C₂ * ‖x‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    have hquad_le : (⟪x, M x⟫_ℂ).re ≤ (1 / Real.pi) * (‖σ₀' / Complex.I‖ * ε) := by
      rw [re_inner_doubleLayerKernel_apply_sub hres u]
      have hinner_eq : ⟪u, (σ₀ • (1 : H →L[ℂ] H) - A) u⟫_ℂ = σ₀ - ⟪u, A u⟫_ℂ := by
        rw [sub_apply, smul_apply, one_apply_eq_self, inner_sub_right,
          inner_smul_right, inner_self_eq_norm_sq_to_K, hu1]
        simp
      rw [hinner_eq]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [dist_eq_norm] at hdist
      calc ((σ₀' / Complex.I) * star (σ₀ - ⟪u, A u⟫_ℂ)).re
          ≤ ‖(σ₀' / Complex.I) * star (σ₀ - ⟪u, A u⟫_ℂ)‖ := Complex.re_le_norm _
        _ = ‖σ₀' / Complex.I‖ * ‖σ₀ - ⟪u, A u⟫_ℂ‖ := by rw [norm_mul, norm_star]
        _ ≤ ‖σ₀' / Complex.I‖ * ε :=
            mul_le_mul_of_nonneg_left hdist.le (norm_nonneg _)
    have hMx_sq : ‖M x‖ ^ 2 ≤ (‖M‖ + 1) * (⟪x, M x⟫_ℂ).re := by
      let c : ℝ := ‖M‖ + 1
      have hc_pos : 0 < c := by positivity
      have hcs := ContinuousLinearMap.two_mul_norm_inner_le_re_inner_add hM_pos (M x) ((c : ℂ) • x)
      have hlhs : 2 * ‖⟪M x, M ((c : ℂ) • x)⟫_ℂ‖ = 2 * c * ‖M x‖ ^ 2 := by
        rw [map_smul, inner_smul_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hc_pos, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
          abs_of_nonneg (norm_nonneg _)]
        ring
      have hMMx : (⟪M x, M (M x)⟫_ℂ).re ≤ c * ‖M x‖ ^ 2 := by
        calc (⟪M x, M (M x)⟫_ℂ).re
            ≤ ‖⟪M x, M (M x)⟫_ℂ‖ := Complex.re_le_norm _
          _ ≤ ‖M x‖ * ‖M (M x)‖ := norm_inner_le_norm _ _
          _ ≤ ‖M x‖ * (‖M‖ * ‖M x‖) :=
              mul_le_mul_of_nonneg_left (M.le_opNorm _) (norm_nonneg _)
          _ = ‖M‖ * ‖M x‖ ^ 2 := by ring
          _ ≤ c * ‖M x‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (by dsimp only [c]; linarith) (sq_nonneg _)
      have hcx : (⟪(c : ℂ) • x, M ((c : ℂ) • x)⟫_ℂ).re = c ^ 2 * (⟪x, M x⟫_ℂ).re := by
        rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
        have h1 : (c : ℂ) * ((c : ℂ) * ⟪x, M x⟫_ℂ) = ((c ^ 2 : ℝ) : ℂ) * ⟪x, M x⟫_ℂ := by
          push_cast; ring
        rw [h1, Complex.re_ofReal_mul]
      rw [hlhs, hcx] at hcs
      have h2 : c * ‖M x‖ ^ 2 ≤ c * (c * (⟪x, M x⟫_ℂ).re) := by linarith
      exact (mul_le_mul_iff_right₀ hc_pos).mp h2
    have h1_le : (1 : ℝ) ≤ C₂ ^ 2 * C₁ ^ 2 * ‖M x‖ ^ 2 := by
      have h1 : (1 : ℝ) ≤ (C₂ * (C₁ * ‖M x‖)) ^ 2 := by
        have h1a : 1 ≤ C₂ * (C₁ * ‖M x‖) :=
          hx_lower.trans (mul_le_mul_of_nonneg_left (hM_lower x) hC₂.le)
        nlinarith
      linarith [show (C₂ * (C₁ * ‖M x‖)) ^ 2 = C₂ ^ 2 * C₁ ^ 2 * ‖M x‖ ^ 2 by ring]
    have h_lt : C₂ ^ 2 * C₁ ^ 2 * ((‖M‖ + 1) * ((1 / Real.pi) * (‖σ₀' / Complex.I‖ * ε))) < 1 := by
      dsimp only [ε]
      have hden_pos : 0 < 2 * (‖σ₀' / Complex.I‖ + 1) * C₁ ^ 2 * (‖M‖ + 1) * C₂ ^ 2 := by positivity
      have hsimpl : C₂ ^ 2 * C₁ ^ 2 * ((‖M‖ + 1) * ((1 / Real.pi) *
          (‖σ₀' / Complex.I‖ * (Real.pi / (2 * (‖σ₀' / Complex.I‖ + 1) *
            C₁ ^ 2 * (‖M‖ + 1) * C₂ ^ 2))))) =
          ‖σ₀' / Complex.I‖ / (2 * (‖σ₀' / Complex.I‖ + 1)) := by
        field_simp [Real.pi_ne_zero, hden_pos.ne']
      rw [hsimpl, div_lt_one (by positivity)]
      linarith [norm_nonneg (σ₀' / Complex.I)]
    have hprod_le : C₂ ^ 2 * C₁ ^ 2 * ‖M x‖ ^ 2 ≤
        C₂ ^ 2 * C₁ ^ 2 * ((‖M‖ + 1) * ((1 / Real.pi) * (‖σ₀' / Complex.I‖ * ε))) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact hMx_sq.trans (mul_le_mul_of_nonneg_left hquad_le (by positivity))
    linarith
  have hsp_bdd : BddBelow (Complex.re '' spectrum ℂ M) :=
    ((spectrum.isCompact M).image Complex.continuous_re).bddBelow
  exact csInf_le hsp_bdd ⟨0, h0_sp, rfl⟩

private lemma norm_div_I_and_mul_star {σ₀' : ℂ} (hσ₀' : ‖σ₀'‖ = 1) :
    ‖σ₀' / Complex.I‖ = 1 ∧ (σ₀' / Complex.I) * star (σ₀' / Complex.I) = 1 := by
  have hn : ‖σ₀' / Complex.I‖ = 1 := by rw [norm_div, hσ₀', Complex.norm_I, div_one]
  refine ⟨hn, ?_⟩
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; simp

/-- **Lemma 2, part (2) (Operator positivity)**: if $\sigma_0 \notin \mathrm{Sp}(A)$,
$|\sigma_0'| = 1$, $|\sigma_0 - \xi| = R$, $\{z : |z - \xi| \le R\} \subseteq \Pi_0$, and
$\|A - \xi I\| \le R$, then $0 < R$ and $\mu(\sigma_0, A) - \frac{1}{2\pi R} I \succeq 0$. -/
theorem ContinuousLinearMap.doubleLayerKernel_sub_inv_two_pi_mul_isPositive
    [Nontrivial H] (A : H →L[ℂ] H) {σ₀ σ₀' ξ : ℂ} {R : ℝ} (hσ₀ : σ₀ ∉ spectrum ℂ A)
    (hσ₀' : ‖σ₀'‖ = 1) (hR : ‖σ₀ - ξ‖ = R)
    (hdisk : Metric.closedBall ξ R ⊆ Complex.outwardHalfPlane σ₀ σ₀')
    (hA : ‖A - ξ • (1 : H →L[ℂ] H)‖ ≤ R) :
    0 < R ∧
      (A.operatorDoubleLayerKernel σ₀ (σ₀' / Complex.I) -
        (((2 * Real.pi * R)⁻¹ : ℝ) : ℂ) • (1 : H →L[ℂ] H)).IsPositive := by
  have hR_nn : 0 ≤ R := hR ▸ norm_nonneg _
  have hR_pos : 0 < R := by
    rcases hR_nn.eq_or_lt with rfl | hpos
    · have hσξ : σ₀ = ξ := sub_eq_zero.mp (norm_le_zero_iff.mp hR.le)
      have hAξ : A = ξ • (1 : H →L[ℂ] H) := sub_eq_zero.mp (norm_le_zero_iff.mp hA)
      subst hσξ hAξ
      exfalso
      apply hσ₀
      rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, sub_self]
      rintro ⟨u, hu⟩
      have h01 : (0 : H →L[ℂ] H) = 1 := by
        calc (0 : H →L[ℂ] H) = (0 : H →L[ℂ] H) * (↑(u⁻¹) : H →L[ℂ] H) := (zero_mul _).symm
          _ = (↑u : H →L[ℂ] H) * (↑(u⁻¹) : H →L[ℂ] H) := by rw [hu]
          _ = 1 := Units.mul_inv u
      exact one_ne_zero h01.symm
    · exact hpos
  let ν₀ : ℂ := σ₀' / Complex.I
  obtain ⟨hν₀_norm, hνν⟩ := norm_div_I_and_mul_star hσ₀'
  have hν_star : star ν₀ * ν₀ = 1 := by rw [mul_comm, hνν]
  have hdir : σ₀ - ξ = (R : ℂ) * ν₀ := by
    let w : ℂ := ξ + (R : ℂ) * ν₀
    have hw_ball : w ∈ Metric.closedBall ξ R := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR_pos, hν₀_norm, mul_one]
    have hw_hp := hdisk hw_ball
    rw [Complex.mem_outwardHalfPlane_iff_re_outwardNormal] at hw_hp
    have hcalc : ν₀ * star (σ₀ - w) = ν₀ * star (σ₀ - ξ) - (R : ℂ) := by
      have hw_sub : σ₀ - w = (σ₀ - ξ) - (R : ℂ) * ν₀ := by dsimp only [w]; ring
      rw [hw_sub, star_sub, star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def,
        mul_sub]
      have hterm : ν₀ * (star ν₀ * (R : ℂ)) = (R : ℂ) := by
        rw [← mul_assoc, hνν, one_mul]
      rw [hterm]
    rw [hcalc, sub_re, Complex.ofReal_re] at hw_hp
    let z : ℂ := ν₀ * star (σ₀ - ξ)
    have hz_norm : ‖z‖ = R := by
      dsimp only [z]; rw [norm_mul, norm_star, hν₀_norm, one_mul, hR]
    have hz_sq : z.re ^ 2 + z.im ^ 2 = R ^ 2 := by
      have h1 : Complex.normSq z = R ^ 2 := by rw [Complex.normSq_eq_norm_sq, hz_norm]
      rw [Complex.normSq_apply] at h1
      nlinarith
    have hz_re : z.re = R := by nlinarith [sq_nonneg z.im]
    have hz_im : z.im = 0 := by nlinarith [sq_nonneg z.im]
    have hz_eq : z = (R : ℂ) := Complex.ext hz_re hz_im
    have hstar_sub : star (σ₀ - ξ) = (R : ℂ) * star ν₀ := by
      calc star (σ₀ - ξ) = (star ν₀ * ν₀) * star (σ₀ - ξ) := by rw [hν_star, one_mul]
        _ = star ν₀ * z := by dsimp only [z]; ring
        _ = (R : ℂ) * star ν₀ := by rw [hz_eq]; ring
    simpa [star_mul, star_star, Complex.star_def, Complex.conj_ofReal, mul_comm] using
      congrArg star hstar_sub
  refine ⟨hR_pos, ?_⟩
  rw [isPositive_sub_real_smul_one_iff
    (A.isSelfAdjoint_operatorDoubleLayerKernel σ₀ (σ₀' / Complex.I))]
  have hres : σ₀ ∈ resolventSet ℂ A := spectrum.notMem_iff.mp hσ₀
  intro x
  obtain ⟨y, rfl⟩ := exists_sub_smul_one_sub_eq hres x
  rw [re_inner_doubleLayerKernel_apply_sub hres y]
  let B : H →L[ℂ] H := A - ξ • (1 : H →L[ℂ] H)
  let u : H := ((R : ℂ) * ν₀) • y
  have hsub_eq : (σ₀ • (1 : H →L[ℂ] H) - A) y = u - B y := by
    dsimp only [u, B]
    rw [sub_apply, smul_apply, one_apply_eq_self,
      sub_apply, smul_apply, one_apply_eq_self, ← hdir, sub_smul]
    abel
  have hu_norm_sq : ‖u‖ ^ 2 = R ^ 2 * ‖y‖ ^ 2 := by
    dsimp only [u]
    rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR_pos,
      hν₀_norm, mul_one]
    ring
  have hBy_norm_sq : ‖B y‖ ^ 2 ≤ R ^ 2 * ‖y‖ ^ 2 := by
    have h1 : ‖B y‖ ≤ R * ‖y‖ :=
      (B.le_opNorm y).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg y))
    nlinarith [norm_nonneg (B y)]
  have hinner_yu : ν₀ * star ⟪y, u⟫_ℂ = ((R * ‖y‖ ^ 2 : ℝ) : ℂ) := by
    dsimp only [u]
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K,
      Complex.star_def, map_mul, map_mul, map_pow, Complex.conj_ofReal, RCLike.conj_ofReal,
      ← Complex.star_def]
    calc ν₀ * ((R : ℂ) * star ν₀ * (‖y‖ : ℂ) ^ 2)
        = (ν₀ * star ν₀) * ((R : ℂ) * (‖y‖ : ℂ) ^ 2) := by ring
      _ = ((R * ‖y‖ ^ 2 : ℝ) : ℂ) := by rw [hνν, one_mul]; push_cast; ring
  have hnorm_sub : ‖u - B y‖ ^ 2 =
      2 * R ^ 2 * ‖y‖ ^ 2 - 2 * R * (ν₀ * star ⟪y, B y⟫_ℂ).re + ‖B y‖ ^ 2 - R ^ 2 * ‖y‖ ^ 2 := by
    rw [@norm_sub_sq ℂ H _ _ _, hu_norm_sq]
    have hinner_uB : RCLike.re ⟪u, B y⟫_ℂ = R * (ν₀ * star ⟪y, B y⟫_ℂ).re := by
      dsimp only [u]
      rw [inner_smul_left]
      change (((starRingEnd ℂ) ((R : ℂ) * ν₀) * ⟪y, B y⟫_ℂ).re) = R * (ν₀ * star ⟪y, B y⟫_ℂ).re
      rw [map_mul, Complex.conj_ofReal, mul_assoc, Complex.re_ofReal_mul]
      have hconj_eq : ((starRingEnd ℂ) ν₀ * ⟪y, B y⟫_ℂ).re = (ν₀ * star ⟪y, B y⟫_ℂ).re := by
        rw [← Complex.conj_re, map_mul, Complex.conj_conj]; rfl
      rw [hconj_eq]
    rw [hinner_uB]
    ring
  have hquad_uB : (ν₀ * star ⟪y, u - B y⟫_ℂ).re =
      R * ‖y‖ ^ 2 - (ν₀ * star ⟪y, B y⟫_ℂ).re := by
    rw [inner_sub_right, star_sub, mul_sub, sub_re, hinner_yu, Complex.ofReal_re]
  rw [hsub_eq, hquad_uB]
  change (2 * Real.pi * R)⁻¹ * ‖u - B y‖ ^ 2 ≤
    (1 / Real.pi) * (R * ‖y‖ ^ 2 - (ν₀ * star ⟪y, B y⟫_ℂ).re)
  have h2piR : 0 < 2 * Real.pi * R := by positivity
  rw [inv_mul_le_iff₀ h2piR]
  have hsimpl : (2 * Real.pi * R) * ((1 / Real.pi) * (R * ‖y‖ ^ 2 - (ν₀ * star ⟪y, B y⟫_ℂ).re)) =
      2 * R ^ 2 * ‖y‖ ^ 2 - 2 * R * (ν₀ * star ⟪y, B y⟫_ℂ).re := by
    field_simp [Real.pi_ne_zero]
  rw [hsimpl, hnorm_sub]
  linarith

/-- **Lemma 2, part (2) (Spectral lower bound)**: if $[Nontrivial H]$,
$\sigma_0 \notin \mathrm{Sp}(A)$, $|\sigma_0'| = 1$, $|\sigma_0 - \xi| = R$,
$\{z : |z - \xi| \le R\} \subseteq \Pi_0$, and $\|A - \xi I\| \le R$, then
$\lambda_{\min} \ge \frac{1}{2\pi R}$. -/
theorem ContinuousLinearMap.le_minSpectrumDoubleLayerKernel_of_norm_sub_le
    [Nontrivial H] (A : H →L[ℂ] H) {σ₀ σ₀' ξ : ℂ} {R : ℝ} (hσ₀ : σ₀ ∉ spectrum ℂ A)
    (hσ₀' : ‖σ₀'‖ = 1) (hR : ‖σ₀ - ξ‖ = R)
    (hdisk : Metric.closedBall ξ R ⊆ Complex.outwardHalfPlane σ₀ σ₀')
    (hA : ‖A - ξ • (1 : H →L[ℂ] H)‖ ≤ R) :
    (2 * Real.pi * R)⁻¹ ≤ ContinuousLinearMap.minSpectrumDoubleLayerKernel A σ₀ σ₀' := by
  obtain ⟨_, hpos⟩ :=
    ContinuousLinearMap.doubleLayerKernel_sub_inv_two_pi_mul_isPositive A hσ₀ hσ₀' hR hdisk hA
  rw [ContinuousLinearMap.minSpectrumDoubleLayerKernel_def]
  exact le_sInf_re_spectrum_of_isPositive
    (A.isSelfAdjoint_operatorDoubleLayerKernel σ₀ (σ₀' / Complex.I)) hpos

/-- **Lemma 2, part (3) (Operator positivity)**: if $\sigma_0 \notin \mathrm{Sp}(A)$,
$|\sigma_0'| = 1$, $\xi \in \rho(A)$, $\sigma_0 - \xi = i r_1 \sigma_0'$, $0 < r_1$, and
$r_1 \|(A - \xi I)^{-1}\| \le 1$, then $\mu(\sigma_0, A) + \frac{1}{2\pi r_1} I \succeq 0$. -/
theorem ContinuousLinearMap.doubleLayerKernel_add_inv_two_pi_mul_isPositive
    (A : H →L[ℂ] H) {σ₀ σ₀' ξ : ℂ} {r₁ : ℝ} (hσ₀ : σ₀ ∉ spectrum ℂ A)
    (hσ₀' : ‖σ₀'‖ = 1) (hξ : ξ ∈ resolventSet ℂ A)
    (hdir : σ₀ - ξ = Complex.I * (r₁ : ℂ) * σ₀') (hr₁ : 0 < r₁)
    (hnorm : r₁ * ‖resolvent A ξ‖ ≤ 1) :
    (A.operatorDoubleLayerKernel σ₀ (σ₀' / Complex.I) +
      (((2 * Real.pi * r₁)⁻¹ : ℝ) : ℂ) • (1 : H →L[ℂ] H)).IsPositive := by
  have hsub_eq_pos :
      A.operatorDoubleLayerKernel σ₀ (σ₀' / Complex.I) +
        (((2 * Real.pi * r₁)⁻¹ : ℝ) : ℂ) • (1 : H →L[ℂ] H) =
      A.operatorDoubleLayerKernel σ₀ (σ₀' / Complex.I) -
        (((-(2 * Real.pi * r₁)⁻¹ : ℝ) : ℂ)) • (1 : H →L[ℂ] H) := by
    push_cast; rw [neg_smul, sub_neg_eq_add]
  rw [hsub_eq_pos, isPositive_sub_real_smul_one_iff
    (A.isSelfAdjoint_operatorDoubleLayerKernel σ₀ (σ₀' / Complex.I))]
  let ν₀ : ℂ := σ₀' / Complex.I
  obtain ⟨hν₀_norm, hνν⟩ := norm_div_I_and_mul_star hσ₀'
  have hdir_ν : σ₀ - ξ = -((r₁ : ℂ) * ν₀) := by
    dsimp only [ν₀]
    rw [hdir]
    field_simp [Complex.I_ne_zero]
    ring_nf
    simp [Complex.I_sq]
  have hres : σ₀ ∈ resolventSet ℂ A := spectrum.notMem_iff.mp hσ₀
  let B : H →L[ℂ] H := resolvent A ξ
  intro x
  obtain ⟨y, rfl⟩ := exists_sub_smul_one_sub_eq hres x
  rw [re_inner_doubleLayerKernel_apply_sub hres y]
  let v : H := (A - ξ • (1 : H →L[ℂ] H)) y
  have hy_bv : y = -(B v) := by
    have hu : IsUnit (algebraMap ℂ (H →L[ℂ] H) ξ - A) := spectrum.mem_resolventSet_iff.mp hξ
    have hmul : B * (algebraMap ℂ (H →L[ℂ] H) ξ - A) = 1 := Ring.inverse_mul_cancel _ hu
    have happ := congrArg (fun T : H →L[ℂ] H ↦ T y) hmul
    have hneg_v : (algebraMap ℂ (H →L[ℂ] H) ξ - A) y = -v := by
      dsimp only [v]
      simp [Algebra.algebraMap_eq_smul_one]
    change B ((algebraMap ℂ (H →L[ℂ] H) ξ - A) y) = y at happ
    rw [hneg_v, map_neg] at happ
    exact happ.symm
  have hx_eq : (σ₀ • (1 : H →L[ℂ] H) - A) y = ((r₁ : ℂ) * ν₀) • B v - v := by
    have h1 : (σ₀ • (1 : H →L[ℂ] H) - A) y = (σ₀ - ξ) • y - v := by
      dsimp only [v]
      rw [sub_apply, smul_apply, one_apply_eq_self,
        sub_apply, smul_apply, one_apply_eq_self, sub_smul]
      abel
    rw [h1, hdir_ν, hy_bv, neg_smul, smul_neg, neg_neg]
  have hBv_norm : r₁ * ‖B v‖ ≤ ‖v‖ := by
    calc r₁ * ‖B v‖ ≤ r₁ * (‖B‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left (B.le_opNorm v) hr₁.le
      _ = (r₁ * ‖B‖) * ‖v‖ := by ring
      _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg v)
      _ = ‖v‖ := one_mul _
  have h2pir₁ : 0 < 2 * Real.pi * r₁ := by positivity
  change -(2 * Real.pi * r₁)⁻¹ * ‖(σ₀ • (1 : H →L[ℂ] H) - A) y‖ ^ 2 ≤
    (1 / Real.pi) * (ν₀ * star ⟪y, (σ₀ • (1 : H →L[ℂ] H) - A) y⟫_ℂ).re
  rw [neg_mul, neg_le_iff_add_nonneg]
  have hmul_pos : 0 ≤ (2 * Real.pi * r₁) *
      ((1 / Real.pi) * (ν₀ * star ⟪y, (σ₀ • (1 : H →L[ℂ] H) - A) y⟫_ℂ).re +
        (2 * Real.pi * r₁)⁻¹ * ‖(σ₀ • (1 : H →L[ℂ] H) - A) y‖ ^ 2) := by
    have hsimpl : (2 * Real.pi * r₁) *
        ((1 / Real.pi) * (ν₀ * star ⟪y, (σ₀ • (1 : H →L[ℂ] H) - A) y⟫_ℂ).re +
          (2 * Real.pi * r₁)⁻¹ * ‖(σ₀ • (1 : H →L[ℂ] H) - A) y‖ ^ 2) =
        ‖(σ₀ • (1 : H →L[ℂ] H) - A) y‖ ^ 2 +
          2 * r₁ * (ν₀ * star ⟪y, (σ₀ • (1 : H →L[ℂ] H) - A) y⟫_ℂ).re := by
      field_simp [Real.pi_ne_zero, hr₁.ne']
      ring
    rw [hsimpl, hx_eq, hy_bv]
    let w : H := ((r₁ : ℂ) * ν₀) • B v
    have hw_norm_sq : ‖w‖ ^ 2 = r₁ ^ 2 * ‖B v‖ ^ 2 := by
      dsimp only [w]
      rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₁,
        hν₀_norm, mul_one]
      ring
    have hnorm_sq : ‖w - v‖ ^ 2 =
        r₁ ^ 2 * ‖B v‖ ^ 2 - 2 * r₁ * (ν₀ * star ⟪B v, v⟫_ℂ).re + ‖v‖ ^ 2 := by
      rw [@norm_sub_sq ℂ H _ _ _, hw_norm_sq]
      have hinner_wv : RCLike.re ⟪w, v⟫_ℂ = r₁ * (ν₀ * star ⟪B v, v⟫_ℂ).re := by
        dsimp only [w]
        rw [inner_smul_left]
        change (((starRingEnd ℂ) ((r₁ : ℂ) * ν₀) * ⟪B v, v⟫_ℂ).re) = r₁ * (ν₀ * star ⟪B v, v⟫_ℂ).re
        rw [map_mul, Complex.conj_ofReal, mul_assoc, Complex.re_ofReal_mul]
        have hconj_eq : ((starRingEnd ℂ) ν₀ * ⟪B v, v⟫_ℂ).re = (ν₀ * star ⟪B v, v⟫_ℂ).re := by
          rw [← Complex.conj_re, map_mul, Complex.conj_conj]; rfl
        rw [hconj_eq]
      rw [hinner_wv]
      ring
    have hquad_bv : (ν₀ * star ⟪-B v, w - v⟫_ℂ).re =
        -r₁ * ‖B v‖ ^ 2 + (ν₀ * star ⟪B v, v⟫_ℂ).re := by
      rw [inner_neg_left, inner_sub_right, star_neg, star_sub, mul_neg, mul_sub, neg_re, sub_re]
      have h1 : (ν₀ * star ⟪B v, w⟫_ℂ).re = r₁ * ‖B v‖ ^ 2 := by
        dsimp only [w]
        rw [inner_smul_right, inner_self_eq_norm_sq_to_K,
          Complex.star_def, map_mul, map_mul, map_pow, Complex.conj_ofReal, RCLike.conj_ofReal,
          ← Complex.star_def]
        have hc : ν₀ * ((r₁ : ℂ) * star ν₀ * (‖B v‖ : ℂ) ^ 2) =
            ((r₁ * ‖B v‖ ^ 2 : ℝ) : ℂ) := by
          calc ν₀ * ((r₁ : ℂ) * star ν₀ * (‖B v‖ : ℂ) ^ 2)
              = (ν₀ * star ν₀) * ((r₁ : ℂ) * (‖B v‖ : ℂ) ^ 2) := by ring
            _ = ((r₁ * ‖B v‖ ^ 2 : ℝ) : ℂ) := by rw [hνν, one_mul]; push_cast; ring
        exact (congrArg Complex.re hc).trans (Complex.ofReal_re _)
      rw [h1]
      ring
    have hBv_sq : r₁ ^ 2 * ‖B v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      have h : (r₁ * ‖B v‖) ^ 2 ≤ ‖v‖ ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hr₁.le (norm_nonneg _)) hBv_norm 2
      linarith [show (r₁ * ‖B v‖) ^ 2 = r₁ ^ 2 * ‖B v‖ ^ 2 by ring]
    change ‖w - v‖ ^ 2 + 2 * r₁ * (ν₀ * star ⟪-B v, w - v⟫_ℂ).re ≥ 0
    rw [hnorm_sq, hquad_bv]
    linarith
  exact nonneg_of_mul_nonneg_right hmul_pos h2pir₁

/-- **Lemma 2, part (3) (Spectral lower bound)**: if $[Nontrivial H]$,
$\sigma_0 \notin \mathrm{Sp}(A)$, $|\sigma_0'| = 1$, $\xi \in \rho(A)$,
$\sigma_0 - \xi = i r_1 \sigma_0'$, $0 < r_1$, and $r_1 \|(A - \xi I)^{-1}\| \le 1$, then
$\lambda_{\min} \ge -\frac{1}{2\pi r_1}$. -/
theorem ContinuousLinearMap.le_minSpectrumDoubleLayerKernel_of_norm_resolvent_le
    [Nontrivial H] (A : H →L[ℂ] H) {σ₀ σ₀' ξ : ℂ} {r₁ : ℝ} (hσ₀ : σ₀ ∉ spectrum ℂ A)
    (hσ₀' : ‖σ₀'‖ = 1) (hξ : ξ ∈ resolventSet ℂ A)
    (hdir : σ₀ - ξ = Complex.I * (r₁ : ℂ) * σ₀') (hr₁ : 0 < r₁)
    (hnorm : r₁ * ‖resolvent A ξ‖ ≤ 1) :
    -(2 * Real.pi * r₁)⁻¹ ≤ ContinuousLinearMap.minSpectrumDoubleLayerKernel A σ₀ σ₀' := by
  have hpos :=
    ContinuousLinearMap.doubleLayerKernel_add_inv_two_pi_mul_isPositive
      A hσ₀ hσ₀' hξ hdir hr₁ hnorm
  have hsub : A.operatorDoubleLayerKernel σ₀ (σ₀' / Complex.I) -
      (((-(2 * Real.pi * r₁)⁻¹ : ℝ) : ℂ)) • (1 : H →L[ℂ] H) =
      A.operatorDoubleLayerKernel σ₀ (σ₀' / Complex.I) +
        (((2 * Real.pi * r₁)⁻¹ : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
    push_cast; rw [neg_smul, sub_neg_eq_add]
  rw [ContinuousLinearMap.minSpectrumDoubleLayerKernel_def]
  exact le_sInf_re_spectrum_of_isPositive
    (A.isSelfAdjoint_operatorDoubleLayerKernel σ₀ (σ₀' / Complex.I))
    (by simpa [hsub] using hpos)

/-- **Lemma 2, part (4) (Operator positivity)**: if $\sigma_0 \notin \mathrm{Sp}(A)$,
$|\sigma_0'| = 1$, $\xi \in \rho(A)$, $\sigma_0 - \xi = i r_2 \sigma_0'$, $0 < r_2$, and
$r_2 w((A - \xi I)^{-1}) \le 1$, then $\mu(\sigma_0, A) + \frac{1}{\pi r_2} I \succeq 0$. -/
theorem ContinuousLinearMap.doubleLayerKernel_add_inv_pi_mul_isPositive
    (A : H →L[ℂ] H) {σ₀ σ₀' ξ : ℂ} {r₂ : ℝ} (hσ₀ : σ₀ ∉ spectrum ℂ A)
    (hσ₀' : ‖σ₀'‖ = 1) (hξ : ξ ∈ resolventSet ℂ A)
    (hdir : σ₀ - ξ = Complex.I * (r₂ : ℂ) * σ₀') (hr₂ : 0 < r₂)
    (hnum : r₂ * (resolvent A ξ).numericalRadius ≤ 1) :
    (A.operatorDoubleLayerKernel σ₀ (σ₀' / Complex.I) +
      (((Real.pi * r₂)⁻¹ : ℝ) : ℂ) • (1 : H →L[ℂ] H)).IsPositive := by
  have hsub_eq_pos :
      A.operatorDoubleLayerKernel σ₀ (σ₀' / Complex.I) +
        (((Real.pi * r₂)⁻¹ : ℝ) : ℂ) • (1 : H →L[ℂ] H) =
      A.operatorDoubleLayerKernel σ₀ (σ₀' / Complex.I) -
        (((-(Real.pi * r₂)⁻¹ : ℝ) : ℂ)) • (1 : H →L[ℂ] H) := by
    push_cast; rw [neg_smul, sub_neg_eq_add]
  rw [hsub_eq_pos, isPositive_sub_real_smul_one_iff
    (A.isSelfAdjoint_operatorDoubleLayerKernel σ₀ (σ₀' / Complex.I))]
  let ν₀ : ℂ := σ₀' / Complex.I
  obtain ⟨hν₀_norm, hνν⟩ := norm_div_I_and_mul_star hσ₀'
  have hdir_ν : σ₀ - ξ = -((r₂ : ℂ) * ν₀) := by
    dsimp only [ν₀]
    rw [hdir]
    field_simp [Complex.I_ne_zero]
    ring_nf
    simp [Complex.I_sq]
  have hres : σ₀ ∈ resolventSet ℂ A := spectrum.notMem_iff.mp hσ₀
  let B : H →L[ℂ] H := resolvent A ξ
  intro x
  obtain ⟨y, rfl⟩ := exists_sub_smul_one_sub_eq hres x
  rw [re_inner_doubleLayerKernel_apply_sub hres y]
  let v : H := (A - ξ • (1 : H →L[ℂ] H)) y
  have hy_bv : y = -(B v) := by
    have hu : IsUnit (algebraMap ℂ (H →L[ℂ] H) ξ - A) := spectrum.mem_resolventSet_iff.mp hξ
    have hmul : B * (algebraMap ℂ (H →L[ℂ] H) ξ - A) = 1 := Ring.inverse_mul_cancel _ hu
    have happ := congrArg (fun T : H →L[ℂ] H ↦ T y) hmul
    have hneg_v : (algebraMap ℂ (H →L[ℂ] H) ξ - A) y = -v := by
      dsimp only [v]
      simp [Algebra.algebraMap_eq_smul_one]
    change B ((algebraMap ℂ (H →L[ℂ] H) ξ - A) y) = y at happ
    rw [hneg_v, map_neg] at happ
    exact happ.symm
  have hx_eq : (σ₀ • (1 : H →L[ℂ] H) - A) y = ((r₂ : ℂ) * ν₀) • B v - v := by
    have h1 : (σ₀ • (1 : H →L[ℂ] H) - A) y = (σ₀ - ξ) • y - v := by
      dsimp only [v]
      rw [sub_apply, smul_apply, one_apply_eq_self,
        sub_apply, smul_apply, one_apply_eq_self, sub_smul]
      abel
    rw [h1, hdir_ν, hy_bv, neg_smul, smul_neg, neg_neg]
  have hBv_quad : r₂ * ‖⟪B v, v⟫_ℂ‖ ≤ ‖v‖ ^ 2 := by
    have hsym : ‖⟪B v, v⟫_ℂ‖ = ‖⟪v, B v⟫_ℂ‖ := by
      rw [← inner_conj_symm, RCLike.norm_conj]
    rw [hsym]
    calc r₂ * ‖⟪v, B v⟫_ℂ‖
        ≤ r₂ * (B.numericalRadius * ‖v‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (B.norm_inner_apply_self_le_numericalRadius v) hr₂.le
      _ = (r₂ * B.numericalRadius) * ‖v‖ ^ 2 := by ring
      _ ≤ 1 * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hnum (sq_nonneg _)
      _ = ‖v‖ ^ 2 := one_mul _
  have hpir₂ : 0 < Real.pi * r₂ := by positivity
  change -(Real.pi * r₂)⁻¹ * ‖(σ₀ • (1 : H →L[ℂ] H) - A) y‖ ^ 2 ≤
    (1 / Real.pi) * (ν₀ * star ⟪y, (σ₀ • (1 : H →L[ℂ] H) - A) y⟫_ℂ).re
  rw [neg_mul, neg_le_iff_add_nonneg]
  have hmul_pos : 0 ≤ (Real.pi * r₂) *
      ((1 / Real.pi) * (ν₀ * star ⟪y, (σ₀ • (1 : H →L[ℂ] H) - A) y⟫_ℂ).re +
        (Real.pi * r₂)⁻¹ * ‖(σ₀ • (1 : H →L[ℂ] H) - A) y‖ ^ 2) := by
    have hsimpl : (Real.pi * r₂) *
        ((1 / Real.pi) * (ν₀ * star ⟪y, (σ₀ • (1 : H →L[ℂ] H) - A) y⟫_ℂ).re +
          (Real.pi * r₂)⁻¹ * ‖(σ₀ • (1 : H →L[ℂ] H) - A) y‖ ^ 2) =
        ‖(σ₀ • (1 : H →L[ℂ] H) - A) y‖ ^ 2 +
          r₂ * (ν₀ * star ⟪y, (σ₀ • (1 : H →L[ℂ] H) - A) y⟫_ℂ).re := by
      field_simp [Real.pi_ne_zero, hr₂.ne']
      ring
    rw [hsimpl, hx_eq, hy_bv]
    let w : H := ((r₂ : ℂ) * ν₀) • B v
    have hw_norm_sq : ‖w‖ ^ 2 = r₂ ^ 2 * ‖B v‖ ^ 2 := by
      dsimp only [w]
      rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₂,
        hν₀_norm, mul_one]
      ring
    have hnorm_sq : ‖w - v‖ ^ 2 =
        r₂ ^ 2 * ‖B v‖ ^ 2 - 2 * r₂ * (ν₀ * star ⟪B v, v⟫_ℂ).re + ‖v‖ ^ 2 := by
      rw [@norm_sub_sq ℂ H _ _ _, hw_norm_sq]
      have hinner_wv : RCLike.re ⟪w, v⟫_ℂ = r₂ * (ν₀ * star ⟪B v, v⟫_ℂ).re := by
        dsimp only [w]
        rw [inner_smul_left]
        change (((starRingEnd ℂ) ((r₂ : ℂ) * ν₀) * ⟪B v, v⟫_ℂ).re) = r₂ * (ν₀ * star ⟪B v, v⟫_ℂ).re
        rw [map_mul, Complex.conj_ofReal, mul_assoc, Complex.re_ofReal_mul]
        have hconj_eq : ((starRingEnd ℂ) ν₀ * ⟪B v, v⟫_ℂ).re = (ν₀ * star ⟪B v, v⟫_ℂ).re := by
          rw [← Complex.conj_re, map_mul, Complex.conj_conj]; rfl
        rw [hconj_eq]
      rw [hinner_wv]
      ring
    have hquad_bv : (ν₀ * star ⟪-B v, w - v⟫_ℂ).re =
        -r₂ * ‖B v‖ ^ 2 + (ν₀ * star ⟪B v, v⟫_ℂ).re := by
      rw [inner_neg_left, inner_sub_right, star_neg, star_sub, mul_neg, mul_sub, neg_re, sub_re]
      have h1 : (ν₀ * star ⟪B v, w⟫_ℂ).re = r₂ * ‖B v‖ ^ 2 := by
        dsimp only [w]
        rw [inner_smul_right, inner_self_eq_norm_sq_to_K,
          Complex.star_def, map_mul, map_mul, map_pow, Complex.conj_ofReal, RCLike.conj_ofReal,
          ← Complex.star_def]
        have hc : ν₀ * ((r₂ : ℂ) * star ν₀ * (‖B v‖ : ℂ) ^ 2) =
            ((r₂ * ‖B v‖ ^ 2 : ℝ) : ℂ) := by
          calc ν₀ * ((r₂ : ℂ) * star ν₀ * (‖B v‖ : ℂ) ^ 2)
              = (ν₀ * star ν₀) * ((r₂ : ℂ) * (‖B v‖ : ℂ) ^ 2) := by ring
            _ = ((r₂ * ‖B v‖ ^ 2 : ℝ) : ℂ) := by rw [hνν, one_mul]; push_cast; ring
        exact (congrArg Complex.re hc).trans (Complex.ofReal_re _)
      rw [h1]
      ring
    have hre_bound : r₂ * (ν₀ * star ⟪B v, v⟫_ℂ).re ≤ ‖v‖ ^ 2 := by
      have habs : |r₂ * (ν₀ * star ⟪B v, v⟫_ℂ).re| ≤ ‖v‖ ^ 2 := by
        rw [abs_mul, abs_of_pos hr₂]
        calc r₂ * |(ν₀ * star ⟪B v, v⟫_ℂ).re|
            ≤ r₂ * ‖ν₀ * star ⟪B v, v⟫_ℂ‖ :=
              mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) hr₂.le
          _ = r₂ * (‖ν₀‖ * ‖star ⟪B v, v⟫_ℂ‖) := by rw [norm_mul]
          _ = r₂ * ‖⟪B v, v⟫_ℂ‖ := by rw [hν₀_norm, one_mul, norm_star]
          _ ≤ ‖v‖ ^ 2 := hBv_quad
      exact (abs_le.mp habs).2
    have hlhs_simp : r₂ ^ 2 * ‖B v‖ ^ 2 - 2 * r₂ * (ν₀ * star ⟪B v, v⟫_ℂ).re + ‖v‖ ^ 2 +
        r₂ * (-r₂ * ‖B v‖ ^ 2 + (ν₀ * star ⟪B v, v⟫_ℂ).re) =
        ‖v‖ ^ 2 - r₂ * (ν₀ * star ⟪B v, v⟫_ℂ).re := by ring
    change ‖w - v‖ ^ 2 + r₂ * (ν₀ * star ⟪-B v, w - v⟫_ℂ).re ≥ 0
    rw [hnorm_sq, hquad_bv, hlhs_simp]
    linarith
  exact nonneg_of_mul_nonneg_right hmul_pos hpir₂

/-- **Lemma 2, part (4) (Spectral lower bound)**: if $[Nontrivial H]$,
$\sigma_0 \notin \mathrm{Sp}(A)$, $|\sigma_0'| = 1$, $\xi \in \rho(A)$,
$\sigma_0 - \xi = i r_2 \sigma_0'$, $0 < r_2$, and $r_2 w((A - \xi I)^{-1}) \le 1$, then
$\lambda_{\min} \ge -\frac{1}{\pi r_2}$. -/
theorem ContinuousLinearMap.le_minSpectrumDoubleLayerKernel_of_numericalRadius_resolvent_le
    [Nontrivial H] (A : H →L[ℂ] H) {σ₀ σ₀' ξ : ℂ} {r₂ : ℝ} (hσ₀ : σ₀ ∉ spectrum ℂ A)
    (hσ₀' : ‖σ₀'‖ = 1) (hξ : ξ ∈ resolventSet ℂ A)
    (hdir : σ₀ - ξ = Complex.I * (r₂ : ℂ) * σ₀') (hr₂ : 0 < r₂)
    (hnum : r₂ * (resolvent A ξ).numericalRadius ≤ 1) :
    -(Real.pi * r₂)⁻¹ ≤ ContinuousLinearMap.minSpectrumDoubleLayerKernel A σ₀ σ₀' := by
  have hpos :=
    ContinuousLinearMap.doubleLayerKernel_add_inv_pi_mul_isPositive
      A hσ₀ hσ₀' hξ hdir hr₂ hnum
  have hsub : A.operatorDoubleLayerKernel σ₀ (σ₀' / Complex.I) -
      (((-(Real.pi * r₂)⁻¹ : ℝ) : ℂ)) • (1 : H →L[ℂ] H) =
      A.operatorDoubleLayerKernel σ₀ (σ₀' / Complex.I) +
        (((Real.pi * r₂)⁻¹ : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
    push_cast; rw [neg_smul, sub_neg_eq_add]
  rw [ContinuousLinearMap.minSpectrumDoubleLayerKernel_def]
  exact le_sInf_re_spectrum_of_isPositive
    (A.isSelfAdjoint_operatorDoubleLayerKernel σ₀ (σ₀' / Complex.I))
    (by simpa [hsub] using hpos)

end SpectralLowerBounds

end Papers.arxiv_2609_22460
