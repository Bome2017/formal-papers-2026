module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: David Lee, "A generalized Liouville theorem via
division", arXiv:2607.00863 (v1), https://arxiv.org/abs/2607.00863v1. Original paper copyright
(c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2607_00863.Defs

import TauCeti.Analysis.Distribution.Support
import TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft

/-!
# Generalized Liouville Theorem via Division: Complete Classification Proof

This module proves the main classification theorem and intermediate division steps of David Lee,
*"A generalized Liouville theorem via division"* (`arXiv:2607.00863v1`), classifying solutions of
`P(i∇) u = 0` on Lizorkin and tempered distributions for admissible symbols `P` whose zero set is
the unit sphere and which satisfy finite-order radial flatness there.

## Main declarations

* `dsupport_subset_sphere_union_zero_of_admissibleMul_eq_zero`,
  `dsupport_subset_sphere_of_zero_notMem_dsupport_of_admissibleMul_eq_zero`,
  `IsCanonicalSolution.dsupport_fourierPhysCLM_subset_sphere`,
  `IsLizorkinSolution.existsUnique_isCanonicalSolution`,
  `IsLizorkinSolution.existsUnique_canonicalRepresentative`:
  frequency-support localization to `Metric.sphere 0 1 ∪ {0}` and `Metric.sphere 0 1`, and
  existence and uniqueness of zero-frequency-avoiding canonical tempered representatives.
* `radialDerivAdjoint_admissibleMul_eq_zero_of_mem_sphere`,
  `admissibleMul_eq_zero_of_isMultiLayer`,
  `isCanonicalSolution_of_isMultiLayer`,
  `isLizorkinSolution_toLizorkin_fourierPhysInvCLM_of_isMultiLayer`:
  forward implication from `𝓜𝓛_N(S^{d-1})` to division and `P(i∇) u = 0` solutions.
* `radialSphericalSchwartzCLM`, `sphericalRadialDist`,
  `dsupport_sphericalRadialDist_subset_one`, `sphericalJetCoeff`,
  `exists_point_structure_sphericalRadialDist`:
  polar test-function synthesis, singleton support at `{1}`, spherical jet functionals in
  `𝓓'(S^{d-1})`, and point-supported radial jet expansion.
* `exists_annulus_radialSymbolQuotient_ne_zero`,
  `exists_isSphereCutoff_apply_eq_jetExtendWithCLM_of_admissibleMul_eq_zero`,
  `isMultiLayer_of_admissibleMul_eq_zero`, `apply_eq_jetExtendCLM_of_admissibleMul_eq_zero`:
  annular non-vanishing of `radialSymbolQuotient` and multi-layer classification of division
  solutions.
* `sphericalRadialDist_eq_zero_of_iteratedDeriv_eq_zero`, `sphericalJetCoeff_eq_zero_of_gt`,
  `sphericalRadialDist_eq_sum_range_of_admissibleMul_eq_zero`:
  vanishing of spherical jet coefficients `c_k = 0` for `k > N` and order-`N` expansion.
* `isCanonicalSolution_iff_isMultiLayer`, `isCanonicalSolution_euclidean_iff_isMultiLayer`,
  `isLizorkinSolution_iff_exists_isMultiLayer`,
  `isLizorkinSolution_iff_existsUnique_isMultiLayer`,
  `isCanonicalSolution_iff_isMultiLayer_of_radial`,
  `isLizorkinSolution_iff_exists_isMultiLayer_of_radial`,
  `isCanonicalSolution_iff_one_add_laplacian_iterate_eq_zero`,
  `one_add_laplacian_iterate_eq_zero_iff_toLizorkin_of_zero_notMem_dsupport`,
  `isLizorkinSolution_toLizorkin_add_iff_of_dsupport_subset_zero`:
  the main generalized Liouville theorem, poly-Helmholtz equivalence, and polynomial invariance.

## Source correspondence

* `main.tex` (`arXiv:2607.00863v1`):
  * Section 1.3 (`main.tex:268–269`), Section 2 Step 1 (`main.tex:324–351`), and Remark 1
    (`main.tex:187–197`): `dsupport_subset_sphere_union_zero_of_admissibleMul_eq_zero`,
    `dsupport_subset_sphere_of_zero_notMem_dsupport_of_admissibleMul_eq_zero`,
    `IsCanonicalSolution.dsupport_fourierPhysCLM_subset_sphere`,
    `IsLizorkinSolution.existsUnique_isCanonicalSolution`,
    `IsLizorkinSolution.existsUnique_canonicalRepresentative`.
  * Section 1.3 (`main.tex:272–274`) and Section 2 Step 3 (`main.tex:361–382`):
    `radialDerivAdjoint_admissibleMul_eq_zero_of_mem_sphere`,
    `admissibleMul_eq_zero_of_isMultiLayer`, `isCanonicalSolution_of_isMultiLayer`,
    `isLizorkinSolution_toLizorkin_fourierPhysInvCLM_of_isMultiLayer`.
  * Section 1.3, `\label{eqn:spherical_coordinates}` and `\label{eqn:point_structure}`
    (`main.tex:278–293`): `radialSphericalSchwartzCLM`, `sphericalRadialDist`,
    `dsupport_sphericalRadialDist_subset_one`, `sphericalJetCoeff`,
    `exists_point_structure_sphericalRadialDist`.
  * Section 1.3 (`main.tex:296–310`) and Section 2 Step 4 (`main.tex:383–422`):
    `exists_annulus_radialSymbolQuotient_ne_zero`,
    `exists_isSphereCutoff_apply_eq_jetExtendWithCLM_of_admissibleMul_eq_zero`,
    `isMultiLayer_of_admissibleMul_eq_zero`, `apply_eq_jetExtendCLM_of_admissibleMul_eq_zero`.
  * Section 1.3 (`main.tex:311–313`) and Section 2 Step 5 (`main.tex:423–447`):
    `sphericalRadialDist_eq_zero_of_iteratedDeriv_eq_zero`, `sphericalJetCoeff_eq_zero_of_gt`,
    `sphericalRadialDist_eq_sum_range_of_admissibleMul_eq_zero`.
  * `\label{thm:main-intro}` (`main.tex:223–238`) and Remarks 2–3 (`main.tex:240–246`):
    `isCanonicalSolution_iff_isMultiLayer`, `isCanonicalSolution_euclidean_iff_isMultiLayer`,
    `isLizorkinSolution_iff_exists_isMultiLayer`,
    `isLizorkinSolution_iff_existsUnique_isMultiLayer`,
    `isCanonicalSolution_iff_isMultiLayer_of_radial`,
    `isLizorkinSolution_iff_exists_isMultiLayer_of_radial`,
    `isCanonicalSolution_iff_one_add_laplacian_iterate_eq_zero`,
    `one_add_laplacian_iterate_eq_zero_iff_toLizorkin_of_zero_notMem_dsupport`,
    `isLizorkinSolution_toLizorkin_add_iff_of_dsupport_subset_zero`.

## Formalization Notes

* As noted in `Papers/arxiv_2607_00863/Defs.lean`, condition (ii) of `\label{thm:main-intro}`
  (`arXiv:2607.00863v1`, `main.tex:231–235`) states global order maximality
  (`HasLiteralMaxFlatnessOrder P N`), whereas Step 4 (`main.tex:421`) requires annular
  non-vanishing of `radialSymbolQuotient`, corresponding to pointwise-uniform flatness order
  (`HasUniformFlatnessOrder P N`). Both notions coincide for all radial symbols
  (`isCanonicalSolution_iff_isMultiLayer_of_radial`,
  `isLizorkinSolution_iff_exists_isMultiLayer_of_radial`); see `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Complex Filter LineDeriv MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions Laplacian NNReal RealInnerProductSpace SchwartzMap Topology

namespace Papers.arxiv_2607_00863

open TemperedDistribution

/-! ### Step 1: Support localization to the unit sphere and canonical representatives -/

section Step1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- If `P` is an admissible symbol whose zero set is `Metric.sphere (0 : E) 1` and `T : 𝓢'(E, ℂ)`
annihilates `P * ψ` for all `ψ ∈ Ψ(E)`, then `Distribution.dsupport T` is contained in
`Metric.sphere (0 : E) 1 ∪ {0}`. -/
theorem dsupport_subset_sphere_union_zero_of_admissibleMul_eq_zero {P : E → ℂ}
    (hP : SchwartzMap.IsAdmissibleSymbol P) (hzero : HasSphereZeroSet P) {T : 𝓢'(E, ℂ)}
    (hdiv : ∀ ψ : SchwartzMap.psiSubmodule E,
      T ((SchwartzMap.admissibleMulCLM hP ψ : SchwartzMap.psiSubmodule E) : 𝓢(E, ℂ)) = 0) :
    Distribution.dsupport T ⊆ Metric.sphere (0 : E) 1 ∪ {0} := by
  classical
  let Z : Set E := Metric.sphere (0 : E) 1 ∪ {0}
  have hZ_closed : IsClosed Z := isClosed_sphere.union isClosed_singleton
  have hvan : Distribution.IsVanishingOn T Zᶜ := by
    rw [TemperedDistribution.isVanishingOn_iff_toDistributionLM]
    intro φ hφ
    let qFun : E → ℂ := fun ξ ↦ if ξ ∈ Z then 0 else (P ξ)⁻¹ * (φ ξ : ℂ)
    have hq_smooth : ContDiff ℝ ∞ qFun := contDiff_iff_contDiffAt.mpr fun ξ ↦ by
      by_cases hξ : ξ ∈ Z
      · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
          (Filter.eventually_of_mem
            ((isClosed_tsupport (φ : E → ℝ)).isOpen_compl.mem_nhds fun hm ↦ hφ hm hξ) fun η hη ↦ by
              dsimp only [qFun]; split_ifs <;> simp [image_eq_zero_of_notMem_tsupport hη])
      · have hP_ne : P ξ ≠ 0 := hzero.ne_zero_of_notMem_sphere fun hs ↦ hξ (Or.inl hs)
        have hP_cd : ContDiffAt ℝ ∞ P ξ :=
          hP.contDiffOn.contDiffAt
            (isClosed_singleton.isOpen_compl.mem_nhds fun h0 ↦ hξ (Or.inr h0))
        refine ((hP_cd.inv hP_ne).mul
          (Complex.ofRealCLM.contDiff.comp φ.contDiff).contDiffAt).congr_of_eventuallyEq
          (Filter.eventually_of_mem (hZ_closed.isOpen_compl.mem_nhds hξ) fun η hη ↦ by
            simp [qFun, show η ∉ Z from hη])
    have hq_comp : HasCompactSupport qFun :=
      φ.hasCompactSupport.mono fun η hη h0 ↦ hη (by simp [qFun, h0])
    let q : 𝓢(E, ℂ) := hq_comp.toSchwartzMap hq_smooth
    have hq_tsupp : tsupport (q : E → ℂ) ⊆ tsupport (φ : E → ℝ) :=
      closure_minimal (fun η hη ↦ subset_tsupport (φ : E → ℝ) fun h0 ↦
        hη (by change qFun η = 0; simp [qFun, h0])) (isClosed_tsupport _)
    have hdisj : Disjoint (tsupport (q : E → ℂ)) ({0} : Set E) :=
      disjoint_singleton_right.mpr fun h0 ↦ hφ (hq_tsupp h0) (Or.inr rfl)
    have hq_psi : q ∈ SchwartzMap.psiSubmodule E :=
      SchwartzMap.psiSubmodule_def (E := E) ▸
        SchwartzMap.mem_flatSubmodule_of_disjoint_tsupport hdisj
    have hmul_eq :
        ((SchwartzMap.admissibleMulCLM hP ⟨q, hq_psi⟩ : SchwartzMap.psiSubmodule E) : 𝓢(E, ℂ)) =
          TestFunction.toSchwartzCLM φ := by
      ext ξ
      rw [SchwartzMap.admissibleMulCLM_apply_coe, TestFunction.toSchwartzCLM_apply]
      change P ξ * qFun ξ = (φ ξ : ℂ)
      by_cases hξ : ξ ∈ Z
      · simp [qFun, hξ, image_eq_zero_of_notMem_tsupport fun hm ↦ hφ hm hξ]
      · simp [qFun, hξ, mul_inv_cancel_left₀
          (hzero.ne_zero_of_notMem_sphere fun hs ↦ hξ (Or.inl hs))]
    rw [TemperedDistribution.toDistributionLM_apply, ← hmul_eq, hdiv ⟨q, hq_psi⟩]
  simpa [Z] using
    ((TemperedDistribution.isVanishingOn_iff_disjoint_dsupport T hZ_closed.isOpen_compl).mp
      hvan).symm.subset_compl_left

/-- If `P` is an admissible symbol with zero set `Metric.sphere (0 : E) 1`, `0 ∉ dsupport T`, and
`T` annihilates `P * ψ` for all `ψ ∈ Ψ(E)`, then `Distribution.dsupport T ⊆ Metric.sphere 0 1`. -/
theorem dsupport_subset_sphere_of_zero_notMem_dsupport_of_admissibleMul_eq_zero {P : E → ℂ}
    (hP : SchwartzMap.IsAdmissibleSymbol P) (hzero : HasSphereZeroSet P) {T : 𝓢'(E, ℂ)}
    (h0 : (0 : E) ∉ Distribution.dsupport T)
    (hdiv : ∀ ψ : SchwartzMap.psiSubmodule E,
      T ((SchwartzMap.admissibleMulCLM hP ψ : SchwartzMap.psiSubmodule E) : 𝓢(E, ℂ)) = 0) :
    Distribution.dsupport T ⊆ Metric.sphere (0 : E) 1 := by
  intro ξ hξ
  rcases dsupport_subset_sphere_union_zero_of_admissibleMul_eq_zero hP hzero hdiv hξ with
    hsph | hzero_mem
  · exact hsph
  · exact False.elim (h0 (mem_singleton_iff.mp hzero_mem ▸ hξ))

section BorelStep1

variable [MeasurableSpace E] [BorelSpace E]

/-- Every canonical tempered solution `v` of `P(i∇) v = 0` for an admissible symbol `P` with zero
set `Metric.sphere (0 : E) 1` has frequency support contained in `Metric.sphere (0 : E) 1`. -/
theorem IsCanonicalSolution.dsupport_fourierPhysCLM_subset_sphere {P : E → ℂ}
    {hP : SchwartzMap.IsAdmissibleSymbol P} (hzero : HasSphereZeroSet P) {v : 𝓢'(E, ℂ)}
    (hv : IsCanonicalSolution hP v) :
    Distribution.dsupport (TemperedDistribution.fourierPhysCLM E ℂ v) ⊆
      Metric.sphere (0 : E) 1 := by
  obtain ⟨h0, hdiv⟩ := (isCanonicalSolution_iff_division hP v).mp hv
  exact dsupport_subset_sphere_of_zero_notMem_dsupport_of_admissibleMul_eq_zero
    hP.comp_neg hzero.comp_neg h0 hdiv

/-- **Existence and uniqueness of canonical tempered solutions**: if `P` is an admissible symbol
with zero set `Metric.sphere (0 : E) 1` and `u : 𝒵'(E, ℂ)` solves `P(i∇) u = 0`, then `u` admits
a unique lift `v : 𝓢'(E, ℂ)` such that `toLizorkin v = u` and `IsCanonicalSolution hP v`. -/
theorem IsLizorkinSolution.existsUnique_isCanonicalSolution {P : E → ℂ}
    {hP : SchwartzMap.IsAdmissibleSymbol P} (hzero : HasSphereZeroSet P)
    {u : TemperedDistribution.LizorkinDistribution E ℂ} (hu : IsLizorkinSolution hP u) :
    ∃! v : 𝓢'(E, ℂ), TemperedDistribution.toLizorkin v = u ∧ IsCanonicalSolution hP v := by
  obtain ⟨v₁, hv₁⟩ := TemperedDistribution.surjective_toLizorkin u
  let T₁ : 𝓢'(E, ℂ) := TemperedDistribution.fourierPhysCLM E ℂ v₁
  have hdiv₁ : ∀ ψ : SchwartzMap.psiSubmodule E,
      T₁ ((SchwartzMap.admissibleMulCLM hP.comp_neg ψ : SchwartzMap.psiSubmodule E) :
        𝓢(E, ℂ)) = 0 :=
    (isLizorkinSolution_toLizorkin_iff_forall_psi hP v₁).mp (hv₁.symm ▸ hu)
  have hsupp₁ : Distribution.dsupport T₁ ⊆ Metric.sphere (0 : E) 1 ∪ {0} :=
    dsupport_subset_sphere_union_zero_of_admissibleMul_eq_zero hP.comp_neg hzero.comp_neg hdiv₁
  let g : E → ℂ := fun ξ ↦ (sphereCutoff E ξ : ℂ)
  have hg : g.HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp
      (hasCompactSupport_sphereCutoff.hasTemperateGrowth contDiff_sphereCutoff)
  let T : 𝓢'(E, ℂ) := TemperedDistribution.smulLeftCLM ℂ g T₁
  have h0_notMem : (0 : E) ∉ Distribution.dsupport T := by
    rw [Distribution.notMem_dsupport_iff]
    refine ⟨Metric.ball (0 : E) (1 / 2), fun φ hφ ↦ ?_, Metric.isOpen_ball,
      Metric.mem_ball_self (by norm_num)⟩
    rw [TemperedDistribution.smulLeftCLM_apply_apply]
    have hsch0 : SchwartzMap.smulLeftCLM ℂ g φ = 0 := by
      ext ξ
      rw [SchwartzMap.smulLeftCLM_apply_apply hg, zero_apply, smul_eq_mul]
      by_cases hlt : ‖ξ‖ < 1 / 2
      · simp [g, sphereCutoff_eq_zero_of_norm_le hlt.le]
      · have hnot : ξ ∉ tsupport (φ : E → ℂ) :=
          fun hm ↦ hlt (mem_ball_zero_iff.mp (hφ hm))
        simp [image_eq_zero_of_notMem_tsupport hnot]
    rw [hsch0, map_zero]
  have hdiff_supp : Distribution.dsupport (T₁ - T) ⊆ {0} := by
    intro x hx
    rw [mem_singleton_iff]
    by_contra hx0
    by_cases hxsph : x ∈ Metric.sphere (0 : E) 1
    · let U₁ : Set E := {ξ : E | 3 / 4 < ‖ξ‖ ∧ ‖ξ‖ < 5 / 4}
      have hU₁_open : IsOpen U₁ :=
        (isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_norm continuous_const)
      have hxU₁ : x ∈ U₁ := by
        have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hxsph
        exact ⟨by linarith, by linarith⟩
      have hnot : x ∉ Distribution.dsupport (T₁ - T) := by
        rw [Distribution.notMem_dsupport_iff]
        refine ⟨U₁, fun φ hφ ↦ ?_, hU₁_open, hxU₁⟩
        change T₁ φ - T₁ (SchwartzMap.smulLeftCLM ℂ g φ) = 0
        rw [← map_sub]
        have hsub0 : φ - SchwartzMap.smulLeftCLM ℂ g φ = 0 := by
          ext ξ
          rw [sub_apply, SchwartzMap.smulLeftCLM_apply_apply hg, zero_apply, smul_eq_mul]
          by_cases hξU₁ : ξ ∈ U₁
          · simp [g, sphereCutoff_eq_one_of_norm_mem_Icc hξU₁.1.le hξU₁.2.le]
          · simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hξU₁ (hφ hm)]
        rw [hsub0, map_zero]
      exact hnot hx
    · let U₂ : Set E := (Metric.sphere (0 : E) 1 ∪ {0})ᶜ
      have hU₂_open : IsOpen U₂ := (isClosed_sphere.union isClosed_singleton).isOpen_compl
      have hxU₂ : x ∈ U₂ := fun hm ↦ hm.elim hxsph hx0
      have hnot : x ∉ Distribution.dsupport (T₁ - T) := by
        rw [Distribution.notMem_dsupport_iff]
        refine ⟨U₂, fun φ hφ ↦ ?_, hU₂_open, hxU₂⟩
        change T₁ φ - T₁ (SchwartzMap.smulLeftCLM ℂ g φ) = 0
        have h1 : T₁ φ = 0 :=
          TemperedDistribution.isVanishingOn_of_dsupport_subset hsupp₁ Subset.rfl φ hφ
        have h2 : T₁ (SchwartzMap.smulLeftCLM ℂ g φ) = 0 := by
          refine TemperedDistribution.isVanishingOn_of_dsupport_subset hsupp₁ Subset.rfl _ ?_
          refine (closure_minimal (fun ξ hξ ↦ ?_) (isClosed_tsupport _)).trans hφ
          refine subset_tsupport (φ : E → ℂ) fun hφ0 ↦ hξ ?_
          rw [SchwartzMap.smulLeftCLM_apply_apply hg, hφ0, smul_zero]
        rw [h1, h2, sub_self]
      exact hnot hx
  let v : 𝓢'(E, ℂ) := TemperedDistribution.fourierPhysInvCLM E ℂ T
  have hv_four : TemperedDistribution.fourierPhysCLM E ℂ v = T :=
    TemperedDistribution.fourierPhysCLM_fourierPhysInvCLM E ℂ T
  have hv_eq_u : TemperedDistribution.toLizorkin v = u := by
    have heq : TemperedDistribution.toLizorkin v₁ = TemperedDistribution.toLizorkin v := by
      rw [TemperedDistribution.toLizorkin_eq_iff_dsupport_fourierPhysCLM_sub_subset_zero,
        map_sub, hv_four]
      exact hdiff_supp
    exact heq.symm.trans hv₁
  have hv_can : IsCanonicalSolution hP v := by
    rw [isCanonicalSolution_iff]
    exact ⟨hv_four ▸ h0_notMem, hv_eq_u.symm ▸ hu⟩
  refine ⟨v, ⟨hv_eq_u, hv_can⟩, fun w ⟨hw_eq, hw_can⟩ ↦ ?_⟩
  exact IsCanonicalRepresentative.unique
    (isCanonicalRepresentative_iff u w |>.mpr ⟨hw_eq, hw_can.zero_notMem_dsupport⟩)
    (isCanonicalRepresentative_iff u v |>.mpr ⟨hv_eq_u, hv_can.zero_notMem_dsupport⟩)

/-- **Existence and uniqueness of canonical tempered representatives for Lizorkin solutions**:
every solution `u : 𝒵'(E, ℂ)` of `P(i∇) u = 0` for an admissible symbol `P` with zero set
`Metric.sphere (0 : E) 1` admits a unique canonical zero-frequency-avoiding tempered representative
`v : 𝓢'(E, ℂ)`. -/
theorem IsLizorkinSolution.existsUnique_canonicalRepresentative {P : E → ℂ}
    {hP : SchwartzMap.IsAdmissibleSymbol P} (hzero : HasSphereZeroSet P)
    {u : TemperedDistribution.LizorkinDistribution E ℂ} (hu : IsLizorkinSolution hP u) :
    ∃! v : 𝓢'(E, ℂ), IsCanonicalRepresentative u v := by
  obtain ⟨v, ⟨hv_eq, hv_can⟩, _⟩ := hu.existsUnique_isCanonicalSolution hzero
  have hv_rep : IsCanonicalRepresentative u v :=
    (isCanonicalRepresentative_iff u v).mpr ⟨hv_eq, hv_can.zero_notMem_dsupport⟩
  exact ⟨v, hv_rep, fun _ hw ↦ hw.unique hv_rep⟩

end BorelStep1

end Step1

/-! ### Step 3: Forward direction from spherical multi-layer distributions to division solutions -/

section Step3

private theorem iteratedDeriv_ofReal_comp {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (m : ℕ) (t : ℝ) :
    iteratedDeriv m (fun s : ℝ ↦ (f s : ℂ)) t = ((iteratedDeriv m f t : ℝ) : ℂ) := by
  induction m generalizing t with
  | zero => simp [iteratedDeriv_zero]
  | succ m ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ, funext ih]
    have hd : DifferentiableAt ℝ (iteratedDeriv m f) t :=
      (hf.differentiable_iteratedDeriv m
        (mod_cast ENat.natCast_lt_top m)).differentiableAt
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt).deriv

private theorem contDiffOn_norm_compl_zero_aux {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : ContDiffOn ℝ ∞ (fun ξ : E ↦ ‖ξ‖) ({0}ᶜ) :=
  fun _ hξ ↦ (contDiffAt_norm ℝ hξ).contDiffWithinAt

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem radialDeriv_admissibleMul_eq_zero_of_mem_sphere {P : E → ℂ}
    (hP : SchwartzMap.IsAdmissibleSymbol P) {N : ℕ} (hvan : VanishesToOrderOnSphere P N)
    (ψ : SchwartzMap.psiSubmodule E) {k : ℕ} (hk : k ≤ N) {u : E}
    (hu : u ∈ Metric.sphere (0 : E) 1) :
    (radialDeriv^[k]
      (((SchwartzMap.admissibleMulCLM hP ψ : SchwartzMap.psiSubmodule E) : 𝓢(E, ℂ)) :
        E → ℂ)) u = 0 := by
  let φ : 𝓢(E, ℂ) := (SchwartzMap.admissibleMulCLM hP ψ : SchwartzMap.psiSubmodule E)
  have hu_ne : u ≠ 0 := by rintro rfl; simp at hu
  have hray := iteratedDeriv_comp_smul_eq_iterate_radialDeriv (φ.smooth ⊤).contDiffOn hu k one_pos
  rw [one_smul] at hray
  rw [← hray]
  have hev : (fun s : ℝ ↦ φ (s • u)) =ᶠ[𝓝 (1 : ℝ)]
      (fun s : ℝ ↦ P (s • u)) * (fun s : ℝ ↦ (ψ : 𝓢(E, ℂ)) (s • u)) := by
    filter_upwards [Filter.Eventually.of_forall fun _ ↦ trivial] with s _
    exact SchwartzMap.admissibleMulCLM_apply_coe hP ψ (s • u)
  have h1_ne : (1 : ℝ) • u ≠ 0 := by simpa using hu_ne
  have hP_ray : ContDiffAt ℝ ∞ (fun s : ℝ ↦ P (s • u)) 1 :=
    (hP.contDiffOn.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds h1_ne)).comp 1
      (contDiff_id.smul contDiff_const).contDiffAt
  have hψ_ray : ContDiff ℝ ∞ (fun s : ℝ ↦ (ψ : 𝓢(E, ℂ)) (s • u)) :=
    ((ψ : 𝓢(E, ℂ)).smooth ⊤).comp (contDiff_id.smul contDiff_const)
  rw [hev.iteratedDeriv_eq k,
    iteratedDeriv_mul (hP_ray.of_le (mod_cast le_top))
      (hψ_ray.contDiffAt.of_le (mod_cast le_top))]
  have hj0 := (vanishesToOrderOnSphere_iff_iterate_radialDeriv_eq_zero hP.contDiffOn N).mp hvan
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hiN : i ≤ N := (Finset.mem_range_succ_iff.mp hi).trans hk
  rw [iteratedDeriv_comp_smul_eq_iterate_radialDeriv hP.contDiffOn hu i one_pos, one_smul,
    hj0 i hiN u hu, mul_zero, zero_mul]

/-- If `P` is an admissible symbol vanishing to order `N` on `Metric.sphere (0 : E) 1`, then for
every `ψ ∈ Ψ(E)`, `k ≤ N`, and `u ∈ Metric.sphere (0 : E) 1`, the `k`-th formal radial transpose
`(radialDerivAdjoint E)^[k]` of `P * ψ` vanishes at `u`. -/
theorem radialDerivAdjoint_admissibleMul_eq_zero_of_mem_sphere {P : E → ℂ}
    (hP : SchwartzMap.IsAdmissibleSymbol P) {N : ℕ} (hvan : VanishesToOrderOnSphere P N)
    (ψ : SchwartzMap.psiSubmodule E) {k : ℕ} (hk : k ≤ N) {u : E}
    (hu : u ∈ Metric.sphere (0 : E) 1) :
    ((radialDerivAdjoint E)^[k]
      (((SchwartzMap.admissibleMulCLM hP ψ : SchwartzMap.psiSubmodule E) : 𝓢(E, ℂ)) :
        E → ℂ)) u = 0 := by
  let φ : 𝓢(E, ℂ) := (SchwartzMap.admissibleMulCLM hP ψ : SchwartzMap.psiSubmodule E)
  have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
  have hu_ne : u ≠ 0 := by rintro rfl; norm_num at hu_norm
  have : Nontrivial E := ⟨⟨u, 0, hu_ne⟩⟩
  let m : ℕ := Module.finrank ℝ E - 1
  have htel := iterate_radialDerivAdjoint_eq (φ.smooth ⊤).contDiffOn k hu_ne
  rw [hu_norm, Complex.ofReal_one, one_pow, inv_one, mul_one] at htel
  change ((radialDerivAdjoint E)^[k] (φ : E → ℂ)) u = 0
  rw [htel]
  have hpow_smooth : ContDiffOn ℝ ∞ (fun ζ : E ↦ (((‖ζ‖ : ℝ) ^ m : ℝ) : ℂ)) ({0}ᶜ) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_norm_compl_zero_aux.pow m)
  have hray := iteratedDeriv_comp_smul_eq_iterate_radialDeriv
    (hpow_smooth.mul (φ.smooth ⊤).contDiffOn) hu k one_pos
  rw [one_smul] at hray
  change (-1 : ℂ) ^ k *
    (radialDeriv^[k] (fun η : E ↦ (((‖η‖ : ℝ) ^ m : ℝ) : ℂ) * φ η)) u = 0
  rw [← hray]
  have hev : (fun s : ℝ ↦ (((‖s • u‖ : ℝ) ^ m : ℝ) : ℂ) * φ (s • u)) =ᶠ[𝓝 (1 : ℝ)]
      (fun s : ℝ ↦ ((s ^ m : ℝ) : ℂ)) * (fun s : ℝ ↦ φ (s • u)) := by
    filter_upwards [isOpen_Ioi.mem_nhds one_pos] with s (hs : 0 < s)
    dsimp only [Pi.mul_apply]
    rw [norm_smul, Real.norm_of_nonneg hs.le, hu_norm, mul_one]
  have hpow_cd : ContDiff ℝ ∞ (fun s : ℝ ↦ ((s ^ m : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_id.pow m)
  have hphi_cd : ContDiff ℝ ∞ (fun s : ℝ ↦ φ (s • u)) :=
    (φ.smooth ⊤).comp (contDiff_id.smul contDiff_const)
  rw [hev.iteratedDeriv_eq k,
    iteratedDeriv_mul (hpow_cd.contDiffAt.of_le (mod_cast le_top))
      (hphi_cd.contDiffAt.of_le (mod_cast le_top))]
  have hsum0 : (∑ i ∈ Finset.range (k + 1),
      (k.choose i : ℂ) * iteratedDeriv i (fun s : ℝ ↦ ((s ^ m : ℝ) : ℂ)) 1 *
        iteratedDeriv (k - i) (fun s : ℝ ↦ φ (s • u)) 1) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [iteratedDeriv_comp_smul_eq_iterate_radialDeriv (φ.smooth ⊤).contDiffOn hu (k - i) one_pos,
      one_smul, radialDeriv_admissibleMul_eq_zero_of_mem_sphere hP hvan ψ
        ((Nat.sub_le k i).trans hk) hu, mul_zero]
  rw [hsum0, mul_zero]

/-- If `P` is an admissible symbol satisfying `VanishesToOrderOnSphere P N` and `T : 𝓢'(E, ℂ)` is a
multi-layer distribution on `Metric.sphere (0 : E) 1` of order at most `N`, then `T` annihilates
`P * ψ` for every `ψ ∈ Ψ(E)`. -/
theorem admissibleMul_eq_zero_of_isMultiLayer {P : E → ℂ}
    (hP : SchwartzMap.IsAdmissibleSymbol P) {N : ℕ} (hvan : VanishesToOrderOnSphere P N)
    {T : 𝓢'(E, ℂ)} (hT : T.IsMultiLayer N) (ψ : SchwartzMap.psiSubmodule E) :
    T ((SchwartzMap.admissibleMulCLM hP ψ : SchwartzMap.psiSubmodule E) : 𝓢(E, ℂ)) = 0 :=
  (TemperedDistribution.isMultiLayer_iff_forall_eq_zero_of_radialDeriv_eq_zero_on_sphere N T).mp
    hT _ fun _ hk _ hu ↦ radialDeriv_admissibleMul_eq_zero_of_mem_sphere hP hvan ψ hk hu

section BorelStep3

variable [MeasurableSpace E] [BorelSpace E]

/-- If `P` is an admissible symbol vanishing to order `N` on `Metric.sphere (0 : E) 1` and
`fourierPhysCLM E ℂ v` belongs to `IsMultiLayer N`, then `v` is a canonical tempered solution of
`P(i∇) v = 0`. -/
theorem isCanonicalSolution_of_isMultiLayer {P : E → ℂ}
    (hP : SchwartzMap.IsAdmissibleSymbol P) {N : ℕ} (hvan : VanishesToOrderOnSphere P N)
    {v : 𝓢'(E, ℂ)} (hv : (TemperedDistribution.fourierPhysCLM E ℂ v).IsMultiLayer N) :
    IsCanonicalSolution hP v :=
  (isCanonicalSolution_iff_division hP v).mpr
    ⟨hv.zero_notMem_dsupport, admissibleMul_eq_zero_of_isMultiLayer hP.comp_neg hvan.comp_neg hv⟩

/-- For any `T : 𝓢'(E, ℂ)` belonging to `IsMultiLayer N` and any admissible symbol `P` vanishing to
order `N` on `Metric.sphere (0 : E) 1`, `toLizorkin (fourierPhysInvCLM E ℂ T)` solves `P(i∇) u = 0`
in `𝒵'(E, ℂ)`. -/
theorem isLizorkinSolution_toLizorkin_fourierPhysInvCLM_of_isMultiLayer {P : E → ℂ}
    (hP : SchwartzMap.IsAdmissibleSymbol P) {N : ℕ} (hvan : VanishesToOrderOnSphere P N)
    {T : 𝓢'(E, ℂ)} (hT : T.IsMultiLayer N) :
    IsLizorkinSolution hP
      (TemperedDistribution.toLizorkin (TemperedDistribution.fourierPhysInvCLM E ℂ T)) :=
  (isCanonicalSolution_of_isMultiLayer hP hvan
    (by simpa [TemperedDistribution.fourierPhysCLM_fourierPhysInvCLM] using hT)).isLizorkinSolution

end BorelStep3

end Step3

/-! ### Spherical coordinate reduction and point-supported radial jet expansion -/

section SphericalCoordinates

private theorem exists_bound_on_compact_aux {X : Type*} [TopologicalSpace X] {A : Set X}
    (hA : IsCompact A) {f : X → ℝ} (hf : ContinuousOn f A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ A, f x ≤ C := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, le_rfl, by simp⟩
  · obtain ⟨x₀, -, hx₀⟩ := hA.exists_isMaxOn hne hf
    exact ⟨max 0 (f x₀), le_max_left _ _, fun x hx ↦ (hx₀ hx).trans (le_max_right _ _)⟩

private theorem exists_norm_iteratedFDeriv_radialSpherical_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Set E} (hA : IsCompact A) (hA0 : A ⊆ ({0}ᶜ : Set E)) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {ρ : ℝ → ℝ}, ContDiff ℝ ∞ ρ → ∀ {g : E → ℂ}, ContDiff ℝ ∞ g →
      ∀ {Mρ Mg : ℝ}, 0 ≤ Mρ → 0 ≤ Mg →
      (∀ i ≤ n, ∀ r : ℝ, ‖iteratedFDeriv ℝ i ρ r‖ ≤ Mρ) →
      (∀ i ≤ n, ∀ u ∈ Metric.sphere (0 : E) 1, ‖iteratedFDeriv ℝ i g u‖ ≤ Mg) →
      ∀ ξ ∈ A,
        ‖iteratedFDerivWithin ℝ n
          (fun η : E ↦ (ρ ‖η‖ : ℂ) * g (radialProj η)) ({0}ᶜ) ξ‖ ≤ C * Mρ * Mg := by
  choose Dν _ hDν using fun j : ℕ ↦ exists_bound_on_compact_aux hA
    (((contDiffOn_norm_compl_zero_aux.continuousOn_iteratedFDerivWithin (m := j)
      (mod_cast le_top) isOpen_compl_singleton.uniqueDiffOn).norm).mono hA0)
  choose Dp _ hDp using fun j : ℕ ↦ exists_bound_on_compact_aux hA
    (((contDiffOn_radialProj.continuousOn_iteratedFDerivWithin (m := j)
      (mod_cast le_top) isOpen_compl_singleton.uniqueDiffOn).norm).mono hA0)
  let Sν : Finset ℝ := insert 1 ((Finset.Icc 1 n).image Dν)
  let Bν : ℝ := Sν.max' (Finset.insert_nonempty _ _)
  have hBν1 : 1 ≤ Bν := Finset.le_max' Sν 1 (Finset.mem_insert_self _ _)
  let Sp : Finset ℝ := insert 1 ((Finset.Icc 1 n).image Dp)
  let Bp : ℝ := Sp.max' (Finset.insert_nonempty _ _)
  have hBp1 : 1 ≤ Bp := Finset.le_max' Sp 1 (Finset.mem_insert_self _ _)
  let C : ℝ := ∑ j ∈ Finset.range (n + 1),
    (n.choose j : ℝ) * ((j.factorial : ℝ) * Bν ^ j) *
      (((n - j).factorial : ℝ) * Bp ^ (n - j))
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun j _ ↦ by positivity
  refine ⟨C, hC0, fun {ρ} hρ {g} hg {Mρ Mg} hMρ0 hMg0 hMρ hMg ξ hξ ↦ ?_⟩
  have hξ0 : ξ ∈ ({0}ᶜ : Set E) := hA0 hξ
  have hρ_comp : ContDiffOn ℝ ∞ (fun η : E ↦ (ρ ‖η‖ : ℂ)) ({0}ᶜ) :=
    (Complex.ofRealCLM.contDiff.comp hρ).contDiffOn.comp
      contDiffOn_norm_compl_zero_aux (mapsTo_univ _ _)
  have hg_comp : ContDiffOn ℝ ∞ (fun η : E ↦ g (radialProj η)) ({0}ᶜ) :=
    hg.contDiffOn.comp contDiffOn_radialProj (mapsTo_univ _ _)
  refine (norm_iteratedFDerivWithin_mul_le hρ_comp hg_comp
    isOpen_compl_singleton.uniqueDiffOn hξ0 (mod_cast le_top)).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hjn : j ≤ n := Finset.mem_range_succ_iff.mp hj
  have h1_ofR : ‖iteratedFDerivWithin ℝ j (fun η : E ↦ (ρ ‖η‖ : ℂ)) ({0}ᶜ) ξ‖ ≤
      ‖iteratedFDerivWithin ℝ j (ρ ∘ fun η : E ↦ ‖η‖) ({0}ᶜ) ξ‖ := by
    have hle := Complex.ofRealCLM.norm_iteratedFDerivWithin_comp_left (n := j)
      ((hρ.contDiffOn.comp contDiffOn_norm_compl_zero_aux (mapsTo_univ _ _)) ξ hξ0)
      isOpen_compl_singleton.uniqueDiffOn hξ0 (mod_cast le_top)
    have hop : ‖Complex.ofRealCLM‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by simp
    exact hle.trans (mul_le_of_le_one_left (norm_nonneg _) hop)
  have h1 : ‖iteratedFDerivWithin ℝ j (fun η : E ↦ (ρ ‖η‖ : ℂ)) ({0}ᶜ) ξ‖ ≤
      (j.factorial : ℝ) * Mρ * Bν ^ j := by
    refine h1_ofR.trans (norm_iteratedFDerivWithin_comp_le hρ.contDiffOn
      contDiffOn_norm_compl_zero_aux (by simp) uniqueDiffOn_univ
      isOpen_compl_singleton.uniqueDiffOn (mapsTo_univ _ _) hξ0
      (fun i hi ↦ ?_) (fun i hi1 hij ↦ ?_))
    · rw [iteratedFDerivWithin_univ]
      exact hMρ i (hi.trans hjn) ‖ξ‖
    · exact ((hDν i ξ hξ).trans
        (Finset.le_max' Sν (Dν i) (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem Dν (Finset.mem_Icc.mpr ⟨hi1, hij.trans hjn⟩))))).trans
        (le_self_pow₀ hBν1 (Nat.ne_of_gt hi1))
  have h2 : ‖iteratedFDerivWithin ℝ (n - j) (g ∘ radialProj) ({0}ᶜ) ξ‖ ≤
      ((n - j).factorial : ℝ) * Mg * Bp ^ (n - j) := by
    refine norm_iteratedFDerivWithin_comp_le hg.contDiffOn contDiffOn_radialProj (by simp)
      uniqueDiffOn_univ isOpen_compl_singleton.uniqueDiffOn (mapsTo_univ _ _) hξ0
      (fun i hi ↦ ?_) (fun i hi1 hij ↦ ?_)
    · rw [iteratedFDerivWithin_univ]
      exact hMg i (hi.trans (Nat.sub_le n j)) _ (radialProj_mem_sphere hξ0)
    · exact ((hDp i ξ hξ).trans
        (Finset.le_max' Sp (Dp i) (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem Dp
            (Finset.mem_Icc.mpr ⟨hi1, hij.trans (Nat.sub_le n j)⟩))))).trans
        (le_self_pow₀ hBp1 (Nat.ne_of_gt hi1))
  exact (mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2
    (norm_nonneg _) (by positivity)).trans_eq (by ring)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pointwise radial-spherical product `ξ ↦ ρ(‖ξ‖) τ(ξ / ‖ξ‖)` away from `0` (and `0` at `0`). -/
def radialSphericalFun (τ : SphereTestFunction E) (ρ : ℝ → ℝ) (ξ : E) : ℂ :=
  (ρ ‖ξ‖ : ℂ) * Function.extend Subtype.val τ (0 : E → ℂ) (radialProj ξ)

/-- Definitional unfolding of `radialSphericalFun`. -/
theorem radialSphericalFun_def (τ : SphereTestFunction E) (ρ : ℝ → ℝ) (ξ : E) :
    radialSphericalFun τ ρ ξ =
      (ρ ‖ξ‖ : ℂ) * Function.extend Subtype.val τ (0 : E → ℂ) (radialProj ξ) := rfl

@[simp, grind =]
theorem radialSphericalFun_zero (τ : SphereTestFunction E) (ρ : ℝ → ℝ) :
    radialSphericalFun τ ρ 0 = 0 := by
  have hrp0 : radialProj (0 : E) = 0 := by change ‖(0 : E)‖⁻¹ • (0 : E) = 0; simp
  rw [radialSphericalFun_def, hrp0, Function.extend_apply' τ (0 : E → ℂ) 0 (by simp)]; simp

/-- For `ξ ≠ 0`, `radialSphericalFun τ ρ ξ = (ρ ‖ξ‖ : ℂ) * τ (ξ / ‖ξ‖)`. -/
theorem radialSphericalFun_of_ne_zero (τ : SphereTestFunction E) (ρ : ℝ → ℝ) {ξ : E}
    (hξ : ξ ≠ 0) :
    radialSphericalFun τ ρ ξ = (ρ ‖ξ‖ : ℂ) * τ ⟨radialProj ξ, radialProj_mem_sphere hξ⟩ := by
  rw [radialSphericalFun_def]; congr 1
  exact Subtype.val_injective.extend_apply τ (0 : E → ℂ) ⟨radialProj ξ, radialProj_mem_sphere hξ⟩

private theorem radialSphericalFun_eq_mul_extend {τ : SphereTestFunction E} {ρ : ℝ → ℝ}
    (hρ0 : ρ 0 = 0) (ξ : E) :
    radialSphericalFun τ ρ ξ =
      (ρ ‖ξ‖ : ℂ) * sphereRadialExtend (sphereCutoff E) τ (radialProj ξ) := by
  by_cases h : ξ = 0
  · subst h; simp [hρ0]
  · rw [radialSphericalFun_of_ne_zero τ ρ h,
      sphereRadialExtend_of_mem_sphere (fun _ ↦ sphereCutoff_eq_one_of_mem_sphere) τ
        (radialProj_mem_sphere h)]

/-- Smoothness of `radialSphericalFun τ ρ` when `ρ` is smooth with support in `(0, ∞)`. -/
theorem contDiff_radialSphericalFun {τ : SphereTestFunction E} {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρ_supp : tsupport ρ ⊆ Set.Ioi (0 : ℝ)) :
    ContDiff ℝ ∞ (radialSphericalFun τ ρ) := by
  have h0_not : (0 : ℝ) ∉ tsupport ρ := fun hm ↦ lt_irrefl (0 : ℝ) (hρ_supp hm)
  have hρ0 : ρ 0 = 0 := image_eq_zero_of_notMem_tsupport h0_not
  rw [funext (radialSphericalFun_eq_mul_extend (τ := τ) hρ0), contDiff_iff_contDiffAt]; intro ξ
  by_cases hξ : ξ = 0
  · subst hξ
    obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp (isClosed_tsupport ρ).isOpen_compl 0 h0_not
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : E) hr₀] with η hη
    have hη_not : ‖η‖ ∉ tsupport ρ := fun hm ↦
      hball (by simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg η)] using mem_ball_zero_iff.mp hη)
        hm
    simp [image_eq_zero_of_notMem_tsupport hη_not]
  · exact ((Complex.ofRealCLM.contDiff.comp hρ).contDiffAt.comp ξ (contDiffAt_norm ℝ hξ)).mul
      (τ.contDiff_sphereRadialExtend.contDiffAt.comp ξ
        (contDiffOn_radialProj.contDiffAt (isOpen_compl_singleton.mem_nhds hξ)))

section FiniteDimSpherical

variable [FiniteDimensional ℝ E]

/-- Compact support of `radialSphericalFun τ ρ` whenever `ρ` has compact support. -/
theorem hasCompactSupport_radialSphericalFun {τ : SphereTestFunction E} {ρ : ℝ → ℝ}
    (hρ_comp : HasCompactSupport ρ) : HasCompactSupport (radialSphericalFun τ ρ) := by
  obtain ⟨R, hR⟩ := hρ_comp.isCompact.isBounded.subset_closedBall (0 : ℝ)
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : E) (max 0 R)) fun ξ hξ ↦ mem_closedBall_zero_iff.mpr ?_
  by_contra hlt; refine hξ ?_
  by_cases h0 : ξ = 0
  · subst h0; exact radialSphericalFun_zero τ ρ
  · rw [radialSphericalFun_of_ne_zero τ ρ h0]
    have hnot : ‖ξ‖ ∉ tsupport ρ := fun hm ↦
      hlt ((by simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg ξ)] using hR hm : ‖ξ‖ ≤ R).trans
        (le_max_right _ _))
    simp [image_eq_zero_of_notMem_tsupport hnot]

/-- Continuous `ℝ`-linear polar test-function synthesis
`𝓓((0, ∞), ℝ) →L[ℝ] 𝓢(E, ℂ)` sending `ρ` to `ξ ↦ ρ(‖ξ‖) τ(ξ / ‖ξ‖)` away from `0` (and `0` at
`0`). -/
def radialSphericalSchwartzCLM (τ : SphereTestFunction E) :
    𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℝ) →L[ℝ] 𝓢(E, ℂ) :=
  TestFunction.mkCLM (Ω := ⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩) (F := ℝ) (n := ⊤) (V := 𝓢(E, ℂ)) ℝ
    (fun ρ ↦ (hasCompactSupport_radialSphericalFun (τ := τ) ρ.hasCompactSupport).toSchwartzMap
      (contDiff_radialSphericalFun ρ.contDiff ρ.tsupport_subset))
    (fun ρ₁ ρ₂ ↦ by
      ext ξ
      change radialSphericalFun τ (ρ₁ + ρ₂) ξ =
        radialSphericalFun τ ρ₁ ξ + radialSphericalFun τ ρ₂ ξ
      by_cases h : ξ = 0 <;> simp [h, radialSphericalFun_of_ne_zero, add_mul])
    (fun c ρ ↦ by
      ext ξ
      change radialSphericalFun τ (c • ρ) ξ = c • radialSphericalFun τ ρ ξ
      by_cases h : ξ = 0 <;> simp [h, radialSphericalFun_of_ne_zero, Complex.real_smul, mul_assoc])
    (fun K hK ↦ by
      rcases (K : Set ℝ).eq_empty_or_nonempty with hK_emp | hK_ne
      · have hzero : (fun f : 𝓓_{K}(ℝ, ℝ) ↦
            (hasCompactSupport_radialSphericalFun (τ := τ)
              (TestFunction.ofSupportedIn hK f).hasCompactSupport).toSchwartzMap
              (contDiff_radialSphericalFun (TestFunction.ofSupportedIn hK f).contDiff
                (TestFunction.ofSupportedIn hK f).tsupport_subset)) = 0 := by
          ext f ξ
          change radialSphericalFun τ (TestFunction.ofSupportedIn hK f) ξ = 0
          by_cases hξ : ξ = 0
          · subst hξ; exact radialSphericalFun_zero τ _
          · rw [radialSphericalFun_of_ne_zero τ _ hξ]
            have hf0 : f ‖ξ‖ = 0 := f.zero_on_compl (by simp [hK_emp])
            change ((f ‖ξ‖ : ℝ) : ℂ) * _ = 0; simp [hf0]
        exact continuous_const.congr fun f ↦ (congrFun hzero f).symm
      · obtain ⟨a, haK, ha_min⟩ := K.isCompact.exists_isMinOn hK_ne continuousOn_id
        obtain ⟨b, hbK, hb_max⟩ := K.isCompact.exists_isMaxOn hK_ne continuousOn_id
        have ha_pos : 0 < a := hK haK
        let A : Set E := {ξ : E | a ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ b}
        have hA_compact : IsCompact A :=
          (isCompact_closedBall (0 : E) b).of_isClosed_subset
            ((isClosed_le continuous_const continuous_norm).inter
              (isClosed_le continuous_norm continuous_const))
            fun _ hξ ↦ mem_closedBall_zero_iff.mpr hξ.2
        have hA0 : A ⊆ ({0}ᶜ : Set E) := fun ξ hξ h0 ↦ by
          rw [mem_singleton_iff] at h0; subst h0
          linarith [show a ≤ 0 by simpa using hξ.1]
        let g : E → ℂ := SphereTestFunction.extendCLM τ
        have hg_cd : ContDiff ℝ ∞ g := (SphereTestFunction.extendCLM τ).smooth ⊤
        let P : 𝓓_{K}(ℝ, ℝ) →ₗ[ℝ] 𝓢(E, ℂ) :=
          { toFun f := (hasCompactSupport_radialSphericalFun
                (TestFunction.ofSupportedIn hK f).hasCompactSupport).toSchwartzMap
              (contDiff_radialSphericalFun (TestFunction.ofSupportedIn hK f).contDiff
                (TestFunction.ofSupportedIn hK f).tsupport_subset)
            map_add' f₁ f₂ := by
              ext ξ
              change radialSphericalFun τ (f₁ + f₂) ξ =
                radialSphericalFun τ f₁ ξ + radialSphericalFun τ f₂ ξ
              by_cases h : ξ = 0 <;> simp [h, radialSphericalFun_of_ne_zero, add_mul]
            map_smul' c f := by
              ext ξ
              change radialSphericalFun τ (c • f) ξ = c • radialSphericalFun τ f ξ
              by_cases h : ξ = 0 <;>
                simp [h, radialSphericalFun_of_ne_zero, Complex.real_smul, mul_assoc] }
        change Continuous P
        refine WithSeminorms.continuous_of_isBounded
          (ContDiffMapSupportedIn.withSeminorms ℝ ℝ ℝ ⊤ K)
          (schwartz_withSeminorms ℝ E ℂ) P fun ⟨k, n⟩ ↦ ?_
        have hb_nn : 0 ≤ b := ha_pos.le.trans (ha_min hbK)
        obtain ⟨C, hC0, hC⟩ := exists_norm_iteratedFDeriv_radialSpherical_le hA_compact hA0 n
        let Mg : ℝ :=
          ((Finset.range (n + 1)).sup (SphereTestFunction.sphereTestSeminorm (E := E))) τ
        have hMg0 : 0 ≤ Mg := apply_nonneg _ _
        let Kcoeff : ℝ≥0 := ⟨b ^ k * (C * Mg), by positivity⟩
        refine ⟨Finset.range (n + 1), Kcoeff, fun f ↦ ?_⟩
        change SchwartzMap.seminorm ℝ k n (P f) ≤
          (Kcoeff : ℝ) * ((Finset.range (n + 1)).sup fun j ↦ N[ℝ]_{K, ⊤, j}) f
        refine SchwartzMap.seminorm_le_bound ℝ k n (P f) (by positivity) fun ξ ↦ ?_
        have hf0 : f 0 = 0 := f.zero_on_compl fun h0 ↦ lt_irrefl (0 : ℝ) (hK h0)
        have hcoe : (P f : E → ℂ) = fun η : E ↦ (f ‖η‖ : ℂ) * g (radialProj η) := by
          ext η
          change radialSphericalFun τ f η = _
          dsimp only [g]
          rw [radialSphericalFun_eq_mul_extend hf0, SphereTestFunction.extendCLM_apply]
        by_cases hξA : ξ ∈ A
        · have hξ0 : ξ ∈ ({0}ᶜ : Set E) := hA0 hξA
          have hpow : ‖ξ‖ ^ k ≤ b ^ k := pow_le_pow_left₀ (norm_nonneg ξ) hξA.2 k
          rw [hcoe, ← iteratedFDerivWithin_of_isOpen n isOpen_compl_singleton hξ0]
          have hderiv := hC f.contDiff hg_cd
            (apply_nonneg ((Finset.range (n + 1)).sup fun j ↦ N[ℝ]_{K, ⊤, j}) f) hMg0
            (fun i hi r ↦ (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top
              ℝ (f := f) (x := r)).trans
                (Seminorm.le_def.mp (Finset.le_sup (f := fun j ↦ N[ℝ]_{K, ⊤, j})
                  (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))) f))
            (fun i hi u _ ↦ by
              have hle1 : ‖iteratedFDeriv ℝ i g u‖ ≤
                  SphereTestFunction.sphereTestSeminorm i τ := by
                rw [SphereTestFunction.sphereTestSeminorm_eq_seminorm_extendCLM]
                simpa [g] using (SphereTestFunction.extendCLM τ).le_seminorm ℂ 0 i u
              exact hle1.trans (Seminorm.le_def.mp
                (Finset.le_sup (f := SphereTestFunction.sphereTestSeminorm (E := E))
                  (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))) τ))
            ξ hξA
          refine (mul_le_mul hpow hderiv (norm_nonneg _) (by positivity)).trans_eq ?_
          change b ^ k * (C * _ * Mg) = (b ^ k * (C * Mg)) * _
          ring
        · have hnotK : ξ ∉ (fun η : E ↦ ‖η‖) ⁻¹' (K : Set ℝ) :=
            fun hm ↦ hξA ⟨ha_min hm, hb_max hm⟩
          have hev0 : (P f : E → ℂ) =ᶠ[𝓝 ξ] 0 := by
            filter_upwards [(K.isCompact.isClosed.preimage continuous_norm).isOpen_compl.mem_nhds
              hnotK] with η hη
            rw [hcoe]; simp [f.zero_on_compl hη]
          rw [(hev0.iteratedFDeriv ℝ n).eq_of_nhds]
          have hrhs : 0 ≤ (Kcoeff : ℝ) *
              ((Finset.range (n + 1)).sup fun j ↦ N[ℝ]_{K, ⊤, j}) f :=
            mul_nonneg Kcoeff.coe_nonneg (apply_nonneg _ _)
          cases n <;> simpa using hrhs)

/-- Evaluation formula for `radialSphericalSchwartzCLM`. -/
theorem radialSphericalSchwartzCLM_def (τ : SphereTestFunction E)
    (ρ : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℝ)) (ξ : E) :
    radialSphericalSchwartzCLM τ ρ ξ = radialSphericalFun τ ρ ξ :=
  HasCompactSupport.toSchwartzMap_toFun
    (hasCompactSupport_radialSphericalFun (τ := τ) ρ.hasCompactSupport)
    (contDiff_radialSphericalFun ρ.contDiff ρ.tsupport_subset) ξ

@[simp, grind =]
theorem radialSphericalSchwartzCLM_apply_zero (τ : SphereTestFunction E)
    (ρ : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℝ)) :
    radialSphericalSchwartzCLM τ ρ 0 = 0 := by
  rw [radialSphericalSchwartzCLM_def, radialSphericalFun_zero]

/-- For `ξ ≠ 0`, `radialSphericalSchwartzCLM τ ρ ξ = (ρ ‖ξ‖ : ℂ) * τ (ξ / ‖ξ‖)`. -/
theorem radialSphericalSchwartzCLM_apply_of_ne_zero (τ : SphereTestFunction E)
    (ρ : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℝ)) {ξ : E} (hξ : ξ ≠ 0) :
    radialSphericalSchwartzCLM τ ρ ξ =
      (ρ ‖ξ‖ : ℂ) * τ ⟨radialProj ξ, radialProj_mem_sphere hξ⟩ := by
  rw [radialSphericalSchwartzCLM_def, radialSphericalFun_of_ne_zero τ ρ hξ]

private theorem tsupport_radialSphericalSchwartzCLM_subset (τ : SphereTestFunction E)
    (ρ : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℝ)) :
    tsupport (radialSphericalSchwartzCLM τ ρ : E → ℂ) ⊆
      (fun ξ : E ↦ ‖ξ‖) ⁻¹' tsupport (ρ : ℝ → ℝ) := by
  refine closure_minimal (fun ξ hξ ↦ subset_tsupport (ρ : ℝ → ℝ) fun h0 ↦ hξ ?_)
    ((isClosed_tsupport _).preimage continuous_norm)
  by_cases h : ξ = 0
  · subst h; exact radialSphericalSchwartzCLM_apply_zero τ ρ
  · rw [radialSphericalSchwartzCLM_apply_of_ne_zero τ ρ h]; simp [h0]

/-- The spherical-radial distribution `𝓓'((0, ∞), ℂ)` associated with `T : 𝓢'(E, ℂ)` and
`τ : SphereTestFunction E`, pairing `ρ ∈ 𝓓((0, ∞), ℝ)` with `T (radialSphericalSchwartzCLM τ ρ)`. -/
def sphericalRadialDist (T : 𝓢'(E, ℂ)) (τ : SphereTestFunction E) :
    𝓓'(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ) where
  toFun ρ := T (radialSphericalSchwartzCLM τ ρ)
  map_add' _ _ := by simp
  map_smul' c ρ := by
    change T (radialSphericalSchwartzCLM τ (c • ρ)) = c • T (radialSphericalSchwartzCLM τ ρ)
    rw [map_smul, ← algebraMap_smul ℂ c (radialSphericalSchwartzCLM τ ρ), map_smul,
      algebraMap_smul]
  cont := T.continuous.comp (radialSphericalSchwartzCLM τ).continuous

/-- Definitional unfolding of `sphericalRadialDist`. -/
theorem sphericalRadialDist_def {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (T : 𝓢'(F, ℂ)) (τ : SphereTestFunction F)
    (ρ : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℝ)) :
    sphericalRadialDist T τ ρ = T (radialSphericalSchwartzCLM τ ρ) := rfl

@[simp, grind =]
theorem sphericalRadialDist_apply {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (T : 𝓢'(F, ℂ)) (τ : SphereTestFunction F)
    (ρ : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℝ)) :
    sphericalRadialDist T τ ρ = T (radialSphericalSchwartzCLM τ ρ) := rfl

/-- If `Distribution.dsupport T ⊆ Metric.sphere (0 : E) 1`, then for every spherical test function
`τ : SphereTestFunction E`, `sphericalRadialDist T τ` has distributional support contained in
`{(1 : ℝ)}`. -/
theorem dsupport_sphericalRadialDist_subset_one {T : 𝓢'(E, ℂ)}
    (hT : Distribution.dsupport T ⊆ Metric.sphere (0 : E) 1) (τ : SphereTestFunction E) :
    Distribution.dsupport (sphericalRadialDist T τ) ⊆ {(1 : ℝ)} := by
  have hvan : Distribution.IsVanishingOn (sphericalRadialDist T τ) ({(1 : ℝ)}ᶜ) := by
    intro ρ hρ
    rw [sphericalRadialDist_apply]
    refine TemperedDistribution.apply_eq_zero_of_disjoint_dsupport (Disjoint.mono_right hT ?_)
    rw [Set.disjoint_left]
    intro ξ hξ hsph
    exact hρ (tsupport_radialSphericalSchwartzCLM_subset τ ρ hξ) (mem_sphere_zero_iff_norm.mp hsph)
  simpa using
    ((Distribution.isVanishingOn_iff_disjoint_dsupport (sphericalRadialDist T τ)
      isClosed_singleton.isOpen_compl).mp hvan).symm.subset_compl_left

/-- Continuous `ℂ`-linear polar test-function synthesis in the spherical slot
`SphereTestFunction E →L[ℂ] 𝓢(E, ℂ)` for a fixed radial test function `ρ ∈ 𝓓((0, ∞), ℝ)`. -/
def radialSphericalFromSphereCLM (ρ : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℝ)) :
    SphereTestFunction E →L[ℂ] 𝓢(E, ℂ) :=
  let L : SphereTestFunction E →ₗ[ℂ] 𝓢(E, ℂ) :=
    { toFun := fun τ ↦ radialSphericalSchwartzCLM τ ρ
      map_add' := fun τ₁ τ₂ ↦ by
        ext ξ
        rw [radialSphericalSchwartzCLM_def, add_apply, radialSphericalSchwartzCLM_def,
          radialSphericalSchwartzCLM_def]
        by_cases h : ξ = 0 <;> simp [h, radialSphericalFun_of_ne_zero, mul_add]
      map_smul' := fun c τ ↦ by
        ext ξ
        rw [radialSphericalSchwartzCLM_def, smul_apply, radialSphericalSchwartzCLM_def,
          smul_eq_mul, RingHom.id_apply]
        by_cases h : ξ = 0 <;> simp [h, radialSphericalFun_of_ne_zero, mul_left_comm] }
  { toLinearMap := L
    cont := by
      refine WithSeminorms.continuous_of_isBounded
        (SphereTestFunction.withSeminorms_sphereTestSeminorm (E := E))
        (schwartz_withSeminorms ℂ E ℂ) L fun ⟨k, n⟩ ↦ ?_
      rcases (tsupport (ρ : ℝ → ℝ)).eq_empty_or_nonempty with h_emp | h_ne
      · refine ⟨∅, 0, fun τ ↦ ?_⟩
        have hzero : L τ = 0 := by
          ext ξ
          change radialSphericalSchwartzCLM τ ρ ξ = 0
          by_cases hξ : ξ = 0
          · subst hξ; exact radialSphericalSchwartzCLM_apply_zero τ ρ
          · rw [radialSphericalSchwartzCLM_apply_of_ne_zero τ ρ hξ]
            have h0 : ρ ‖ξ‖ = 0 := image_eq_zero_of_notMem_tsupport (by simp [h_emp])
            simp [h0]
        simp [hzero]
      · obtain ⟨a, ha_mem, ha_min⟩ :=
          ρ.hasCompactSupport.isCompact.exists_isMinOn h_ne continuousOn_id
        obtain ⟨b, hb_mem, hb_max⟩ :=
          ρ.hasCompactSupport.isCompact.exists_isMaxOn h_ne continuousOn_id
        have ha_pos : 0 < a := ρ.tsupport_subset ha_mem
        have hb_nonneg : 0 ≤ b := ha_pos.le.trans (ha_min hb_mem)
        let A : Set E := {ξ : E | a ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ b}
        have hA_compact : IsCompact A :=
          (isCompact_closedBall (0 : E) b).of_isClosed_subset
            ((isClosed_le continuous_const continuous_norm).inter
              (isClosed_le continuous_norm continuous_const))
            fun _ hξ ↦ mem_closedBall_zero_iff.mpr hξ.2
        have hA0 : A ⊆ ({0}ᶜ : Set E) := fun ξ hξ h0 ↦ by
          rw [mem_singleton_iff] at h0; subst h0
          linarith [show a ≤ 0 by simpa using hξ.1]
        obtain ⟨C, hC0, hC⟩ := exists_norm_iteratedFDeriv_radialSpherical_le hA_compact hA0 n
        let Kρ : Compacts ℝ := ⟨tsupport (ρ : ℝ → ℝ), ρ.hasCompactSupport⟩
        let ρK : 𝓓_{Kρ}(ℝ, ℝ) := ContDiffMapSupportedIn.of_support_subset ρ.contDiff subset_closure
        let Mρ : ℝ := ((Finset.range (n + 1)).sup fun j ↦ N[ℝ]_{Kρ, ⊤, j}) ρK
        have hMρ0 : 0 ≤ Mρ := apply_nonneg _ _
        let Kcoeff : ℝ≥0 := ⟨b ^ k * (C * Mρ), by positivity⟩
        refine ⟨Finset.range (n + 1), Kcoeff, fun τ ↦ ?_⟩
        change SchwartzMap.seminorm ℂ k n (L τ) ≤
          (Kcoeff : ℝ) * ((Finset.range (n + 1)).sup
            (SphereTestFunction.sphereTestSeminorm (E := E))) τ
        refine SchwartzMap.seminorm_le_bound ℂ k n (L τ) (by positivity) fun ξ ↦ ?_
        have hρ0 : ρ 0 = 0 :=
          image_eq_zero_of_notMem_tsupport fun h0 ↦ lt_irrefl (0 : ℝ) (ρ.tsupport_subset h0)
        have hcoe : (L τ : E → ℂ) =
            fun η : E ↦ (ρ ‖η‖ : ℂ) * (SphereTestFunction.extendCLM τ) (radialProj η) := by
          ext η
          change radialSphericalSchwartzCLM τ ρ η = _
          rw [radialSphericalSchwartzCLM_def, radialSphericalFun_eq_mul_extend hρ0,
            SphereTestFunction.extendCLM_apply]
        by_cases hξA : ξ ∈ A
        · have hξ0 : ξ ∈ ({0}ᶜ : Set E) := hA0 hξA
          have hpow : ‖ξ‖ ^ k ≤ b ^ k := pow_le_pow_left₀ (norm_nonneg ξ) hξA.2 k
          rw [hcoe, ← iteratedFDerivWithin_of_isOpen n isOpen_compl_singleton hξ0]
          have hderiv := hC ρ.contDiff
            ((SphereTestFunction.extendCLM τ).smooth ⊤) hMρ0
            (apply_nonneg
              ((Finset.range (n + 1)).sup (SphereTestFunction.sphereTestSeminorm (E := E))) τ)
            (fun i hi r ↦ (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top
              ℝ (f := ρK) (x := r)).trans
                (Seminorm.le_def.mp (Finset.le_sup (f := fun j ↦ N[ℝ]_{Kρ, ⊤, j})
                  (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))) ρK))
            (fun i hi u _ ↦ by
              have hle1 : ‖iteratedFDeriv ℝ i (SphereTestFunction.extendCLM τ : E → ℂ) u‖ ≤
                  SphereTestFunction.sphereTestSeminorm i τ := by
                rw [SphereTestFunction.sphereTestSeminorm_eq_seminorm_extendCLM]
                simpa using (SphereTestFunction.extendCLM τ).le_seminorm ℂ 0 i u
              exact hle1.trans (Seminorm.le_def.mp
                (Finset.le_sup (f := SphereTestFunction.sphereTestSeminorm (E := E))
                  (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))) τ))
            ξ hξA
          refine (mul_le_mul hpow hderiv (norm_nonneg _) (by positivity)).trans_eq ?_
          change b ^ k * (C * Mρ * _) = (b ^ k * (C * Mρ)) * _
          ring
        · have hnot_supp : ξ ∉ (fun η : E ↦ ‖η‖) ⁻¹' tsupport (ρ : ℝ → ℝ) :=
            fun hm ↦ hξA ⟨ha_min hm, hb_max hm⟩
          have hev0 : (L τ : E → ℂ) =ᶠ[𝓝 ξ] 0 := by
            filter_upwards [((isClosed_tsupport (ρ : ℝ → ℝ)).preimage
              continuous_norm).isOpen_compl.mem_nhds hnot_supp] with η hη
            change radialSphericalSchwartzCLM τ ρ η = 0
            exact image_eq_zero_of_notMem_tsupport
              fun hm ↦ hη (tsupport_radialSphericalSchwartzCLM_subset τ ρ hm)
          rw [(hev0.iteratedFDeriv ℝ n).eq_of_nhds]
          have hrhs : 0 ≤ (Kcoeff : ℝ) * ((Finset.range (n + 1)).sup
              (SphereTestFunction.sphereTestSeminorm (E := E))) τ :=
            mul_nonneg Kcoeff.coe_nonneg (apply_nonneg _ _)
          cases n <;> simpa using hrhs }

@[simp]
theorem radialSphericalFromSphereCLM_apply {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (ρ : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℝ)) (τ : SphereTestFunction F) :
    radialSphericalFromSphereCLM ρ τ = radialSphericalSchwartzCLM τ ρ := rfl

/-- Continuous `ℂ`-linear spherical jet functional `c_k ∈ 𝓓'(S^{d-1})` associated with
`T : 𝓢'(E, ℂ)` and a radial cutoff `χ ∈ 𝓓((0, ∞), ℝ)`, mapping `τ : SphereTestFunction E` to
`sphericalRadialDist T τ (TestFunction.taylorBasis 1 χ k)`. -/
def sphericalJetCoeff (T : 𝓢'(E, ℂ)) (χ : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℝ))
    (k : ℕ) : SphereDistribution E :=
  (T : 𝓢(E, ℂ) →L[ℂ] ℂ).comp (radialSphericalFromSphereCLM (TestFunction.taylorBasis 1 χ k))

/-- Definitional unfolding of `sphericalJetCoeff`. -/
theorem sphericalJetCoeff_def {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (T : 𝓢'(F, ℂ)) (χ : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℝ))
    (k : ℕ) (τ : SphereTestFunction F) :
    sphericalJetCoeff T χ k τ = sphericalRadialDist T τ (TestFunction.taylorBasis 1 χ k) := rfl

@[simp, grind =]
theorem sphericalJetCoeff_apply {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (T : 𝓢'(F, ℂ)) (χ : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℝ))
    (k : ℕ) (τ : SphereTestFunction F) :
    sphericalJetCoeff T χ k τ = sphericalRadialDist T τ (TestFunction.taylorBasis 1 χ k) := rfl

private theorem sum_deltaDerivSMul_one_eq_sum_sphericalJetCoeff {T : 𝓢'(E, ℂ)}
    {χ : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℝ)} (τ : SphereTestFunction E)
    (ρ : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℝ)) (m : ℕ) :
    (∑ k ∈ Finset.range (m + 1),
      Distribution.deltaDerivSMul 1 k
        ((-1 : ℝ) ^ k • sphericalRadialDist T τ (TestFunction.taylorBasis 1 χ k))) ρ =
      ∑ k ∈ Finset.range (m + 1),
        sphericalJetCoeff T χ k τ * ((iteratedDeriv k (ρ : ℝ → ℝ) 1 : ℝ) : ℂ) := by
  simp only [FunLike.coe_sum, Finset.sum_apply, Distribution.deltaDerivSMul_apply,
    sphericalJetCoeff_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_smul, Complex.real_smul]; push_cast
  have h1 : (-1 : ℂ) ^ k * iteratedDeriv k (ρ : ℝ → ℝ) 1 * (-1 : ℂ) ^ k =
      ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) * iteratedDeriv k (ρ : ℝ → ℝ) 1 := by ring
  have h2 : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by rw [← mul_pow]; norm_num
  rw [h1, h2, one_mul]; ring

/-- **Point-supported radial jet expansion in spherical coordinates**: if
`Distribution.dsupport T ⊆ Metric.sphere (0 : E) 1` and `χ ∈ 𝓓((0, ∞), ℝ)` equals `1` near `1`,
then for every `τ : SphereTestFunction E` there exists `M : ℕ` such that for all `ρ ∈ 𝓓((0, ∞), ℝ)`,
`sphericalRadialDist T τ ρ = ∑ k ∈ Finset.range (M + 1), sphericalJetCoeff T χ k τ *
(iteratedDeriv k ρ 1 : ℂ)`. -/
theorem exists_point_structure_sphericalRadialDist {T : 𝓢'(E, ℂ)}
    (hT : Distribution.dsupport T ⊆ Metric.sphere (0 : E) 1)
    {χ : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℝ)} (hχ : (χ : ℝ → ℝ) =ᶠ[𝓝 (1 : ℝ)] 1)
    (τ : SphereTestFunction E) :
    ∃ M : ℕ, ∀ ρ : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℝ),
      sphericalRadialDist T τ ρ =
        ∑ k ∈ Finset.range (M + 1),
          sphericalJetCoeff T χ k τ * ((iteratedDeriv k (ρ : ℝ → ℝ) 1 : ℝ) : ℂ) := by
  obtain ⟨M, hM, -⟩ :=
    Distribution.exists_eq_sum_deltaDerivSMul_of_dsupport_subset_singleton hχ
      (dsupport_sphericalRadialDist_subset_one hT τ)
  exact ⟨M, fun ρ ↦ (congrArg (· ρ) (hM M le_rfl)).trans
    (sum_deltaDerivSMul_one_eq_sum_sphericalJetCoeff τ ρ M)⟩

end FiniteDimSpherical

end SphericalCoordinates

/-! ### Step 4: Annular non-vanishing of the symbol quotient and radial Taylor jet determination -/

section Step4

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Annular non-vanishing and smooth invertibility of `radialSymbolQuotient`**: if `P : E → ℂ` is
smooth away from `0` and satisfies `HasUniformFlatnessOrder P N`, then there exists
`ε ∈ Set.Ioo (0 : ℝ) (1 / 2)` such that `radialSymbolQuotient N P` is non-vanishing and has smooth
reciprocal on `{ξ : E | 1 - ε < ‖ξ‖ ∧ ‖ξ‖ < 1 + ε}`. -/
theorem exists_annulus_radialSymbolQuotient_ne_zero {P : E → ℂ}
    (hP : ContDiffOn ℝ ∞ P ({0}ᶜ)) {N : ℕ} (hflat : HasUniformFlatnessOrder P N) :
    ∃ ε ∈ Set.Ioo (0 : ℝ) (1 / 2),
      (∀ ξ : E, 1 - ε < ‖ξ‖ → ‖ξ‖ < 1 + ε → radialSymbolQuotient N P ξ ≠ 0) ∧
        ContDiffOn ℝ ∞ (fun ξ : E ↦ (radialSymbolQuotient N P ξ)⁻¹)
          {ξ : E | 1 - ε < ‖ξ‖ ∧ ‖ξ‖ < 1 + ε} := by
  let Q : E → ℂ := radialSymbolQuotient N P
  have hQ_cd : ContDiffOn ℝ ∞ Q ({0}ᶜ) := contDiffOn_radialSymbolQuotient N hP
  have hQ_sph : ∀ u ∈ Metric.sphere (0 : E) 1, Q u ≠ 0 := by
    intro u hu
    have hderiv_ne := ((hasUniformFlatnessOrder_iff_iterate_radialDeriv hP N).mp hflat).2 u hu
    rw [show Q u = radialSymbolQuotient N P u from rfl, radialSymbolQuotient_of_mem_sphere N P hu]
    exact div_ne_zero hderiv_ne (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (N + 1)))
  let U : Set E := {ξ : E | ξ ≠ 0 ∧ Q ξ ≠ 0}
  have hU_open : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    rintro ξ ⟨hξ0, hQξ⟩
    have hcont : ContinuousAt Q ξ :=
      hQ_cd.continuousOn.continuousAt (isOpen_compl_singleton.mem_nhds hξ0)
    filter_upwards [isOpen_compl_singleton.mem_nhds hξ0,
      hcont.eventually (isOpen_compl_singleton.mem_nhds hQξ)] with η hη0 hQη
    exact ⟨hη0, hQη⟩
  have hsph_U : Metric.sphere (0 : E) 1 ⊆ U := fun u hu ↦
    ⟨by rintro rfl; simp at hu, hQ_sph u hu⟩
  let Kbad : Set E := Uᶜ ∩ Metric.closedBall (0 : E) 2
  have hKbad_compact : IsCompact Kbad :=
    (isCompact_closedBall (0 : E) 2).of_isClosed_subset
      (hU_open.isClosed_compl.inter isClosed_closedBall) inter_subset_right
  obtain ⟨ε, hε_mem, hε_ne⟩ :
      ∃ ε ∈ Set.Ioo (0 : ℝ) (1 / 2), ∀ ξ : E, 1 - ε < ‖ξ‖ → ‖ξ‖ < 1 + ε → Q ξ ≠ 0 := by
    rcases Kbad.eq_empty_or_nonempty with h_emp | h_ne
    · refine ⟨1 / 4, ⟨by norm_num, by norm_num⟩, fun ξ h1 h2 ↦ ?_⟩
      have hξU : ξ ∈ U := by
        by_contra hnotU
        have hmem : ξ ∈ Kbad := ⟨hnotU, mem_closedBall_zero_iff.mpr (by linarith)⟩
        rw [h_emp] at hmem
        exact hmem
      exact hξU.2
    · obtain ⟨ξ₀, hξ₀K, hξ₀_min⟩ := hKbad_compact.exists_isMinOn h_ne
        (continuous_abs.comp (continuous_norm.sub continuous_const)).continuousOn
      have hξ₀_not_sph : ξ₀ ∉ Metric.sphere (0 : E) 1 := fun hs ↦ hξ₀K.1 (hsph_U hs)
      have hdist_pos : 0 < |‖ξ₀‖ - 1| :=
        abs_pos.mpr (sub_ne_zero.mpr (by simpa [mem_sphere_zero_iff_norm] using hξ₀_not_sph))
      let ε : ℝ := min (1 / 4) (|‖ξ₀‖ - 1| / 2)
      have hε_pos : 0 < ε := lt_min (by norm_num) (half_pos hdist_pos)
      have hε_lt : ε < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
      refine ⟨ε, ⟨hε_pos, hε_lt⟩, fun ξ h1 h2 ↦ ?_⟩
      have hξU : ξ ∈ U := by
        by_contra hnotU
        have hle2 : ‖ξ‖ ≤ 2 := by linarith
        have hmin : |‖ξ₀‖ - 1| ≤ |‖ξ‖ - 1| := hξ₀_min ⟨hnotU, mem_closedBall_zero_iff.mpr hle2⟩
        have habs : |‖ξ‖ - 1| < ε := abs_lt.mpr ⟨by linarith, by linarith⟩
        have hε_le : ε ≤ |‖ξ₀‖ - 1| / 2 := min_le_right _ _
        linarith
      exact hξU.2
  refine ⟨ε, hε_mem, hε_ne, ?_⟩
  intro ξ ⟨h1, h2⟩
  have hξ0 : ξ ≠ 0 := fun h0 ↦ by subst h0; norm_num at h1; linarith [hε_mem.2]
  exact ((hQ_cd.contDiffAt (isOpen_compl_singleton.mem_nhds hξ0)).inv
    (hε_ne ξ h1 h2)).contDiffWithinAt

/-- **Radial Taylor jet determination with adapted sphere cutoff**: if `P` is an admissible symbol
with zero set `Metric.sphere (0 : E) 1` and uniform flatness order `N`, `0 ∉ dsupport T`, and `T`
annihilates `P * ψ` for all `ψ ∈ Ψ(E)`, then there exists an admissible sphere cutoff `Λ` equal to
`1` near `Metric.sphere (0 : E) 1` such that `T φ = T (jetExtendWithCLM hΛ N ...)` for all
`φ : 𝓢(E, ℂ)`. -/
theorem exists_isSphereCutoff_apply_eq_jetExtendWithCLM_of_admissibleMul_eq_zero {P : E → ℂ}
    (hP : SchwartzMap.IsAdmissibleSymbol P) (hzero : HasSphereZeroSet P) {N : ℕ}
    (hflat : HasUniformFlatnessOrder P N) {T : 𝓢'(E, ℂ)}
    (h0 : (0 : E) ∉ Distribution.dsupport T)
    (hdiv : ∀ ψ : SchwartzMap.psiSubmodule E,
      T ((SchwartzMap.admissibleMulCLM hP ψ : SchwartzMap.psiSubmodule E) : 𝓢(E, ℂ)) = 0) :
    ∃ (Λ : E → ℝ) (hΛ : IsSphereCutoff Λ),
      Λ =ᶠ[𝓝ˢ (Metric.sphere (0 : E) 1)] 1 ∧
        ∀ φ : 𝓢(E, ℂ),
          T φ = T (SphereTestFunction.jetExtendWithCLM hΛ N
            (fun k ↦ SchwartzMap.radialDerivSphereRestrictCLM k.1 φ)) := by
  have hsupp : Distribution.dsupport T ⊆ Metric.sphere (0 : E) 1 :=
    dsupport_subset_sphere_of_zero_notMem_dsupport_of_admissibleMul_eq_zero hP hzero h0 hdiv
  obtain ⟨ε, ⟨hε_pos, hε_lt⟩, hQ_ne, hQ_inv_cd⟩ :=
    exists_annulus_radialSymbolQuotient_ne_zero hP.contDiffOn hflat
  let b : ContDiffBump (1 : ℝ) := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  let Λ : E → ℝ := fun ξ ↦ b ‖ξ‖
  have hΛ_zero_in : ∀ ξ : E, ‖ξ‖ ≤ 1 - ε / 2 → Λ ξ = 0 := fun ξ hξ ↦
    b.zero_of_le_dist (by
      rw [Real.dist_eq, show b.rOut = ε / 2 by rfl, abs_of_nonpos (by linarith)]
      linarith)
  have hΛ_zero_out : ∀ ξ : E, 1 + ε / 2 ≤ ‖ξ‖ → Λ ξ = 0 := fun ξ hξ ↦
    b.zero_of_le_dist (by
      rw [Real.dist_eq, show b.rOut = ε / 2 by rfl, abs_of_nonneg (by linarith)]
      linarith)
  have hΛ_one : ∀ ξ : E, 1 - ε / 4 ≤ ‖ξ‖ → ‖ξ‖ ≤ 1 + ε / 4 → Λ ξ = 1 := fun ξ h1 h2 ↦
    b.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, show b.rIn = ε / 4 by rfl, abs_le]
      exact ⟨by linarith, by linarith⟩)
  have hΛ_cd : ContDiff ℝ ∞ Λ := by
    rw [contDiff_iff_contDiffAt]
    intro ξ
    by_cases hξ : ξ = 0
    · subst hξ
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds (0 : E) (by norm_num : (0 : ℝ) < 1 / 2)] with η hη
      have hlt : ‖η‖ < 1 / 2 := mem_ball_zero_iff.mp hη
      exact hΛ_zero_in η (by linarith)
    · exact b.contDiff.contDiffAt.comp ξ (contDiffAt_norm ℝ hξ)
  have hΛ_tsupp_ann : tsupport Λ ⊆ {ξ : E | 1 - ε / 2 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 1 + ε / 2} := by
    refine closure_minimal (fun ξ hξ ↦ ?_)
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
    by_contra hnot
    rw [Set.mem_ofPred_eq, not_and_or, not_le, not_le] at hnot
    exact hnot.elim (fun h1 ↦ hξ (hΛ_zero_in ξ h1.le)) (fun h2 ↦ hξ (hΛ_zero_out ξ h2.le))
  have hΛ_comp : HasCompactSupport Λ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) 2) fun ξ hξ ↦
      mem_closedBall_zero_iff.mpr
        (by linarith [(hΛ_tsupp_ann (subset_tsupport Λ hξ)).2])
  have hΛ_cutoff : IsSphereCutoff Λ := by
    rw [isSphereCutoff_iff]
    refine ⟨hΛ_cd, hΛ_comp, hΛ_tsupp_ann.trans fun ξ hξ ↦
      ⟨mem_ball_zero_iff.mpr (by linarith [hξ.2, hε_lt]), fun h0 ↦ ?_⟩, fun ξ hξ ↦ ?_⟩
    · rw [mem_singleton_iff] at h0; subst h0
      have h0_ge : 1 - ε / 2 ≤ 0 := by simpa using hξ.1
      linarith
    · have h1 : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
      exact hΛ_one ξ (by linarith) (by linarith)
  let U_in : Set E := {ξ : E | 1 - ε / 4 < ‖ξ‖ ∧ ‖ξ‖ < 1 + ε / 4}
  have hU_in_open : IsOpen U_in :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hsph_U_in : Metric.sphere (0 : E) 1 ⊆ U_in := fun ξ hξ ↦ by
    have h1 : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
    exact ⟨by linarith, by linarith⟩
  have hΛ_nhds : Λ =ᶠ[𝓝ˢ (Metric.sphere (0 : E) 1)] 1 :=
    Filter.eventuallyEq_of_mem (hU_in_open.mem_nhdsSet.mpr hsph_U_in) fun ξ hξ ↦
      hΛ_one ξ hξ.1.le hξ.2.le
  refine ⟨Λ, hΛ_cutoff, hΛ_nhds, fun φ ↦ ?_⟩
  let Aε : Set E := {ξ : E | 1 - ε < ‖ξ‖ ∧ ‖ξ‖ < 1 + ε}
  have hAε_open : IsOpen Aε :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  let ψFun : E → ℂ := fun ξ ↦
    (Λ ξ : ℂ) * (radialSymbolQuotient N P ξ)⁻¹ * radialJetRemainder N φ ξ
  have hψ_smooth : ContDiff ℝ ∞ ψFun := by
    rw [contDiff_iff_contDiffAt]
    intro ξ
    by_cases hξA : ξ ∈ Aε
    · have hξ0 : ξ ≠ 0 := fun h0 ↦ by
        subst h0
        have h0_gt : 1 - ε < 0 := by simpa using hξA.1
        linarith
      exact (((Complex.ofRealCLM.contDiff.comp hΛ_cd).contDiffAt.mul
        (hQ_inv_cd.contDiffAt (hAε_open.mem_nhds hξA))).mul
        ((contDiffOn_radialJetRemainder N φ).contDiffAt (isOpen_compl_singleton.mem_nhds hξ0)))
    · have hnot : ξ ∉ tsupport Λ := fun hm ↦
        hξA ⟨by linarith [(hΛ_tsupp_ann hm).1], by linarith [(hΛ_tsupp_ann hm).2]⟩
      refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport Λ).isOpen_compl.mem_nhds hnot] with η hη
      simp [ψFun, image_eq_zero_of_notMem_tsupport hη]
  have hψ_comp : HasCompactSupport ψFun :=
    hΛ_comp.mono fun ξ hξ hΛ0 ↦ hξ (by simp [ψFun, hΛ0])
  let ψ₀ : 𝓢(E, ℂ) := hψ_comp.toSchwartzMap hψ_smooth
  have hψ₀_tsupp : tsupport (ψ₀ : E → ℂ) ⊆ tsupport Λ := by
    refine closure_minimal (fun ξ hξ ↦ subset_tsupport Λ fun hΛ0 ↦ hξ ?_) (isClosed_tsupport Λ)
    change ψFun ξ = 0
    simp [ψFun, hΛ0]
  have hdisj : Disjoint (tsupport (ψ₀ : E → ℂ)) ({0} : Set E) := by
    rw [disjoint_singleton_right]
    exact fun h0 ↦ ((isSphereCutoff_iff Λ).mp hΛ_cutoff).2.2.1 (hψ₀_tsupp h0) |>.2 rfl
  have hψ₀_psi : ψ₀ ∈ SchwartzMap.psiSubmodule E :=
    SchwartzMap.psiSubmodule_def (E := E) ▸ SchwartzMap.mem_flatSubmodule_of_disjoint_tsupport hdisj
  let jetφ : 𝓢(E, ℂ) := SphereTestFunction.jetExtendWithCLM hΛ_cutoff N
    (fun k ↦ SchwartzMap.radialDerivSphereRestrictCLM k.1 φ)
  have hev : ((φ - jetφ : 𝓢(E, ℂ)) : E → ℂ) =ᶠ[𝓝ˢ (Distribution.dsupport T)]
      (((SchwartzMap.admissibleMulCLM hP ⟨ψ₀, hψ₀_psi⟩ : SchwartzMap.psiSubmodule E) :
        𝓢(E, ℂ)) : E → ℂ) := by
    refine Filter.eventuallyEq_of_mem (hU_in_open.mem_nhdsSet.mpr (hsupp.trans hsph_U_in))
      fun ξ hξ ↦ ?_
    have h1 : 1 - ε < ‖ξ‖ := by linarith [hξ.1]
    have h2 : ‖ξ‖ < 1 + ε := by linarith [hξ.2]
    have hξ0 : ξ ≠ 0 := fun h0 ↦ by subst h0; norm_num at h1; linarith
    have hΛ1 : Λ ξ = 1 := hΛ_one ξ hξ.1.le hξ.2.le
    rw [sub_apply, sub_jetExtendWithCLM_eq_norm_sub_one_pow_mul hΛ_cutoff N φ hξ0 hΛ1,
      SchwartzMap.admissibleMulCLM_apply_coe]
    change ((‖ξ‖ - 1 : ℝ) : ℂ) ^ (N + 1) * radialJetRemainder N φ ξ = P ξ * ψFun ξ
    dsimp only [ψFun]
    rw [eq_norm_sub_one_pow_mul_radialSymbolQuotient hP.contDiffOn
      hflat.vanishesToOrderOnSphere hξ0, hΛ1, Complex.ofReal_one, one_mul]
    have hQξ : radialSymbolQuotient N P ξ ≠ 0 := hQ_ne ξ h1 h2
    calc ((‖ξ‖ - 1 : ℝ) : ℂ) ^ (N + 1) * radialJetRemainder N φ ξ
        = ((‖ξ‖ - 1 : ℝ) : ℂ) ^ (N + 1) *
            (radialSymbolQuotient N P ξ * (radialSymbolQuotient N P ξ)⁻¹) *
            radialJetRemainder N φ ξ := by rw [mul_inv_cancel₀ hQξ, mul_one]
      _ = ((‖ξ‖ - 1 : ℝ) : ℂ) ^ (N + 1) * radialSymbolQuotient N P ξ *
            ((radialSymbolQuotient N P ξ)⁻¹ * radialJetRemainder N φ ξ) := by ring
  have hsub_eq : T (φ - jetφ) = 0 := by
    rw [TemperedDistribution.apply_eq_apply_of_eventuallyEq hev]
    exact hdiv ⟨ψ₀, hψ₀_psi⟩
  exact sub_eq_zero.mp (by rwa [map_sub] at hsub_eq)

/-- **Multi-layer classification of frequency division solutions**: if `P` is an admissible symbol
with zero set `Metric.sphere (0 : E) 1` and uniform flatness order `N`, `0 ∉ dsupport T`, and `T`
annihilates `P * ψ` for all `ψ ∈ Ψ(E)`, then `T` belongs to `IsMultiLayer N`. -/
theorem isMultiLayer_of_admissibleMul_eq_zero {P : E → ℂ}
    (hP : SchwartzMap.IsAdmissibleSymbol P) (hzero : HasSphereZeroSet P) {N : ℕ}
    (hflat : HasUniformFlatnessOrder P N) {T : 𝓢'(E, ℂ)}
    (h0 : (0 : E) ∉ Distribution.dsupport T)
    (hdiv : ∀ ψ : SchwartzMap.psiSubmodule E,
      T ((SchwartzMap.admissibleMulCLM hP ψ : SchwartzMap.psiSubmodule E) : 𝓢(E, ℂ)) = 0) :
    T.IsMultiLayer N := by
  obtain ⟨Λ, hΛ, hΛ_nhds, hjet⟩ :=
    exists_isSphereCutoff_apply_eq_jetExtendWithCLM_of_admissibleMul_eq_zero hP hzero hflat h0 hdiv
  exact (TemperedDistribution.isMultiLayer_iff_eq_jetExtendWithCLM hΛ hΛ_nhds N T).mpr hjet

/-- Under the hypotheses of `isMultiLayer_of_admissibleMul_eq_zero`, the action of `T` on any
Schwartz test function `φ` coincides with its action on the canonical radial Taylor jet extension
of order `N` along `Metric.sphere (0 : E) 1`. -/
theorem apply_eq_jetExtendCLM_of_admissibleMul_eq_zero {P : E → ℂ}
    (hP : SchwartzMap.IsAdmissibleSymbol P) (hzero : HasSphereZeroSet P) {N : ℕ}
    (hflat : HasUniformFlatnessOrder P N) {T : 𝓢'(E, ℂ)}
    (h0 : (0 : E) ∉ Distribution.dsupport T)
    (hdiv : ∀ ψ : SchwartzMap.psiSubmodule E,
      T ((SchwartzMap.admissibleMulCLM hP ψ : SchwartzMap.psiSubmodule E) : 𝓢(E, ℂ)) = 0)
    (φ : 𝓢(E, ℂ)) :
    T φ = T (SphereTestFunction.jetExtendCLM N
      (fun k ↦ SchwartzMap.radialDerivSphereRestrictCLM k.1 φ)) :=
  (TemperedDistribution.isMultiLayer_iff_eq_jetExtendCLM N T).mp
    (isMultiLayer_of_admissibleMul_eq_zero hP hzero hflat h0 hdiv) φ

end Step4

/-! ### Step 5: Vanishing of higher spherical jet coefficients and Main Theorem -/

section Step5AndMainTheorem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- If `P` is an admissible symbol with zero set `Metric.sphere (0 : E) 1` and uniform flatness
order `N`, `0 ∉ dsupport T`, and `T` annihilates `P * ψ` for all `ψ ∈ Ψ(E)`, then for every
`τ : SphereTestFunction E`, `sphericalRadialDist T τ` annihilates every radial test function
`ρ ∈ 𝓓((0, ∞), ℝ)` whose derivatives of order `≤ N` vanish at `1`. -/
theorem sphericalRadialDist_eq_zero_of_iteratedDeriv_eq_zero {P : E → ℂ}
    (hP : SchwartzMap.IsAdmissibleSymbol P) (hzero : HasSphereZeroSet P) {N : ℕ}
    (hflat : HasUniformFlatnessOrder P N) {T : 𝓢'(E, ℂ)}
    (h0 : (0 : E) ∉ Distribution.dsupport T)
    (hdiv : ∀ ψ : SchwartzMap.psiSubmodule E,
      T ((SchwartzMap.admissibleMulCLM hP ψ : SchwartzMap.psiSubmodule E) : 𝓢(E, ℂ)) = 0)
    (τ : SphereTestFunction E) {ρ : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℝ)}
    (hρ : ∀ k ≤ N, iteratedDeriv k (ρ : ℝ → ℝ) 1 = 0) :
    sphericalRadialDist T τ ρ = 0 := by
  have hML : T.IsMultiLayer N := isMultiLayer_of_admissibleMul_eq_zero hP hzero hflat h0 hdiv
  rw [sphericalRadialDist_apply]
  refine (TemperedDistribution.isMultiLayer_iff_forall_eq_zero_of_radialDeriv_eq_zero_on_sphere
    N T).mp hML (radialSphericalSchwartzCLM τ ρ) fun k hk u hu ↦ ?_
  have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
  have hu_ne : u ≠ 0 := by rintro rfl; norm_num at hu_norm
  have hray := iteratedDeriv_comp_smul_eq_iterate_radialDeriv
    ((radialSphericalSchwartzCLM τ ρ).smooth ⊤).contDiffOn hu k one_pos
  rw [one_smul] at hray
  rw [← hray]
  have hev : (fun s : ℝ ↦ radialSphericalSchwartzCLM τ ρ (s • u)) =ᶠ[𝓝 (1 : ℝ)]
      fun s : ℝ ↦ (ρ s : ℂ) * τ ⟨u, hu⟩ := by
    filter_upwards [isOpen_Ioi.mem_nhds one_pos] with s (hs : 0 < s)
    have hsu_ne : s • u ≠ 0 := smul_ne_zero hs.ne' hu_ne
    have hsu_norm : ‖s • u‖ = s := by rw [norm_smul, Real.norm_of_nonneg hs.le, hu_norm, mul_one]
    rw [radialSphericalSchwartzCLM_apply_of_ne_zero τ ρ hsu_ne, hsu_norm]
    congr 2
    ext
    have hdef : radialProj (s • u) = ‖s • u‖⁻¹ • (s • u) := rfl
    rw [Subtype.coe_mk, hdef, hsu_norm, inv_smul_smul₀ hs.ne']
  rw [hev.iteratedDeriv_eq k, iteratedDeriv_mul_const_field,
    iteratedDeriv_ofReal_comp (ρ.contDiff.of_le (mod_cast le_top)) k 1, hρ k hk,
    Complex.ofReal_zero, zero_mul]

/-- Under the hypotheses of `sphericalRadialDist_eq_zero_of_iteratedDeriv_eq_zero`, for any radial
cutoff `χ ∈ 𝓓((0, ∞), ℝ)` equal to `1` near `1`, all higher-order spherical jet coefficients
`sphericalJetCoeff T χ k` with `k > N` vanish identically in `SphereDistribution E`. -/
theorem sphericalJetCoeff_eq_zero_of_gt {P : E → ℂ}
    (hP : SchwartzMap.IsAdmissibleSymbol P) (hzero : HasSphereZeroSet P) {N : ℕ}
    (hflat : HasUniformFlatnessOrder P N) {T : 𝓢'(E, ℂ)}
    (h0 : (0 : E) ∉ Distribution.dsupport T)
    (hdiv : ∀ ψ : SchwartzMap.psiSubmodule E,
      T ((SchwartzMap.admissibleMulCLM hP ψ : SchwartzMap.psiSubmodule E) : 𝓢(E, ℂ)) = 0)
    {χ : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℝ)} (hχ : (χ : ℝ → ℝ) =ᶠ[𝓝 (1 : ℝ)] 1)
    {k : ℕ} (hk : N < k) :
    sphericalJetCoeff T χ k = 0 := by
  ext τ
  rw [sphericalJetCoeff_apply, zero_apply]
  refine sphericalRadialDist_eq_zero_of_iteratedDeriv_eq_zero hP hzero hflat h0 hdiv τ
    fun j hj ↦ ?_
  have hjk : j ≠ k := by omega
  rw [TestFunction.iteratedDeriv_taylorBasis_eq hχ j k, ite_eq_right_iff.mpr fun h ↦ (hjk h).elim]

/-- Under the hypotheses of `sphericalJetCoeff_eq_zero_of_gt`, the radial distribution
`sphericalRadialDist T τ` expands in spherical jet coefficients truncated at order `N`:
`sphericalRadialDist T τ ρ = ∑ k ∈ Finset.range (N + 1), sphericalJetCoeff T χ k τ *
(iteratedDeriv k ρ 1 : ℂ)`. -/
theorem sphericalRadialDist_eq_sum_range_of_admissibleMul_eq_zero {P : E → ℂ}
    (hP : SchwartzMap.IsAdmissibleSymbol P) (hzero : HasSphereZeroSet P) {N : ℕ}
    (hflat : HasUniformFlatnessOrder P N) {T : 𝓢'(E, ℂ)}
    (h0 : (0 : E) ∉ Distribution.dsupport T)
    (hdiv : ∀ ψ : SchwartzMap.psiSubmodule E,
      T ((SchwartzMap.admissibleMulCLM hP ψ : SchwartzMap.psiSubmodule E) : 𝓢(E, ℂ)) = 0)
    {χ : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℝ)} (hχ : (χ : ℝ → ℝ) =ᶠ[𝓝 (1 : ℝ)] 1)
    (τ : SphereTestFunction E) (ρ : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℝ)) :
    sphericalRadialDist T τ ρ =
      ∑ k ∈ Finset.range (N + 1),
        sphericalJetCoeff T χ k τ * ((iteratedDeriv k (ρ : ℝ → ℝ) 1 : ℝ) : ℂ) := by
  have hsupp := dsupport_subset_sphere_of_zero_notMem_dsupport_of_admissibleMul_eq_zero
    hP hzero h0 hdiv
  obtain ⟨M, hM, -⟩ :=
    Distribution.exists_eq_sum_deltaDerivSMul_of_dsupport_subset_singleton hχ
      (dsupport_sphericalRadialDist_subset_one hsupp τ)
  rw [(congrArg (· ρ) (hM (max M N) (le_max_left M N))).trans
    (sum_deltaDerivSMul_one_eq_sum_sphericalJetCoeff τ ρ (max M N))]
  symm
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_right M N)))
    fun k _ hk_not ↦ ?_
  have hk_gt : N < k := by rw [Finset.mem_range, not_lt] at hk_not; omega
  rw [sphericalJetCoeff_eq_zero_of_gt hP hzero hflat h0 hdiv hχ hk_gt, zero_apply, zero_mul]

section MainTheorem

variable [MeasurableSpace E] [BorelSpace E]

/-- **Generalized Liouville Theorem via Division (Canonical Tempered Form)**: let `P : E → ℂ` be an
admissible symbol on a finite-dimensional real inner product space `E` whose zero set is
`Metric.sphere (0 : E) 1` and which satisfies `HasUniformFlatnessOrder P N`. Then a tempered
distribution `v : 𝓢'(E, ℂ)` is a canonical solution of `P(i∇) v = 0` if and only if its physics
Fourier transform `fourierPhysCLM E ℂ v` is a multi-layer distribution on `Metric.sphere (0 : E) 1`
of order at most `N`. -/
theorem isCanonicalSolution_iff_isMultiLayer {P : E → ℂ}
    (hP : SchwartzMap.IsAdmissibleSymbol P) (hzero : HasSphereZeroSet P) {N : ℕ}
    (hflat : HasUniformFlatnessOrder P N) (v : 𝓢'(E, ℂ)) :
    IsCanonicalSolution hP v ↔ (TemperedDistribution.fourierPhysCLM E ℂ v).IsMultiLayer N := by
  refine ⟨fun hv ↦ ?_, isCanonicalSolution_of_isMultiLayer hP hflat.vanishesToOrderOnSphere⟩
  obtain ⟨h0, hdiv⟩ := (isCanonicalSolution_iff_division hP v).mp hv
  exact isMultiLayer_of_admissibleMul_eq_zero hP.comp_neg hzero.comp_neg hflat.comp_neg h0 hdiv

/-- **Generalized Liouville Theorem on Euclidean Space `Euc d`**: for an admissible symbol
`P : Euc d → ℂ` with zero set `Metric.sphere 0 1` and uniform flatness order `N`, `v : 𝓢'(Euc d, ℂ)`
is a canonical solution of `P(i∇) v = 0` if and only if `fourierPhysCLM (Euc d) ℂ v` is a
multi-layer distribution on `Metric.sphere 0 1` of order at most `N`. -/
theorem isCanonicalSolution_euclidean_iff_isMultiLayer {d : ℕ} {P : Euc d → ℂ}
    (hP : SchwartzMap.IsAdmissibleSymbol P) (hzero : HasSphereZeroSet P) {N : ℕ}
    (hflat : HasUniformFlatnessOrder P N) (v : 𝓢'(Euc d, ℂ)) :
    IsCanonicalSolution hP v ↔
      (TemperedDistribution.fourierPhysCLM (Euc d) ℂ v).IsMultiLayer N :=
  isCanonicalSolution_iff_isMultiLayer hP hzero hflat v

/-- **Generalized Liouville Theorem (Unique Multi-Layer Lizorkin Form)**: under
`IsAdmissibleSymbol P`, `HasSphereZeroSet P`, and `HasUniformFlatnessOrder P N`, a Lizorkin
distribution `u : 𝒵'(E, ℂ)` solves `P(i∇) u = 0` if and only if there exists a unique frequency
distribution `T : 𝓢'(E, ℂ)` belonging to `IsMultiLayer N` whose inverse physics Fourier transform
restricts to `u` on `𝒵(E)`. -/
theorem isLizorkinSolution_iff_existsUnique_isMultiLayer {P : E → ℂ}
    (hP : SchwartzMap.IsAdmissibleSymbol P) (hzero : HasSphereZeroSet P) {N : ℕ}
    (hflat : HasUniformFlatnessOrder P N) (u : TemperedDistribution.LizorkinDistribution E ℂ) :
    IsLizorkinSolution hP u ↔
      ∃! T : 𝓢'(E, ℂ), T.IsMultiLayer N ∧
        TemperedDistribution.toLizorkin (TemperedDistribution.fourierPhysInvCLM E ℂ T) = u := by
  constructor
  · intro hu
    obtain ⟨v, ⟨hv_eq, hv_can⟩, _⟩ := hu.existsUnique_isCanonicalSolution hzero
    let T : 𝓢'(E, ℂ) := TemperedDistribution.fourierPhysCLM E ℂ v
    have hT_ml : T.IsMultiLayer N :=
      (isCanonicalSolution_iff_isMultiLayer hP hzero hflat v).mp hv_can
    have hT_eq : TemperedDistribution.toLizorkin
        (TemperedDistribution.fourierPhysInvCLM E ℂ T) = u := by
      rwa [TemperedDistribution.fourierPhysInvCLM_fourierPhysCLM]
    refine ⟨T, ⟨hT_ml, hT_eq⟩, fun T' ⟨hT'_ml, hT'_eq⟩ ↦ ?_⟩
    exact toLizorkin_fourierPhysInvCLM_injOn_dsupport_subset_sphere
      hT'_ml.dsupport_subset_sphere hT_ml.dsupport_subset_sphere (hT'_eq.trans hT_eq.symm)
  · rintro ⟨T, ⟨hT_ml, rfl⟩, -⟩
    exact isLizorkinSolution_toLizorkin_fourierPhysInvCLM_of_isMultiLayer
      hP hflat.vanishesToOrderOnSphere hT_ml

/-- **Generalized Liouville Theorem (Intrinsic Lizorkin Form)**: under `IsAdmissibleSymbol P`,
`HasSphereZeroSet P`, and `HasUniformFlatnessOrder P N`, a Lizorkin distribution `u : 𝒵'(E, ℂ)`
solves `P(i∇) u = 0` if and only if `u` is the Lizorkin restriction of `fourierPhysInvCLM E ℂ T` for
some multi-layer distribution `T : 𝓢'(E, ℂ)` of order at most `N` on `Metric.sphere (0 : E) 1`. -/
theorem isLizorkinSolution_iff_exists_isMultiLayer {P : E → ℂ}
    (hP : SchwartzMap.IsAdmissibleSymbol P) (hzero : HasSphereZeroSet P) {N : ℕ}
    (hflat : HasUniformFlatnessOrder P N) (u : TemperedDistribution.LizorkinDistribution E ℂ) :
    IsLizorkinSolution hP u ↔
      ∃ T : 𝓢'(E, ℂ), T.IsMultiLayer N ∧
        TemperedDistribution.toLizorkin (TemperedDistribution.fourierPhysInvCLM E ℂ T) = u := by
  rw [isLizorkinSolution_iff_existsUnique_isMultiLayer hP hzero hflat u]
  exact ⟨fun ⟨T, hT, _⟩ ↦ ⟨T, hT⟩, fun ⟨T, hT_ml, hT_eq⟩ ↦
    ⟨T, ⟨hT_ml, hT_eq⟩, fun T' ⟨hT'_ml, hT'_eq⟩ ↦
      toLizorkin_fourierPhysInvCLM_injOn_dsupport_subset_sphere
        hT'_ml.dsupport_subset_sphere hT_ml.dsupport_subset_sphere (hT'_eq.trans hT_eq.symm)⟩⟩

/-- **Generalized Liouville Theorem for Radial Symbols (Literal Flatness Form)**: on any nontrivial
finite-dimensional real inner product space `E`, if `P : E → ℂ` is an admissible symbol with zero
set `Metric.sphere (0 : E) 1` that is radial along positive rays (`P (r • u) = Φ r` for `r > 0` and
`u ∈ Metric.sphere 0 1`) and satisfies `HasLiteralMaxFlatnessOrder P N`, then `v : 𝓢'(E, ℂ)` is a
canonical solution of `P(i∇) v = 0` if and only if `(fourierPhysCLM E ℂ v).IsMultiLayer N`. -/
theorem isCanonicalSolution_iff_isMultiLayer_of_radial [Nontrivial E] {P : E → ℂ} {Φ : ℝ → ℂ}
    (hP : SchwartzMap.IsAdmissibleSymbol P) (hzero : HasSphereZeroSet P)
    (hrad : ∀ r : ℝ, 0 < r → ∀ u ∈ Metric.sphere (0 : E) 1, P (r • u) = Φ r)
    {N : ℕ} (hlit : HasLiteralMaxFlatnessOrder P N) (v : 𝓢'(E, ℂ)) :
    IsCanonicalSolution hP v ↔ (TemperedDistribution.fourierPhysCLM E ℂ v).IsMultiLayer N :=
  isCanonicalSolution_iff_isMultiLayer hP hzero
    ((hasLiteralMaxFlatnessOrder_iff_hasUniformFlatnessOrder_of_radial hrad N).mp hlit) v

/-- **Lizorkin Classification for Radial Symbols (Literal Flatness Form)**: on any nontrivial
finite-dimensional real inner product space `E`, if `P : E → ℂ` is an admissible radial symbol with
zero set `Metric.sphere (0 : E) 1` and `HasLiteralMaxFlatnessOrder P N`, then `u : 𝒵'(E, ℂ)` solves
`P(i∇) u = 0` if and only if `u = toLizorkin (fourierPhysInvCLM E ℂ T)` for some `T : 𝓢'(E, ℂ)`
satisfying `T.IsMultiLayer N`. -/
theorem isLizorkinSolution_iff_exists_isMultiLayer_of_radial [Nontrivial E] {P : E → ℂ}
    {Φ : ℝ → ℂ} (hP : SchwartzMap.IsAdmissibleSymbol P) (hzero : HasSphereZeroSet P)
    (hrad : ∀ r : ℝ, 0 < r → ∀ u ∈ Metric.sphere (0 : E) 1, P (r • u) = Φ r)
    {N : ℕ} (hlit : HasLiteralMaxFlatnessOrder P N)
    (u : TemperedDistribution.LizorkinDistribution E ℂ) :
    IsLizorkinSolution hP u ↔
      ∃ T : 𝓢'(E, ℂ), T.IsMultiLayer N ∧
        TemperedDistribution.toLizorkin (TemperedDistribution.fourierPhysInvCLM E ℂ T) = u :=
  isLizorkinSolution_iff_exists_isMultiLayer hP hzero
    ((hasLiteralMaxFlatnessOrder_iff_hasUniformFlatnessOrder_of_radial hrad N).mp hlit) u

/-- **Poly-Helmholtz Equivalence**: under `IsAdmissibleSymbol P`, `HasSphereZeroSet P`, and
`HasUniformFlatnessOrder P N`, a tempered distribution `v : 𝓢'(E, ℂ)` is a canonical solution of
`P(i∇) v = 0` if and only if `v` solves the local poly-Helmholtz differential equation
`((1 + Δ)^{N + 1}) v = 0` in `𝓢'(E, ℂ)`. -/
theorem isCanonicalSolution_iff_one_add_laplacian_iterate_eq_zero {P : E → ℂ}
    (hP : SchwartzMap.IsAdmissibleSymbol P) (hzero : HasSphereZeroSet P) {N : ℕ}
    (hflat : HasUniformFlatnessOrder P N) (v : 𝓢'(E, ℂ)) :
    IsCanonicalSolution hP v ↔
      ((ContinuousLinearMap.id ℂ 𝓢'(E, ℂ) +
        LineDeriv.laplacianCLM ℂ E 𝓢'(E, ℂ))^[N + 1]) v = 0 := by
  rw [isCanonicalSolution_iff_isMultiLayer hP hzero hflat v,
    ← TemperedDistribution.isMultiLayer_fourierPhysCLM_iff_one_add_laplacian_iterate_eq_zero]

/-- Whenever `0 ∉ dsupport (fourierPhysCLM E ℂ v)`, the poly-Helmholtz equation
`((1 + Δ)^{N + 1}) v = 0` holds in `𝓢'(E, ℂ)` if and only if its Lizorkin restriction vanishes in
`𝒵'(E, ℂ)`. -/
theorem one_add_laplacian_iterate_eq_zero_iff_toLizorkin_of_zero_notMem_dsupport (N : ℕ)
    {v : 𝓢'(E, ℂ)}
    (h0 : (0 : E) ∉ Distribution.dsupport (TemperedDistribution.fourierPhysCLM E ℂ v)) :
    ((ContinuousLinearMap.id ℂ 𝓢'(E, ℂ) +
      LineDeriv.laplacianCLM ℂ E 𝓢'(E, ℂ))^[N + 1]) v = 0 ↔
      TemperedDistribution.toLizorkin
        (((ContinuousLinearMap.id ℂ 𝓢'(E, ℂ) +
          LineDeriv.laplacianCLM ℂ E 𝓢'(E, ℂ))^[N + 1]) v) = 0 := by
  let L : 𝓢'(E, ℂ) →L[ℂ] 𝓢'(E, ℂ) :=
    ContinuousLinearMap.id ℂ 𝓢'(E, ℂ) + LineDeriv.laplacianCLM ℂ E 𝓢'(E, ℂ)
  refine ⟨fun h ↦ by rw [h, map_zero], fun hliz ↦ ?_⟩
  let g1 : E → ℂ := fun ξ ↦ ((1 - ‖ξ‖ ^ 2 : ℝ) : ℂ)
  have hg1 : g1.HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp
      ((Function.HasTemperateGrowth.const 1).sub (Function.hasTemperateGrowth_norm_sq E))
  have hstep : ∀ w : 𝓢'(E, ℂ),
      (0 : E) ∉ Distribution.dsupport (TemperedDistribution.fourierPhysCLM E ℂ w) →
      (0 : E) ∉ Distribution.dsupport (TemperedDistribution.fourierPhysCLM E ℂ (L w)) := by
    intro w hw0
    have hfour : TemperedDistribution.fourierPhysCLM E ℂ (L w) =
        TemperedDistribution.smulLeftCLM ℂ g1 (TemperedDistribution.fourierPhysCLM E ℂ w) := by
      dsimp only [L]
      rw [add_apply, ContinuousLinearMap.id_apply,
        TemperedDistribution.laplacianCLM_apply, show w + Δ w = w - (-Δ w) by abel, map_sub,
        TemperedDistribution.fourierPhysCLM_neg_laplacian]
      ext ψ
      have hnorm_tg : (fun ξ : E ↦ ((‖ξ‖ ^ 2 : ℝ) : ℂ)).HasTemperateGrowth :=
        Complex.hasTemperateGrowth_ofReal.comp (Function.hasTemperateGrowth_norm_sq E)
      rw [sub_apply, TemperedDistribution.smulLeftCLM_apply_apply,
        TemperedDistribution.smulLeftCLM_apply_apply,
        ← map_sub (TemperedDistribution.fourierPhysCLM E ℂ w)]
      congr 1; ext ξ
      rw [sub_apply, SchwartzMap.smulLeftCLM_apply_apply hnorm_tg,
        SchwartzMap.smulLeftCLM_apply_apply hg1, smul_eq_mul, smul_eq_mul]
      dsimp only [g1]; push_cast; ring
    rw [hfour]
    obtain ⟨U, hU_van, hU_open, h0U⟩ := (Distribution.notMem_dsupport_iff 0).mp hw0
    refine (Distribution.notMem_dsupport_iff 0).mpr ⟨U, fun φ hφ ↦ ?_, hU_open, h0U⟩
    rw [TemperedDistribution.smulLeftCLM_apply_apply]
    refine hU_van (SchwartzMap.smulLeftCLM ℂ g1 φ) ?_
    refine (closure_minimal (fun ξ hξ ↦ ?_) (isClosed_tsupport _)).trans hφ
    refine subset_tsupport (φ : E → ℂ) fun hφ0 ↦ hξ ?_
    rw [SchwartzMap.smulLeftCLM_apply_apply hg1, hφ0, smul_zero]
  have hiter0 : ∀ m : ℕ,
      (0 : E) ∉ Distribution.dsupport (TemperedDistribution.fourierPhysCLM E ℂ ((L^[m]) v)) := by
    intro m
    induction m with
    | zero => exact h0
    | succ m ih => rw [Function.iterate_succ_apply']; exact hstep _ ih
  have hzero_not : (0 : E) ∉
      Distribution.dsupport (TemperedDistribution.fourierPhysCLM E ℂ (0 : 𝓢'(E, ℂ))) := by
    rw [map_zero, Distribution.notMem_dsupport_iff]
    exact ⟨Set.univ, fun _ _ ↦ rfl, isOpen_univ, mem_univ 0⟩
  exact TemperedDistribution.eq_of_toLizorkin_eq_of_zero_notMem_dsupport_fourierPhysCLM
    (by simpa [L] using hliz) (hiter0 (N + 1)) hzero_not

/-- **Polynomial Invariance of Lizorkin Solutions**: adding any tempered distribution `p : 𝓢'(E, ℂ)`
whose physics Fourier transform is supported in `{0}` (such as any polynomial distribution) leaves
the Lizorkin solution predicate `IsLizorkinSolution hP (toLizorkin ·)` unchanged. -/
theorem isLizorkinSolution_toLizorkin_add_iff_of_dsupport_subset_zero
    {P : E → ℂ} (hP : SchwartzMap.IsAdmissibleSymbol P) (v : 𝓢'(E, ℂ)) {p : 𝓢'(E, ℂ)}
    (hp : Distribution.dsupport (TemperedDistribution.fourierPhysCLM E ℂ p) ⊆ {0}) :
    IsLizorkinSolution hP (TemperedDistribution.toLizorkin (v + p)) ↔
      IsLizorkinSolution hP (TemperedDistribution.toLizorkin v) := by
  have hp0 : TemperedDistribution.toLizorkin p = 0 :=
    TemperedDistribution.toLizorkin_eq_zero_iff_dsupport_fourierPhysCLM_subset_zero.mpr hp
  rw [map_add, hp0, add_zero]

end MainTheorem

end Step5AndMainTheorem

end Papers.arxiv_2607_00863
