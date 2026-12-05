module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yahya Saleh,
"Convergence theory for Hermite approximations under adaptive coordinate transformations",
arXiv:2604.16975 (v1), https://arxiv.org/abs/2604.16975. Original paper copyright (c) 2026
Yahya Saleh, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2604_16975.CompositionOperators

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Induced Hermite Riesz Bases, Dual Expansions, and Orthonormality Rigidity

This module formalizes the sharp Riesz-basis characterization, dual series expansion,
orthonormality rigidity, and sharpness counterexamples for unweighted induced Hermite sequences
`φ_n = h_n ∘ g` on open subsets `Ω ⊆ ℝ` from Section 2.1 of `arXiv:2604.16975v1`.

## Main declarations

* `isRieszBasis_inducedHermiteLp`, `inner_inducedHermiteDualAbsLp_right`,
  `inner_inducedHermiteLp_dualAbsLp`, `hasSum_inducedHermiteLp_expansion`,
  `eq_inner_dualAbsLp_of_hasSum`, `dualFamily_inducedHermiteLp_eq`,
  `hasSum_inducedHermiteLp_signed_expansion`:
  sufficiency, biorthogonality, dual identification, and unique series expansions for induced
  Hermite Riesz bases.
* `isRieszBasis_inducedHermite_iff`, `isRieszBasis_inducedHermite_univ_iff`,
  `orthonormal_dense_inducedHermiteLp_iff`:
  sharp Riesz-basis characterization on open `Ω ⊆ ℝ`, automatic-surjectivity specialization on `ℝ`,
  and orthonormality rigidity.
* `not_isRieszBasis_inducedHermite_Ioi_id`, `hasSum_signedDual_neg_id_eq_neg`:
  sharpness counterexamples on `(0, ∞)` with `g = id` and on `ℝ` with `g(x) = -x`.

## Source correspondence

From `Schwartz.tex` (`arXiv:2604.16975v1`):

* `\label{thm:riesz}`, `\label{eq:riesz_expansion}`: `isRieszBasis_inducedHermite_iff`,
  `isRieszBasis_inducedHermite_univ_iff`, `hasSum_inducedHermiteLp_expansion`,
  `eq_inner_dualAbsLp_of_hasSum`, `dualFamily_inducedHermiteLp_eq`,
  `orthonormal_dense_inducedHermiteLp_iff`.
-/

public section

namespace Papers.arxiv_2604_16975

open Filter MeasureTheory Polynomial Set Topology
open scoped ENNReal InnerProductSpace NNReal

section RieszCharacterization

private noncomputable def piecewiseZero' (Ω : Set ℝ) (g : ℝ → ℝ) : ℝ → ℝ := by
  classical exact Ω.piecewise g 0

private lemma measurable_piecewiseZero' {Ω : Set ℝ} {g : ℝ → ℝ} (hΩ : IsOpen Ω)
    (hg : DifferentiableOn ℝ g Ω) : Measurable (piecewiseZero' Ω g) := by
  classical exact hg.continuousOn.measurable_piecewise continuous_zero.continuousOn hΩ.measurableSet

private lemma piecewiseZero'_apply_of_mem {Ω : Set ℝ} (g : ℝ → ℝ) {x : ℝ} (hx : x ∈ Ω) :
    piecewiseZero' Ω g x = g x := by
  classical exact Set.piecewise_eq_of_mem _ _ _ hx

private lemma measurable_abs_deriv' (g : ℝ → ℝ) : Measurable (fun x ↦ |deriv g x|) :=
  continuous_abs.measurable.comp (measurable_deriv g)

private lemma hasDerivAt_of_open {Ω : Set ℝ} {g : ℝ → ℝ}
    (hΩ : IsOpen Ω) (hg : DifferentiableOn ℝ g Ω) {x : ℝ} (hx : x ∈ Ω) :
    HasDerivAt g (deriv g x) x := ((hg x hx).differentiableAt (hΩ.mem_nhds hx)).hasDerivAt

private lemma invFunOn_apply_image' {Ω : Set ℝ} {g : ℝ → ℝ} (hinj : Set.InjOn g Ω)
    {x : ℝ} (hx : x ∈ Ω) : Function.invFunOn g Ω (g x) = x :=
  hinj (Function.invFunOn_apply_mem hx) hx (Function.invFunOn_apply_eq hx)

private lemma measurableSet_image_open' {Ω : Set ℝ} {g : ℝ → ℝ}
    (hΩ : IsOpen Ω) (hg : ContinuousOn g Ω) : MeasurableSet (g '' Ω) := by
  have : LocallyCompactSpace Ω := hΩ.locallyCompactSpace
  obtain ⟨K, hK, hU⟩ :=
    (isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance).image_of_continuousOn hg
  exact hU ▸ MeasurableSet.iUnion fun n ↦ (hK n).isClosed.measurableSet

private lemma le_of_ae_deriv_bounds' {Ω : Set ℝ} {g : ℝ → ℝ} {k K : ℝ}
    (hΩ : IsOpen Ω) (hk : ∀ᵐ x ∂volume.restrict Ω, k ≤ |deriv g x|)
    (hK : ∀ᵐ x ∂volume.restrict Ω, |deriv g x| ≤ K)
    (hfull : volume (Set.univ \ g '' Ω) = 0) : k ≤ K := by
  have hne : Ω.Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h; subst h; simp at hfull
  have hpos : 0 < (volume.restrict Ω) Set.univ := by
    rw [Measure.restrict_apply_univ]; exact hΩ.measure_pos volume hne
  obtain ⟨S, hS, hsub⟩ := (hk.and hK |>.mono fun _ ⟨h1, h2⟩ ↦ h1.trans h2).exists_mem
  have hSne : S.Nonempty := nonempty_of_measure_ne_zero fun h0 ↦
    hpos.ne' (by rw [← Set.union_compl_self S]; exact measure_union_null h0 (mem_ae_iff.mp hS))
  exact hsub hSne.some hSne.some_mem

/-- When `g` is differentiable and injective on open `Ω` with `k ≤ |g'| ≤ K` a.e. (`k > 0`) and
`volume (ℝ \ g(Ω)) = 0`, the induced Hermite sequence is a `(K⁻¹, k⁻¹)`-Riesz basis of `L²(Ω)`. -/
theorem isRieszBasis_inducedHermiteLp {Ω : Set ℝ} {g : ℝ → ℝ} {k K : ℝ}
    (hΩ : IsOpen Ω) (hg : DifferentiableOn ℝ g Ω) (hinj : Set.InjOn g Ω)
    (hk0 : 0 < k) (hk : ∀ᵐ x ∂volume.restrict Ω, k ≤ |deriv g x|)
    (hK : ∀ᵐ x ∂volume.restrict Ω, |deriv g x| ≤ K)
    (hfull : volume (Set.univ \ g '' Ω) = 0)
    (hmem : ∀ n, MemLp (inducedHermiteFun g n) 2 (volume.restrict Ω) :=
      memLp_inducedHermiteFun hΩ hg hinj hk0 hk) :
    InnerProductSpace.IsRieszBasis ℝ (inducedHermiteLp Ω g hmem) K⁻¹ k⁻¹ := by
  have hkK : k ≤ K := le_of_ae_deriv_bounds' hΩ hk hK hfull
  have hK0 : 0 < K := hk0.trans_le hkK
  set e := compLpCLE hΩ hg hinj hk0 hk hK hfull
  have he_basis : ∀ n, inducedHermiteLp Ω g hmem n = e (TauCeti.hermiteFunctionLp ℝ n) := fun n ↦ by
    rw [← compLpCLM_hermiteFunctionLp hΩ hg hinj hk0 hk hmem n,
      ← coe_compLpCLE hΩ hg hinj hk0 hk hK hfull]; rfl
  rw [InnerProductSpace.isRieszBasis_iff]
  refine ⟨InnerProductSpace.isRieszSequence_iff_finset.mpr
    ⟨inv_pos.mpr hK0, inv_anti₀ hk0 hkK, fun s c ↦ ?_⟩, ?_⟩
  · set u : Lp ℝ 2 (volume : Measure ℝ) := ∑ i ∈ s, c i • TauCeti.hermiteFunctionLp ℝ i
    have hu_norm : ‖u‖ ^ 2 = ∑ i ∈ s, ‖c i‖ ^ 2 := by
      simpa [u, LinearIsometry.toSpanSingleton_apply] using
        (TauCeti.orthonormal_hermiteFunctionLp (𝕜 := ℝ)).orthogonalFamily.norm_sum c s
    have hmap_sum : ∑ i ∈ s, c i • inducedHermiteLp Ω g hmem i = e u := by
      simp [u, he_basis, map_sum]
    rw [hmap_sum, ← hu_norm]
    have hup : ‖e u‖ ≤ k ^ (-1 / 2 : ℝ) * ‖u‖ :=
      (e.toContinuousLinearMap.le_opNorm u).trans (mul_le_mul_of_nonneg_right
        (by rw [coe_compLpCLE]; exact norm_compLpCLM_le hΩ hg hinj hk0 hk) (norm_nonneg u))
    have hlow : ‖u‖ ≤ K ^ (1 / 2 : ℝ) * ‖e u‖ := by
      calc ‖u‖ = ‖e.symm (e u)‖ := by rw [e.symm_apply_apply]
        _ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖e u‖ := e.symm.toContinuousLinearMap.le_opNorm (e u)
        _ ≤ K ^ (1 / 2 : ℝ) * ‖e u‖ :=
          mul_le_mul_of_nonneg_right (norm_compLpCLE_symm_le hΩ hg hinj hk0 hk hK hfull)
            (norm_nonneg _)
    have hK_sq : (K ^ (1 / 2 : ℝ)) ^ 2 = K := by
      rw [← Real.rpow_natCast (K ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hK0.le]; norm_num
    have hk_sq : (k ^ (-1 / 2 : ℝ)) ^ 2 = k⁻¹ := by
      rw [← Real.rpow_natCast (k ^ (-1 / 2 : ℝ)) 2, ← Real.rpow_mul hk0.le,
        show (-1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
    refine ⟨(inv_mul_le_iff₀ hK0).mpr ?_, ?_⟩
    · calc ‖u‖ ^ 2 ≤ (K ^ (1 / 2 : ℝ) * ‖e u‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hlow 2
        _ = K * ‖e u‖ ^ 2 := by rw [mul_pow, hK_sq]
    · calc ‖e u‖ ^ 2 ≤ (k ^ (-1 / 2 : ℝ) * ‖u‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hup 2
        _ = k⁻¹ * ‖u‖ ^ 2 := by rw [mul_pow, hk_sq]
  · have hd := (InnerProductSpace.isRieszBasis_iff.mp
      (TauCeti.hermiteHilbertBasis ℝ).isRieszBasis).2
    rw [TauCeti.coe_hermiteHilbertBasis, Metric.dense_iff] at hd
    rw [Metric.dense_iff]
    intro f ε hε
    obtain ⟨u, hdist, hu_mem⟩ := hd (e.symm f) (ε * k ^ (1 / 2 : ℝ))
      (mul_pos hε (Real.rpow_pos_of_pos hk0 _))
    refine ⟨e u, ?_, Submodule.span_induction
      (fun z ⟨n, hz⟩ ↦ hz ▸ he_basis n ▸ Submodule.subset_span ⟨n, rfl⟩) (by simp)
      (fun a b _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
      (fun c a _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ c ha) hu_mem⟩
    rw [Metric.mem_ball, dist_eq_norm] at hdist ⊢
    rw [show e u - f = e (u - e.symm f) by simp]
    calc ‖e (u - e.symm f)‖ ≤ k ^ (-1 / 2 : ℝ) * ‖u - e.symm f‖ :=
          (e.toContinuousLinearMap.le_opNorm _).trans
            (mul_le_mul_of_nonneg_right
              (by rw [coe_compLpCLE]; exact norm_compLpCLM_le hΩ hg hinj hk0 hk) (norm_nonneg _))
      _ < k ^ (-1 / 2 : ℝ) * (ε * k ^ (1 / 2 : ℝ)) :=
          mul_lt_mul_of_pos_left hdist (Real.rpow_pos_of_pos hk0 _)
      _ = ε := by rw [mul_comm ε, ← mul_assoc, ← Real.rpow_add hk0]; norm_num

/-- Change-of-variables inner-product identity:
`⟪f, inducedHermiteDualAbsLp Ω g hmemAbs n⟫_{L²(Ω)} = ⟪C_g⁻¹ f, h_n⟫_{L²(ℝ)}`. -/
theorem inner_inducedHermiteDualAbsLp_right {Ω : Set ℝ} {g : ℝ → ℝ} {k K : ℝ}
    (hΩ : IsOpen Ω) (hg : DifferentiableOn ℝ g Ω) (hinj : Set.InjOn g Ω)
    (hk0 : 0 < k) (hk : ∀ᵐ x ∂volume.restrict Ω, k ≤ |deriv g x|)
    (hK : ∀ᵐ x ∂volume.restrict Ω, |deriv g x| ≤ K)
    (hfull : volume (Set.univ \ g '' Ω) = 0)
    (hmemAbs : ∀ n, MemLp (inducedHermiteDualAbs g n) 2 (volume.restrict Ω) :=
      memLp_inducedHermiteDualAbs (memLp_inducedHermiteFun hΩ hg hinj hk0 hk) hK)
    (f : Lp ℝ 2 (volume.restrict Ω)) (n : ℕ) :
    ⟪f, inducedHermiteDualAbsLp Ω g hmemAbs n⟫_ℝ =
      ⟪(compLpCLE hΩ hg hinj hk0 hk hK hfull).symm f, TauCeti.hermiteFunctionLp ℝ n⟫_ℝ := by
  set e := compLpCLE hΩ hg hinj hk0 hk hK hfull
  rw [L2.inner_def, L2.inner_def]
  have h1 : ∫ x in Ω, ⟪f x, inducedHermiteDualAbsLp Ω g hmemAbs n x⟫_ℝ =
      ∫ x in Ω, |deriv g x| • ((f : ℝ → ℝ) x * TauCeti.hermiteFunction n (g x)) := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_inducedHermiteDualAbsLp Ω g hmemAbs n] with x hx
    rw [hx, inducedHermiteDualAbs_apply, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial,
      RCLike.re_to_real, smul_eq_mul]; ring
  have h2 : ∫ y, ⟪(e.symm f) y, TauCeti.hermiteFunctionLp ℝ n y⟫_ℝ =
      ∫ y in g '' Ω, (f : ℝ → ℝ) (Function.invFunOn g Ω y) * TauCeti.hermiteFunction n y := by
    have hae_set : (g '' Ω : Set ℝ) =ᵐ[volume] Set.univ := ae_eq_set.mpr
      ⟨measure_mono_null (fun _ hy ↦ (hy.2 trivial).elim) measure_empty, hfull⟩
    rw [← setIntegral_univ, ← setIntegral_congr_set hae_set]
    refine integral_congr_ae ?_
    filter_upwards [(coeFn_compLpCLE_symm hΩ hg hinj hk0 hk hK hfull f).filter_mono
      Measure.restrict_le_self.absolutelyContinuous.ae_le,
      (TauCeti.coeFn_hermiteFunctionLp_real n).filter_mono
        Measure.restrict_le_self.absolutelyContinuous.ae_le] with y hy1 hy2
    rw [hy1, hy2, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real]; ring
  rw [h1, h2, integral_image_eq_integral_abs_deriv_smul hΩ.measurableSet
    (fun x hx ↦ (hasDerivAt_of_open hΩ hg hx).hasDerivWithinAt) hinj]
  exact setIntegral_congr_fun hΩ.measurableSet fun x hx ↦ by rw [invFunOn_apply_image' hinj hx]

/-- Biorthogonality `⟪φ_m, dualAbsLp n⟫_{L²(Ω)} = δ_{mn}`. -/
theorem inner_inducedHermiteLp_dualAbsLp {Ω : Set ℝ} {g : ℝ → ℝ} {k K : ℝ}
    (hΩ : IsOpen Ω) (hg : DifferentiableOn ℝ g Ω) (hinj : Set.InjOn g Ω)
    (hk0 : 0 < k) (hk : ∀ᵐ x ∂volume.restrict Ω, k ≤ |deriv g x|)
    (hK : ∀ᵐ x ∂volume.restrict Ω, |deriv g x| ≤ K)
    (hfull : volume (Set.univ \ g '' Ω) = 0)
    (hmem : ∀ n, MemLp (inducedHermiteFun g n) 2 (volume.restrict Ω) :=
      memLp_inducedHermiteFun hΩ hg hinj hk0 hk)
    (hmemAbs : ∀ n, MemLp (inducedHermiteDualAbs g n) 2 (volume.restrict Ω) :=
      memLp_inducedHermiteDualAbs hmem hK) (m n : ℕ) :
    ⟪inducedHermiteLp Ω g hmem m, inducedHermiteDualAbsLp Ω g hmemAbs n⟫_ℝ =
      if m = n then 1 else 0 := by
  rw [inner_inducedHermiteDualAbsLp_right hΩ hg hinj hk0 hk hK hfull hmemAbs,
    ← compLpCLM_hermiteFunctionLp hΩ hg hinj hk0 hk hmem m,
    ← coe_compLpCLE hΩ hg hinj hk0 hk hK hfull, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply, TauCeti.inner_hermiteFunctionLp]

/-- Unconditional `L²(Ω)` series expansion `f = ∑' n, ⟪f, dualAbsLp n⟫_ℝ • φ_n`. -/
theorem hasSum_inducedHermiteLp_expansion {Ω : Set ℝ} {g : ℝ → ℝ} {k K : ℝ}
    (hΩ : IsOpen Ω) (hg : DifferentiableOn ℝ g Ω) (hinj : Set.InjOn g Ω)
    (hk0 : 0 < k) (hk : ∀ᵐ x ∂volume.restrict Ω, k ≤ |deriv g x|)
    (hK : ∀ᵐ x ∂volume.restrict Ω, |deriv g x| ≤ K)
    (hfull : volume (Set.univ \ g '' Ω) = 0)
    (hmem : ∀ n, MemLp (inducedHermiteFun g n) 2 (volume.restrict Ω) :=
      memLp_inducedHermiteFun hΩ hg hinj hk0 hk)
    (hmemAbs : ∀ n, MemLp (inducedHermiteDualAbs g n) 2 (volume.restrict Ω) :=
      memLp_inducedHermiteDualAbs hmem hK)
    (f : Lp ℝ 2 (volume.restrict Ω)) :
    HasSum (fun n ↦ ⟪f, inducedHermiteDualAbsLp Ω g hmemAbs n⟫_ℝ • inducedHermiteLp Ω g hmem n)
      f := by
  set e := compLpCLE hΩ hg hinj hk0 hk hK hfull
  have hexp : HasSum (fun n ↦ e (⟪TauCeti.hermiteFunctionLp ℝ n, e.symm f⟫_ℝ •
      TauCeti.hermiteFunctionLp ℝ n)) f := by
    have h := e.toContinuousLinearMap.hasSum
      (TauCeti.hasSum_hermiteFunctionLp_expansion (e.symm f))
    simpa [ContinuousLinearEquiv.coe_coe, e.apply_symm_apply] using h
  have he_map : ∀ n, e (TauCeti.hermiteFunctionLp ℝ n) = inducedHermiteLp Ω g hmem n := fun n ↦ by
    rw [← compLpCLM_hermiteFunctionLp hΩ hg hinj hk0 hk hmem n,
      ← coe_compLpCLE hΩ hg hinj hk0 hk hK hfull]; rfl
  refine hexp.congr_fun fun n ↦ ?_
  rw [map_smul, he_map n,
    inner_inducedHermiteDualAbsLp_right hΩ hg hinj hk0 hk hK hfull hmemAbs f n, real_inner_comm]

/-- Uniqueness of expansion coefficients in `inducedHermiteLp`. -/
theorem eq_inner_dualAbsLp_of_hasSum {Ω : Set ℝ} {g : ℝ → ℝ} {k K : ℝ}
    (hΩ : IsOpen Ω) (hg : DifferentiableOn ℝ g Ω) (hinj : Set.InjOn g Ω)
    (hk0 : 0 < k) (hk : ∀ᵐ x ∂volume.restrict Ω, k ≤ |deriv g x|)
    (hK : ∀ᵐ x ∂volume.restrict Ω, |deriv g x| ≤ K)
    (hfull : volume (Set.univ \ g '' Ω) = 0)
    (hmem : ∀ n, MemLp (inducedHermiteFun g n) 2 (volume.restrict Ω) :=
      memLp_inducedHermiteFun hΩ hg hinj hk0 hk)
    (hmemAbs : ∀ n, MemLp (inducedHermiteDualAbs g n) 2 (volume.restrict Ω) :=
      memLp_inducedHermiteDualAbs hmem hK)
    {f : Lp ℝ 2 (volume.restrict Ω)} {a : ℕ → ℝ}
    (ha : HasSum (fun n ↦ a n • inducedHermiteLp Ω g hmem n) f) (n : ℕ) :
    a n = ⟪f, inducedHermiteDualAbsLp Ω g hmemAbs n⟫_ℝ := by
  have hpair := (innerSL ℝ (inducedHermiteDualAbsLp Ω g hmemAbs n)).hasSum ha
  have hfun : (fun m ↦ (innerSL ℝ (inducedHermiteDualAbsLp Ω g hmemAbs n))
      (a m • inducedHermiteLp Ω g hmem m)) = fun m ↦ if m = n then a n else 0 := by
    ext m
    rw [innerSL_apply_apply, real_inner_comm, real_inner_smul_left,
      inner_inducedHermiteLp_dualAbsLp hΩ hg hinj hk0 hk hK hfull hmem hmemAbs m n]
    split_ifs with hmn
    · subst hmn; ring
    · ring
  rw [hfun, innerSL_apply_apply, real_inner_comm] at hpair
  exact (hasSum_ite_eq n (a n)).unique hpair

/-- Identification of `InnerProductSpace.IsHilbertFrame.dualFamily` for an induced Hermite Riesz
basis with `inducedHermiteDualAbsLp`. -/
theorem dualFamily_inducedHermiteLp_eq {Ω : Set ℝ} {g : ℝ → ℝ} {k K A B : ℝ}
    (hΩ : IsOpen Ω) (hg : DifferentiableOn ℝ g Ω) (hinj : Set.InjOn g Ω)
    (hk0 : 0 < k) (hk : ∀ᵐ x ∂volume.restrict Ω, k ≤ |deriv g x|)
    (hK : ∀ᵐ x ∂volume.restrict Ω, |deriv g x| ≤ K)
    (hfull : volume (Set.univ \ g '' Ω) = 0)
    (hmem : ∀ n, MemLp (inducedHermiteFun g n) 2 (volume.restrict Ω))
    (hmemAbs : ∀ n, MemLp (inducedHermiteDualAbs g n) 2 (volume.restrict Ω))
    (hb : InnerProductSpace.IsRieszBasis ℝ (inducedHermiteLp Ω g hmem) A B) (n : ℕ) :
    hb.isHilbertFrame.dualFamily n = inducedHermiteDualAbsLp Ω g hmemAbs n := by
  refine ext_inner_right ℝ fun f ↦ ?_
  have hrec := hb.isHilbertFrame.isBesselFamily.hasSum_synthesisCLM
    (hb.isHilbertFrame.isHilbertFrame_dualFamily.isBesselFamily.analysisCLM f)
  rw [hb.isHilbertFrame.synthesisCLM_dualFamily_analysisCLM f] at hrec
  have huniq := eq_inner_dualAbsLp_of_hasSum hΩ hg hinj hk0 hk hK hfull hmem hmemAbs hrec n
  rw [InnerProductSpace.IsBesselFamily.analysisCLM_apply] at huniq
  exact huniq.trans (real_inner_comm _ _).symm

/-- Under `0 ≤ deriv g` a.e. on `Ω`, the Riesz-basis expansion holds with the signed dual
`inducedHermiteDualSignedLp`. -/
theorem hasSum_inducedHermiteLp_signed_expansion {Ω : Set ℝ} {g : ℝ → ℝ} {k K : ℝ}
    (hΩ : IsOpen Ω) (hg : DifferentiableOn ℝ g Ω) (hinj : Set.InjOn g Ω)
    (hk0 : 0 < k) (hk : ∀ᵐ x ∂volume.restrict Ω, k ≤ |deriv g x|)
    (hK : ∀ᵐ x ∂volume.restrict Ω, |deriv g x| ≤ K)
    (hfull : volume (Set.univ \ g '' Ω) = 0)
    (hnn : ∀ᵐ x ∂volume.restrict Ω, 0 ≤ deriv g x)
    (hmem : ∀ n, MemLp (inducedHermiteFun g n) 2 (volume.restrict Ω) :=
      memLp_inducedHermiteFun hΩ hg hinj hk0 hk)
    (hmemSig : ∀ n, MemLp (inducedHermiteDualSigned g n) 2 (volume.restrict Ω) :=
      memLp_inducedHermiteDualSigned hmem hK) (f : Lp ℝ 2 (volume.restrict Ω)) :
    HasSum (fun n ↦ ⟪f, inducedHermiteDualSignedLp Ω g hmemSig n⟫_ℝ • inducedHermiteLp Ω g hmem n)
      f := by
  have hmemAbs := memLp_inducedHermiteDualAbs hmem hK
  exact (hasSum_inducedHermiteLp_expansion hΩ hg hinj hk0 hk hK hfull hmem hmemAbs f).congr_fun
    fun n ↦ by rw [inducedHermiteDualAbsLp_eq_signed hmemAbs hmemSig hnn n]

/-! #### Necessity engine: Gaussian moment determinacy, injectivity, and Jacobian bounds -/

private lemma span_scaled_hermiteDilated_eq_top :
    Submodule.span ℝ (Set.range fun n : ℕ ↦
      Polynomial.C (Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi))⁻¹ *
        TauCeti.hermiteDilated n) = ⊤ := by
  let seq : Polynomial.Sequence ℝ := ⟨_, fun n ↦ by
    rw [Polynomial.degree_C_mul (inv_ne_zero (TauCeti.sqrt_factorial_mul_sqrt_pi_ne_zero n)),
      TauCeti.degree_hermiteDilated]⟩
  exact Polynomial.Sequence.span seq fun i ↦
    isUnit_iff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.Sequence.ne_zero seq i))

private lemma polynomial_gaussian_bounds_of_isRieszSequence {Ω : Set ℝ} {g : ℝ → ℝ} {A B : ℝ}
    (hΩ : IsOpen Ω) (hg : DifferentiableOn ℝ g Ω)
    (hmem : ∀ n, MemLp (inducedHermiteFun g n) 2 (volume.restrict Ω))
    (hr : InnerProductSpace.IsRieszSequence ℝ (inducedHermiteLp Ω g hmem) A B)
    (q : Polynomial ℝ) :
    Integrable (fun y ↦ q.eval y ^ 2 * Real.exp (-y ^ 2)) volume ∧
      Integrable (fun y ↦ q.eval y ^ 2 * Real.exp (-y ^ 2))
        ((volume.restrict Ω).map (piecewiseZero' Ω g)) ∧
      A * (∫ y, q.eval y ^ 2 * Real.exp (-y ^ 2)) ≤
        ∫ y, q.eval y ^ 2 * Real.exp (-y ^ 2) ∂((volume.restrict Ω).map (piecewiseZero' Ω g)) ∧
      (∫ y, q.eval y ^ 2 * Real.exp (-y ^ 2) ∂((volume.restrict Ω).map (piecewiseZero' Ω g))) ≤
        B * ∫ y, q.eval y ^ 2 * Real.exp (-y ^ 2) := by
  classical
  have hq_mem : q ∈ Submodule.span ℝ (Set.range fun n : ℕ ↦
      Polynomial.C (Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi))⁻¹ *
        TauCeti.hermiteDilated n) := by rw [span_scaled_hermiteDilated_eq_top]; trivial
  obtain ⟨c₀, hc₀⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hq_mem
  set s := c₀.support
  have hsq_eq : ∀ y : ℝ, q.eval y ^ 2 * Real.exp (-y ^ 2) =
      (∑ i ∈ s, c₀ i * TauCeti.hermiteFunction i y) ^ 2 := fun y ↦ by
    have heval := congrArg (Polynomial.eval y) hc₀
    rw [Finsupp.sum, Polynomial.eval_finsetSum] at heval
    have hF : q.eval y * Real.exp (-(y ^ 2 / 2)) = ∑ i ∈ s, c₀ i * TauCeti.hermiteFunction i y := by
      rw [← heval, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_mul, Polynomial.eval_C,
        TauCeti.hermiteFunction_def, TauCeti.eval_hermiteDilated]; ring
    have hexp : Real.exp (-(y ^ 2 / 2)) ^ 2 = Real.exp (-y ^ 2) := by
      rw [sq, ← Real.exp_add]; ring_nf
    calc q.eval y ^ 2 * Real.exp (-y ^ 2) = (q.eval y * Real.exp (-(y ^ 2 / 2))) ^ 2 := by
          rw [mul_pow, hexp]
      _ = _ := by rw [hF]
  set vΩ : Lp ℝ 2 (volume.restrict Ω) := ∑ i ∈ s, c₀ i • inducedHermiteLp Ω g hmem i
  set vℝ : Lp ℝ 2 (volume : Measure ℝ) := ∑ i ∈ s, c₀ i • TauCeti.hermiteFunctionLp ℝ i
  have hvℝ_sq : ‖vℝ‖ ^ 2 = ∑ i ∈ s, ‖c₀ i‖ ^ 2 := by
    simpa [vℝ, LinearIsometry.toSpanSingleton_apply] using
      (TauCeti.orthonormal_hermiteFunctionLp (𝕜 := ℝ)).orthogonalFamily.norm_sum c₀ s
  have hvℝ_ae : ⇑vℝ =ᵐ[volume] fun y ↦ ∑ i ∈ s, c₀ i * TauCeti.hermiteFunction i y := by
    have hsum := Lp.coeFn_finsetSum s fun i ↦ c₀ i • TauCeti.hermiteFunctionLp ℝ i
    have hi : ∀ i ∈ s, ⇑(c₀ i • TauCeti.hermiteFunctionLp ℝ i) =ᵐ[volume]
        fun y ↦ c₀ i * TauCeti.hermiteFunction i y := fun i _ ↦ by
      filter_upwards [Lp.coeFn_smul (c₀ i) (TauCeti.hermiteFunctionLp ℝ i),
        TauCeti.coeFn_hermiteFunctionLp_real i] with y h1 h2
      rw [h1, Pi.smul_apply, smul_eq_mul, h2]
    filter_upwards [hsum, eventuallyEq_sum hi] with y h1 h2
    rw [h1, h2]; simp
  have hint_vol : Integrable (fun y ↦ q.eval y ^ 2 * Real.exp (-y ^ 2)) volume := by
    refine (Lp.memLp vℝ).integrable_sq.congr ?_
    filter_upwards [hvℝ_ae] with y hy
    rw [hy, ← hsq_eq]
  have hvℝ_int_eq : ‖vℝ‖ ^ 2 = ∫ y, q.eval y ^ 2 * Real.exp (-y ^ 2) := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hvℝ_ae] with y hy
    change ⟪vℝ y, vℝ y⟫_ℝ = _
    rw [hy, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real,
      ← sq, ← hsq_eq]
  have hvΩ_ae : ⇑vΩ =ᵐ[volume.restrict Ω]
      fun x ↦ ∑ i ∈ s, c₀ i * TauCeti.hermiteFunction i (piecewiseZero' Ω g x) := by
    have hsum := Lp.coeFn_finsetSum s fun i ↦ c₀ i • inducedHermiteLp Ω g hmem i
    have hi : ∀ i ∈ s, ⇑(c₀ i • inducedHermiteLp Ω g hmem i) =ᵐ[volume.restrict Ω]
        fun x ↦ c₀ i * TauCeti.hermiteFunction i (piecewiseZero' Ω g x) := fun i _ ↦ by
      filter_upwards [Lp.coeFn_smul (c₀ i) (inducedHermiteLp Ω g hmem i),
        coeFn_inducedHermiteLp Ω g hmem i, ae_restrict_mem hΩ.measurableSet] with x h1 h2 hxΩ
      rw [h1, Pi.smul_apply, smul_eq_mul, h2, inducedHermiteFun_apply,
        piecewiseZero'_apply_of_mem g hxΩ]
    filter_upwards [hsum, eventuallyEq_sum hi] with x h1 h2
    rw [h1, h2]; simp
  have hgm := measurable_piecewiseZero' hΩ hg
  have hG_cont : Continuous (fun y ↦ q.eval y ^ 2 * Real.exp (-y ^ 2)) := by fun_prop
  have hint_map : Integrable (fun y ↦ q.eval y ^ 2 * Real.exp (-y ^ 2))
      ((volume.restrict Ω).map (piecewiseZero' Ω g)) := by
    refine (integrable_map_measure hG_cont.aestronglyMeasurable hgm.aemeasurable).mpr ?_
    refine (Lp.memLp vΩ).integrable_sq.congr ?_
    filter_upwards [hvΩ_ae] with x hx
    rw [hx, ← hsq_eq]; rfl
  have hvΩ_int_eq : ‖vΩ‖ ^ 2 = ∫ y, q.eval y ^ 2 * Real.exp (-y ^ 2)
      ∂((volume.restrict Ω).map (piecewiseZero' Ω g)) := by
    rw [integral_map hgm.aemeasurable hG_cont.aestronglyMeasurable,
      ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hvΩ_ae] with x hx
    change ⟪vΩ x, vΩ x⟫_ℝ = _
    rw [hx, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real,
      ← sq, ← hsq_eq]
  have hr_bounds := (InnerProductSpace.isRieszSequence_iff_finset.mp hr).2.2 s c₀
  rw [← hvℝ_sq, hvℝ_int_eq, hvΩ_int_eq] at hr_bounds
  exact ⟨hint_vol, hint_map, hr_bounds⟩

private lemma exp_moment_sum_gaussian {Ω : Set ℝ} {g : ℝ → ℝ} {A B : ℝ}
    (hΩ : IsOpen Ω) (hg : DifferentiableOn ℝ g Ω)
    (hmem : ∀ n, MemLp (inducedHermiteFun g n) 2 (volume.restrict Ω))
    (hr : InnerProductSpace.IsRieszSequence ℝ (inducedHermiteLp Ω g hmem) A B) :
    ∃ a : ℝ, 0 < a ∧ Integrable (fun y : ℝ ↦ Real.exp (a * |y|))
      ((((volume.restrict Ω).map (piecewiseZero' Ω g)) + volume).withDensity
        fun y ↦ ENNReal.ofReal (Real.exp (-y ^ 2))) := by
  set μ := (volume.restrict Ω).map (piecewiseZero' Ω g)
  have hhr := InnerProductSpace.isRieszSequence_iff.mp hr
  have hB0 : 0 ≤ B := (hhr.1.trans_le hhr.2.1).le
  refine ⟨1, one_pos,
    (by fun_prop : Measurable fun y : ℝ ↦ Real.exp (1 * |y|)).aestronglyMeasurable, ?_⟩
  have hmeas_w : Measurable (fun y : ℝ ↦ ENNReal.ofReal (Real.exp (-y ^ 2))) := by fun_prop
  rw [HasFiniteIntegral, lintegral_withDensity_eq_lintegral_mul_non_measurable₀ (μ + volume)
    hmeas_w.aemeasurable (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    lintegral_add_measure]
  have hterm_fn : ∀ y : ℝ, (∑' k : ℕ, ENNReal.ofReal
      (((y ^ 2 / 2) ^ k / (k.factorial : ℝ)) * Real.exp (-y ^ 2))) =
      ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * y ^ 2)) := fun y ↦ by
    have hexp_eq : Real.exp (y ^ 2 / 2) = ∑' k : ℕ, (y ^ 2 / 2) ^ k / (k.factorial : ℝ) :=
      congrFun (Real.exp_eq_exp_ℝ.trans NormedSpace.exp_eq_tsum_div) (y ^ 2 / 2)
    have hs : HasSum (fun k : ℕ ↦ ((y ^ 2 / 2) ^ k / (k.factorial : ℝ)) * Real.exp (-y ^ 2))
        (Real.exp (y ^ 2 / 2) * Real.exp (-y ^ 2)) := by
      have hs0 := (Real.summable_pow_div_factorial (y ^ 2 / 2)).hasSum
      rw [← hexp_eq] at hs0
      exact hs0.mul_right _
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity)
      ((Real.summable_pow_div_factorial (y ^ 2 / 2)).mul_right _), hs.tsum_eq,
      ← Real.exp_add]; ring_nf
  have hpt_le : ∀ y : ℝ, ENNReal.ofReal (Real.exp (-y ^ 2)) * ‖Real.exp (1 * |y|)‖ₑ ≤
      ENNReal.ofReal (Real.exp (1 / 2 : ℝ)) *
        ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * y ^ 2)) := fun y ↦ by
    rw [Real.eNorm_eq_ofReal (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (by nlinarith [sq_nonneg (|y| - 1), sq_abs y]))
  have hterm_meas : ∀ k : ℕ, Measurable (fun y : ℝ ↦ ENNReal.ofReal
      (((y ^ 2 / 2) ^ k / (k.factorial : ℝ)) * Real.exp (-y ^ 2))) := fun _ ↦ by fun_prop
  have hterm_le : ∀ k : ℕ, ∫⁻ y, ENNReal.ofReal (((y ^ 2 / 2) ^ k / (k.factorial : ℝ)) *
        Real.exp (-y ^ 2)) ∂μ ≤
      ENNReal.ofReal B * ∫⁻ y, ENNReal.ofReal (((y ^ 2 / 2) ^ k / (k.factorial : ℝ)) *
        Real.exp (-y ^ 2)) ∂volume := fun k ↦ by
    obtain ⟨hint_vol, hint_map, -, hBk⟩ :=
      polynomial_gaussian_bounds_of_isRieszSequence hΩ hg hmem hr (Polynomial.X ^ k)
    have hpow : ∀ y : ℝ, ENNReal.ofReal (((y ^ 2 / 2) ^ k / (k.factorial : ℝ)) *
          Real.exp (-y ^ 2)) =
        ENNReal.ofReal ((2 : ℝ) ^ k * (k.factorial : ℝ))⁻¹ *
          ENNReal.ofReal ((Polynomial.X ^ k).eval y ^ 2 * Real.exp (-y ^ 2)) := fun y ↦ by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [div_pow, div_eq_mul_inv, div_eq_mul_inv]
      simp only [Polynomial.eval_pow, Polynomial.eval_X]
      ring
    simp_rw [hpow]
    have hm1 : Measurable (fun y : ℝ ↦ ENNReal.ofReal
        ((Polynomial.X ^ k).eval y ^ 2 * Real.exp (-y ^ 2))) := by fun_prop
    rw [lintegral_const_mul _ hm1, lintegral_const_mul _ hm1, ← mul_assoc,
      mul_comm (ENNReal.ofReal B), mul_assoc]
    gcongr
    rw [← ofReal_integral_eq_lintegral_ofReal hint_map (Eventually.of_forall fun _ ↦ by positivity),
      ← ofReal_integral_eq_lintegral_ofReal hint_vol (Eventually.of_forall fun _ ↦ by positivity),
      ← ENNReal.ofReal_mul hB0]
    exact ENNReal.ofReal_le_ofReal hBk
  have hvol_lt : ∫⁻ y, ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * y ^ 2)) ∂volume < ∞ := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_sq (by positivity))
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
    exact ENNReal.ofReal_lt_top
  have hμ_lt : ∫⁻ y, ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * y ^ 2)) ∂μ < ∞ := by
    have h1 : (∫⁻ y, ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * y ^ 2)) ∂μ) =
        ∑' k : ℕ, ∫⁻ y, ENNReal.ofReal
          (((y ^ 2 / 2) ^ k / (k.factorial : ℝ)) * Real.exp (-y ^ 2)) ∂μ := by
      simp_rw [← hterm_fn]; exact lintegral_tsum fun k ↦ (hterm_meas k).aemeasurable
    have h2 : (∫⁻ y, ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * y ^ 2)) ∂volume) =
        ∑' k : ℕ, ∫⁻ y, ENNReal.ofReal
          (((y ^ 2 / 2) ^ k / (k.factorial : ℝ)) * Real.exp (-y ^ 2)) ∂volume := by
      simp_rw [← hterm_fn]; exact lintegral_tsum fun k ↦ (hterm_meas k).aemeasurable
    calc (∫⁻ y, ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * y ^ 2)) ∂μ)
        ≤ ∑' k : ℕ, ENNReal.ofReal B * ∫⁻ y, ENNReal.ofReal
            (((y ^ 2 / 2) ^ k / (k.factorial : ℝ)) * Real.exp (-y ^ 2)) ∂volume := by
          rw [h1]; exact tsum_le_tsum hterm_le
      _ = ENNReal.ofReal B * ∫⁻ y, ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * y ^ 2)) ∂volume := by
          rw [ENNReal.tsum_mul_left, h2]
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvol_lt
  refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
  · exact (lintegral_mono hpt_le).trans_lt (by
      rw [lintegral_const_mul _ (by fun_prop)]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμ_lt)
  · exact (lintegral_mono hpt_le).trans_lt (by
      rw [lintegral_const_mul _ (by fun_prop)]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvol_lt)

private lemma l2_abs_sq_sub_integral_le {γ : Measure ℝ} {u v : Lp ℝ 2 γ} :
    ∫ y, |u y ^ 2 - v y ^ 2| ∂γ ≤ ‖u - v‖ * ‖u + v‖ := by
  have hint_prod : Integrable (fun y ↦ ‖(u - v) y‖ * ‖(u + v) y‖) γ :=
    (Lp.memLp (u - v)).norm.integrable_mul (Lp.memLp (u + v)).norm
  have hae : ∀ᵐ y ∂γ, |u y ^ 2 - v y ^ 2| ≤ ‖(u - v) y‖ * ‖(u + v) y‖ := by
    filter_upwards [Lp.coeFn_sub u v, Lp.coeFn_add u v] with y hs ha
    rw [hs, ha, Pi.sub_apply, Pi.add_apply, Real.norm_eq_abs, Real.norm_eq_abs, ← abs_mul]
    exact le_of_eq (congrArg abs (by ring))
  have hint_abs : Integrable (fun y ↦ |u y ^ 2 - v y ^ 2|) γ :=
    hint_prod.mono' (((Lp.aestronglyMeasurable u).pow 2).sub
      ((Lp.aestronglyMeasurable v).pow 2)).norm
      (hae.mono fun y hy ↦ by
        change ‖|u y ^ 2 - v y ^ 2|‖ ≤ _
        rwa [Real.norm_of_nonneg (abs_nonneg _)])
  have hcs : ∀ w₁ w₂ : Lp ℝ 2 γ, ∫ y, ‖w₁ y‖ * ‖w₂ y‖ ∂γ ≤ ‖w₁‖ * ‖w₂‖ := fun w₁ w₂ ↦ by
    have h1 : MemLp (fun y ↦ ‖w₁ y‖) 2 γ := (Lp.memLp w₁).norm
    have h2 : MemLp (fun y ↦ ‖w₂ y‖) 2 γ := (Lp.memLp w₂).norm
    have hin := real_inner_le_norm (h1.toLp _) (h2.toLp _)
    have hL : ⟪h1.toLp _, h2.toLp _⟫_ℝ = ∫ y, ‖w₁ y‖ * ‖w₂ y‖ ∂γ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [h1.coeFn_toLp, h2.coeFn_toLp] with y hy1 hy2
      rw [hy1, hy2, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real,
        mul_comm]
    have hN : ∀ w : Lp ℝ 2 γ, ‖(Lp.memLp w).norm.toLp _‖ = ‖w‖ := fun w ↦ by
      rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_norm _ (Lp.aestronglyMeasurable w)]
    rw [hL, hN w₁, hN w₂] at hin; exact hin
  exact (integral_mono_ae hint_abs hint_prod hae).trans (hcs (u - v) (u + v))

private lemma exists_poly_sq_close {μ : Measure ℝ}
    {hmem : ∀ n, MemLp (fun y : ℝ ↦ (algebraMap ℝ ℝ) ((Polynomial.X ^ n : Polynomial ℝ).eval y /
      Real.sqrt 1)) 2 (μ.withDensity fun y ↦ ENNReal.ofReal (Real.exp (-y ^ 2)))}
    (hdense : Dense (Submodule.span ℝ (Set.range (TauCeti.bareNormalizedLp (𝕜 := ℝ)
      (fun n y ↦ (Polynomial.X ^ n : Polynomial ℝ).eval y) (fun y ↦ Real.exp (-y ^ 2))
      (fun _ ↦ 1) hmem)) :
      Set (Lp ℝ 2 (μ.withDensity fun y ↦ ENNReal.ofReal (Real.exp (-y ^ 2))))))
    {f₀ : ℝ → ℝ}
    (hf₀ : MemLp f₀ 2 (μ.withDensity fun y ↦ ENNReal.ofReal (Real.exp (-y ^ 2))))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ q : Polynomial ℝ, ∫ y, |q.eval y ^ 2 - f₀ y ^ 2|
      ∂(μ.withDensity fun y ↦ ENNReal.ofReal (Real.exp (-y ^ 2))) < ε := by
  let γ := μ.withDensity fun y ↦ ENNReal.ofReal (Real.exp (-y ^ 2))
  let v : Lp ℝ 2 γ := hf₀.toLp f₀
  let M : ℝ := ‖v‖ + 1
  let δ : ℝ := min 1 (ε / (2 * M))
  have hM : 0 < M := by positivity
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  obtain ⟨u, hdist, hu_span⟩ := Metric.dense_iff.mp hdense v δ hδ
  rw [Metric.mem_ball, dist_eq_norm] at hdist
  have hu_poly : ∃ q : Polynomial ℝ, ⇑u =ᵐ[γ] fun y ↦ q.eval y := by
    refine Submodule.span_induction ?_
      ⟨0, (Lp.coeFn_zero ℝ 2 γ).mono fun y hy ↦ by simpa using hy⟩ ?_ ?_ hu_span
    · rintro z ⟨n, rfl⟩
      refine ⟨Polynomial.X ^ n, ?_⟩
      filter_upwards [TauCeti.coeFn_bareNormalizedLp (𝕜 := ℝ)
        (fun n y ↦ (Polynomial.X ^ n : Polynomial ℝ).eval y) (fun y ↦ Real.exp (-y ^ 2))
        (fun _ ↦ 1) hmem n] with y hy
      simpa using hy
    · rintro a b - - ⟨qa, hqa⟩ ⟨qb, hqb⟩
      refine ⟨qa + qb, ?_⟩
      filter_upwards [Lp.coeFn_add a b, hqa, hqb] with y h1 h2 h3
      rw [h1, Pi.add_apply, h2, h3, Polynomial.eval_add]
    · rintro c a - ⟨qa, hqa⟩
      refine ⟨Polynomial.C c * qa, ?_⟩
      filter_upwards [Lp.coeFn_smul c a, hqa] with y h1 h2
      rw [h1, Pi.smul_apply, smul_eq_mul, h2, Polynomial.eval_mul, Polynomial.eval_C]
  obtain ⟨q, hq_ae⟩ := hu_poly
  refine ⟨q, ?_⟩
  have heq : ∫ y, |q.eval y ^ 2 - f₀ y ^ 2| ∂γ = ∫ y, |u y ^ 2 - v y ^ 2| ∂γ := by
    refine integral_congr_ae ?_
    filter_upwards [hq_ae, hf₀.coeFn_toLp] with y h1 h2; rw [h1, h2]
  have hsum : ‖u + v‖ ≤ 2 * M := by
    have hu_le : ‖u‖ ≤ ‖v‖ + 1 :=
      (norm_le_insert' u v).trans (by linarith [min_le_left 1 (ε / (2 * M))])
    exact (norm_add_le u v).trans (by linarith)
  rw [heq]
  calc ∫ y, |u y ^ 2 - v y ^ 2| ∂γ ≤ ‖u - v‖ * ‖u + v‖ := l2_abs_sq_sub_integral_le
    _ < δ * (2 * M) := by
        by_cases h0 : ‖u + v‖ = 0
        · rw [h0, mul_zero]; positivity
        · exact (mul_lt_mul_of_pos_right hdist
            (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))).trans_le
            (mul_le_mul_of_nonneg_left hsum hδ.le)
    _ ≤ (ε / (2 * M)) * (2 * M) := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
    _ = ε := by field_simp

private lemma indicator_exp_memLp_gaussian {μ : Measure ℝ} {ER : Set ℝ} (hER : MeasurableSet ER)
    (R : ℕ) (hER_sub : ER ⊆ Metric.closedBall 0 R)
    (hγ_fin : (μ.withDensity fun y ↦ ENNReal.ofReal (Real.exp (-y ^ 2))) Set.univ < ∞) :
    MemLp (ER.indicator fun y ↦ Real.exp (y ^ 2 / 2)) 2
      (μ.withDensity fun y ↦ ENNReal.ofReal (Real.exp (-y ^ 2))) := by
  let γ := μ.withDensity fun y ↦ ENNReal.ofReal (Real.exp (-y ^ 2))
  have : IsFiniteMeasure γ := ⟨hγ_fin⟩
  refine MemLp.of_bound
    ((by fun_prop : Measurable fun y : ℝ ↦ Real.exp (y ^ 2 / 2)).indicator hER).aestronglyMeasurable
    (Real.exp ((R : ℝ) ^ 2 / 2)) (Eventually.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ ER
  · rw [Set.indicator_of_mem hy, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    have hyb : |y| ≤ (R : ℝ) := by simpa [Metric.mem_closedBall, Real.dist_eq] using hER_sub hy
    nlinarith [abs_nonneg y, sq_abs y]
  · rw [Set.indicator_of_notMem hy, norm_zero]; exact (Real.exp_pos _).le

private lemma poly_gaussian_close_to_set {μ₁ μ₂ : Measure ℝ} {ER : Set ℝ} (hER : MeasurableSet ER)
    {q : Polynomial ℝ}
    (hq1 : Integrable (fun y ↦ q.eval y ^ 2 * Real.exp (-y ^ 2)) μ₁)
    (hq2 : Integrable (fun y ↦ q.eval y ^ 2 * Real.exp (-y ^ 2)) μ₂)
    (hf₀ : MemLp (ER.indicator fun y ↦ Real.exp (y ^ 2 / 2)) 2
      ((μ₁ + μ₂).withDensity fun y ↦ ENNReal.ofReal (Real.exp (-y ^ 2)))) :
    |∫ y, q.eval y ^ 2 * Real.exp (-y ^ 2) ∂μ₁ - (μ₁ ER).toReal| ≤
      ∫ y, |q.eval y ^ 2 - (ER.indicator (fun y ↦ Real.exp (y ^ 2 / 2)) y) ^ 2|
        ∂((μ₁ + μ₂).withDensity fun y ↦ ENNReal.ofReal (Real.exp (-y ^ 2))) ∧
    |∫ y, q.eval y ^ 2 * Real.exp (-y ^ 2) ∂μ₂ - (μ₂ ER).toReal| ≤
      ∫ y, |q.eval y ^ 2 - (ER.indicator (fun y ↦ Real.exp (y ^ 2 / 2)) y) ^ 2|
        ∂((μ₁ + μ₂).withDensity fun y ↦ ENNReal.ofReal (Real.exp (-y ^ 2))) := by
  let w : ℝ → ℝ := fun y ↦ Real.exp (-y ^ 2)
  have hw_meas : Measurable w := by fun_prop
  let γ₁ := μ₁.withDensity fun y ↦ ENNReal.ofReal (w y)
  let γ₂ := μ₂.withDensity fun y ↦ ENNReal.ofReal (w y)
  let γ := (μ₁ + μ₂).withDensity fun y ↦ ENNReal.ofReal (w y)
  have hγ_add : γ = γ₁ + γ₂ := by
    ext t ht
    rw [_root_.add_apply, withDensity_apply _ ht, withDensity_apply _ ht, withDensity_apply _ ht,
      Measure.restrict_add, lintegral_add_measure]
  have hle₁ : γ₁ ≤ (μ₁ + μ₂).withDensity fun y ↦ ENNReal.ofReal (Real.exp (-y ^ 2)) := by
    change γ₁ ≤ γ; rw [hγ_add]; exact Measure.le_add_right le_rfl
  have hle₂ : γ₂ ≤ (μ₁ + μ₂).withDensity fun y ↦ ENNReal.ofReal (Real.exp (-y ^ 2)) := by
    change γ₂ ≤ γ; rw [hγ_add]; exact Measure.le_add_left le_rfl
  let f₀ : ℝ → ℝ := ER.indicator fun y ↦ Real.exp (y ^ 2 / 2)
  have hf₀_sq_w : ∀ y : ℝ, f₀ y ^ 2 * w y = ER.indicator 1 y := fun y ↦ by
    by_cases hy : y ∈ ER
    · simp only [f₀, w, Set.indicator_of_mem hy, Pi.one_apply]
      rw [sq, mul_assoc, ← Real.exp_add, ← Real.exp_add]; ring_nf; exact Real.exp_zero
    · simp [f₀, hy]
  have hint_γ_eq : ∀ {ν : Measure ℝ} (fn : ℝ → ℝ),
      ∫ y, fn y ^ 2 ∂(ν.withDensity fun y ↦ ENNReal.ofReal (w y)) = ∫ y, fn y ^ 2 * w y ∂ν :=
    fun {ν} fn ↦ by
      rw [integral_withDensity_eq_integral_toReal_smul hw_meas.ennreal_ofReal
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      exact integral_congr_ae (Eventually.of_forall fun y ↦ by
        dsimp only [w]; rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, mul_comm])
  have hw_nn1 : AEMeasurable (fun y ↦ (w y).toNNReal) μ₁ :=
    (measurable_real_toNNReal.comp hw_meas).aemeasurable
  have hw_nn2 : AEMeasurable (fun y ↦ (w y).toNNReal) μ₂ :=
    (measurable_real_toNNReal.comp hw_meas).aemeasurable
  have hw_eq : (fun y ↦ ENNReal.ofReal (w y)) = fun y ↦ ((w y).toNNReal : ℝ≥0∞) := by
    ext y; simp only [w]
    rw [ENNReal.ofReal_eq_coe_nnreal (Real.exp_pos (-y ^ 2)).le,
      Real.toNNReal_of_nonneg (Real.exp_pos (-y ^ 2)).le]
  have hq_γ₁ : Integrable (fun y ↦ q.eval y ^ 2) γ₁ := by
    change Integrable (fun y ↦ q.eval y ^ 2) (μ₁.withDensity fun y ↦ ENNReal.ofReal (w y))
    rw [hw_eq, integrable_withDensity_iff_integrable_coe_smul₀ hw_nn1]
    exact hq1.congr (Eventually.of_forall fun y ↦ by
      simp [Real.coe_toNNReal _ (Real.exp_pos _).le, w, mul_comm])
  have hq_γ₂ : Integrable (fun y ↦ q.eval y ^ 2) γ₂ := by
    change Integrable (fun y ↦ q.eval y ^ 2) (μ₂.withDensity fun y ↦ ENNReal.ofReal (w y))
    rw [hw_eq, integrable_withDensity_iff_integrable_coe_smul₀ hw_nn2]
    exact hq2.congr (Eventually.of_forall fun y ↦ by
      simp [Real.coe_toNNReal _ (Real.exp_pos _).le, w, mul_comm])
  have hf_γ₁ : Integrable (fun y ↦ f₀ y ^ 2) γ₁ := hf₀.integrable_sq.mono_measure hle₁
  have hf_γ₂ : Integrable (fun y ↦ f₀ y ^ 2) γ₂ := hf₀.integrable_sq.mono_measure hle₂
  have habs_γ : Integrable (fun y ↦ |q.eval y ^ 2 - f₀ y ^ 2|) γ := by
    rw [hγ_add]; exact (hq_γ₁.sub hf_γ₁).abs.add_measure (hq_γ₂.sub hf_γ₂).abs
  have hf₁ : ∫ y, f₀ y ^ 2 ∂γ₁ = (μ₁ ER).toReal := by
    rw [hint_γ_eq]; simp_rw [hf₀_sq_w]; rw [integral_indicator_one hER, Measure.real_def]
  have hf₂ : ∫ y, f₀ y ^ 2 ∂γ₂ = (μ₂ ER).toReal := by
    rw [hint_γ_eq]; simp_rw [hf₀_sq_w]; rw [integral_indicator_one hER, Measure.real_def]
  refine ⟨?_, ?_⟩
  · rw [← hint_γ_eq q.eval, ← hf₁, ← integral_sub hq_γ₁ hf_γ₁]
    exact abs_integral_le_integral_abs.trans (integral_mono_measure hle₁
      (Eventually.of_forall fun _ ↦ abs_nonneg _) habs_γ)
  · rw [← hint_γ_eq q.eval, ← hf₂, ← integral_sub hq_γ₂ hf_γ₂]
    exact abs_integral_le_integral_abs.trans (integral_mono_measure hle₂
      (Eventually.of_forall fun _ ↦ abs_nonneg _) habs_γ)

private lemma real_measure_bounds_of_dense_gaussian {μ₁ μ₂ : Measure ℝ} {ER : Set ℝ}
    (hER : MeasurableSet ER) {A B : ℝ} (hA0 : 0 < A) (hB0 : 0 < B)
    {hmem : ∀ n, MemLp (fun y : ℝ ↦ (algebraMap ℝ ℝ) ((Polynomial.X ^ n : Polynomial ℝ).eval y /
      Real.sqrt 1)) 2 ((μ₁ + μ₂).withDensity fun y ↦ ENNReal.ofReal (Real.exp (-y ^ 2)))}
    (hdense : Dense (Submodule.span ℝ (Set.range (TauCeti.bareNormalizedLp (𝕜 := ℝ)
      (fun n y ↦ (Polynomial.X ^ n : Polynomial ℝ).eval y) (fun y ↦ Real.exp (-y ^ 2))
      (fun _ ↦ 1) hmem)) :
      Set (Lp ℝ 2 ((μ₁ + μ₂).withDensity fun y ↦ ENNReal.ofReal (Real.exp (-y ^ 2))))))
    (hf₀ : MemLp (ER.indicator fun y ↦ Real.exp (y ^ 2 / 2)) 2
      ((μ₁ + μ₂).withDensity fun y ↦ ENNReal.ofReal (Real.exp (-y ^ 2))))
    (hpoly : ∀ q : Polynomial ℝ,
      Integrable (fun y ↦ q.eval y ^ 2 * Real.exp (-y ^ 2)) μ₂ ∧
      Integrable (fun y ↦ q.eval y ^ 2 * Real.exp (-y ^ 2)) μ₁ ∧
      A * (∫ y, q.eval y ^ 2 * Real.exp (-y ^ 2) ∂μ₂) ≤
        ∫ y, q.eval y ^ 2 * Real.exp (-y ^ 2) ∂μ₁ ∧
      (∫ y, q.eval y ^ 2 * Real.exp (-y ^ 2) ∂μ₁) ≤
        B * ∫ y, q.eval y ^ 2 * Real.exp (-y ^ 2) ∂μ₂) :
    A * (μ₂ ER).toReal ≤ (μ₁ ER).toReal ∧ (μ₁ ER).toReal ≤ B * (μ₂ ER).toReal := by
  refine ⟨le_of_forall_pos_lt_add fun ε hε ↦ ?_, le_of_forall_pos_lt_add fun ε hε ↦ ?_⟩
  · obtain ⟨q, hq⟩ := exists_poly_sq_close hdense hf₀ (ε := ε / (A + 1)) (by positivity)
    obtain ⟨hq2, hq1, hAq, -⟩ := hpoly q
    obtain ⟨d1, d2⟩ := poly_gaussian_close_to_set hER hq1 hq2 hf₀
    have hd1 : ∫ y, q.eval y ^ 2 * Real.exp (-y ^ 2) ∂μ₁ - (μ₁ ER).toReal ≤
        ∫ y, |q.eval y ^ 2 - (ER.indicator (fun y ↦ Real.exp (y ^ 2 / 2)) y) ^ 2|
          ∂((μ₁ + μ₂).withDensity fun y ↦ ENNReal.ofReal (Real.exp (-y ^ 2))) :=
      (abs_le.mp d1).2
    have hd2 : (μ₂ ER).toReal - ∫ y, q.eval y ^ 2 * Real.exp (-y ^ 2) ∂μ₂ ≤
        ∫ y, |q.eval y ^ 2 - (ER.indicator (fun y ↦ Real.exp (y ^ 2 / 2)) y) ^ 2|
          ∂((μ₁ + μ₂).withDensity fun y ↦ ENNReal.ofReal (Real.exp (-y ^ 2))) := by
      linarith [(abs_le.mp d2).1]
    have hmul := mul_le_mul_of_nonneg_left hd2 hA0.le
    have h_eps : (A + 1) * ∫ y, |q.eval y ^ 2 - (ER.indicator (fun y ↦ Real.exp (y ^ 2 / 2)) y) ^ 2|
        ∂((μ₁ + μ₂).withDensity fun y ↦ ENNReal.ofReal (Real.exp (-y ^ 2))) < ε := by
      calc (A + 1) * _ < (A + 1) * (ε / (A + 1)) := mul_lt_mul_of_pos_left hq (by positivity)
        _ = ε := by field_simp
    linarith
  · obtain ⟨q, hq⟩ := exists_poly_sq_close hdense hf₀ (ε := ε / (B + 1)) (by positivity)
    obtain ⟨hq2, hq1, -, hBq⟩ := hpoly q
    obtain ⟨d1, d2⟩ := poly_gaussian_close_to_set hER hq1 hq2 hf₀
    have hd1 : (μ₁ ER).toReal - ∫ y, q.eval y ^ 2 * Real.exp (-y ^ 2) ∂μ₁ ≤
        ∫ y, |q.eval y ^ 2 - (ER.indicator (fun y ↦ Real.exp (y ^ 2 / 2)) y) ^ 2|
          ∂((μ₁ + μ₂).withDensity fun y ↦ ENNReal.ofReal (Real.exp (-y ^ 2))) := by
      linarith [(abs_le.mp d1).1]
    have hd2 : ∫ y, q.eval y ^ 2 * Real.exp (-y ^ 2) ∂μ₂ - (μ₂ ER).toReal ≤
        ∫ y, |q.eval y ^ 2 - (ER.indicator (fun y ↦ Real.exp (y ^ 2 / 2)) y) ^ 2|
          ∂((μ₁ + μ₂).withDensity fun y ↦ ENNReal.ofReal (Real.exp (-y ^ 2))) :=
      (abs_le.mp d2).2
    have hmul := mul_le_mul_of_nonneg_left hd2 hB0.le
    have h_eps : (B + 1) * ∫ y, |q.eval y ^ 2 - (ER.indicator (fun y ↦ Real.exp (y ^ 2 / 2)) y) ^ 2|
        ∂((μ₁ + μ₂).withDensity fun y ↦ ENNReal.ofReal (Real.exp (-y ^ 2))) < ε := by
      calc (B + 1) * _ < (B + 1) * (ε / (B + 1)) := mul_lt_mul_of_pos_left hq (by positivity)
        _ = ε := by field_simp
    linarith

private lemma gaussian_sum_measure_univ_lt_top {Ω : Set ℝ} {g : ℝ → ℝ} {A B : ℝ}
    (hΩ : IsOpen Ω) (hg : DifferentiableOn ℝ g Ω)
    (hmem : ∀ n, MemLp (inducedHermiteFun g n) 2 (volume.restrict Ω))
    (hr : InnerProductSpace.IsRieszSequence ℝ (inducedHermiteLp Ω g hmem) A B) :
    (((volume.restrict Ω).map (piecewiseZero' Ω g) + volume).withDensity
      fun y ↦ ENNReal.ofReal (Real.exp (-y ^ 2))) Set.univ < ∞ := by
  obtain ⟨hv1, hm1, -, -⟩ := polynomial_gaussian_bounds_of_isRieszSequence hΩ hg hmem hr 1
  have h1 : (fun y : ℝ ↦ (1 : Polynomial ℝ).eval y ^ 2 * Real.exp (-y ^ 2)) =
      fun y ↦ Real.exp (-y ^ 2) := by ext; simp
  rw [h1] at hv1 hm1
  have hm_lt : ∫⁻ y, ENNReal.ofReal (Real.exp (-y ^ 2))
      ∂((volume.restrict Ω).map (piecewiseZero' Ω g)) < ∞ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hm1
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
    exact ENNReal.ofReal_lt_top
  have hv_lt : ∫⁻ y, ENNReal.ofReal (Real.exp (-y ^ 2)) ∂volume < ∞ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hv1
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
    exact ENNReal.ofReal_lt_top
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_add_measure]
  exact ENNReal.add_lt_top.mpr ⟨hm_lt, hv_lt⟩

private lemma memLp_monomial_gaussian {μ : Measure ℝ}
    (hexp : ∃ a, 0 < a ∧ Integrable (fun y : ℝ ↦ Real.exp (a * |y|))
      (μ.withDensity fun y ↦ ENNReal.ofReal (Real.exp (-y ^ 2)))) (n : ℕ) :
    MemLp (fun y : ℝ ↦ (algebraMap ℝ ℝ)
      ((Polynomial.X ^ n : Polynomial ℝ).eval y / Real.sqrt 1)) 2
      (μ.withDensity fun y ↦ ENNReal.ofReal (Real.exp (-y ^ 2))) :=
  TauCeti.memLp_two_bareNormalized (𝕜 := ℝ) hexp
    (fun k ↦ (Polynomial.X ^ k : Polynomial ℝ)) (fun _ ↦ (1 : ℝ)) n

private lemma dense_monomials_gaussian {μ : Measure ℝ}
    (hexp : ∃ a, 0 < a ∧ Integrable (fun y : ℝ ↦ Real.exp (a * |y|))
      (μ.withDensity fun y ↦ ENNReal.ofReal (Real.exp (-y ^ 2)))) :
    Dense (Submodule.span ℝ (Set.range (TauCeti.bareNormalizedLp (𝕜 := ℝ)
      (fun n y ↦ (Polynomial.X ^ n : Polynomial ℝ).eval y) (fun y ↦ Real.exp (-y ^ 2))
      (fun _ ↦ (1 : ℝ)) (memLp_monomial_gaussian hexp))) :
      Set (Lp ℝ 2 (μ.withDensity fun y ↦ ENNReal.ofReal (Real.exp (-y ^ 2))))) := by
  have horth := TauCeti.orthogonal_span_range_bareNormalizedLp_eq_bot (𝕜 := ℝ)
    (fun n ↦ (Polynomial.X ^ n : Polynomial ℝ)) (fun y ↦ Real.exp (-y ^ 2)) (fun _ ↦ (1 : ℝ))
    (fun n ↦ Polynomial.degree_X_pow n) (fun _ ↦ zero_lt_one) hexp
    (memLp_monomial_gaussian hexp)
  exact Submodule.dense_iff_topologicalClosure_eq_top.mpr
    (Submodule.orthogonal_eq_bot_iff.mp (by simpa using horth))

private lemma pushforward_measure_bounds_bounded {Ω : Set ℝ} {g : ℝ → ℝ} {A B : ℝ}
    (hΩ : IsOpen Ω) (hg : DifferentiableOn ℝ g Ω)
    (hmem : ∀ n, MemLp (inducedHermiteFun g n) 2 (volume.restrict Ω))
    (hr : InnerProductSpace.IsRieszSequence ℝ (inducedHermiteLp Ω g hmem) A B)
    {E : Set ℝ} (hE : MeasurableSet E) (R : ℕ) :
    ENNReal.ofReal A * volume (E ∩ Metric.closedBall 0 R) ≤
        ((volume.restrict Ω).map (piecewiseZero' Ω g)) (E ∩ Metric.closedBall 0 R) ∧
      ((volume.restrict Ω).map (piecewiseZero' Ω g)) (E ∩ Metric.closedBall 0 R) ≤
        ENNReal.ofReal B * volume (E ∩ Metric.closedBall 0 R) := by
  have hw_meas : Measurable (fun y : ℝ ↦ Real.exp (-y ^ 2)) := by fun_prop
  have hγ_fin := gaussian_sum_measure_univ_lt_top hΩ hg hmem hr
  have hexp := exp_moment_sum_gaussian hΩ hg hmem hr
  have hpoly := polynomial_gaussian_bounds_of_isRieszSequence hΩ hg hmem hr
  generalize ((volume.restrict Ω).map (piecewiseZero' Ω g)) = μ₁ at hγ_fin hexp hpoly ⊢
  have hdense := dense_monomials_gaussian hexp
  have hER : MeasurableSet (E ∩ Metric.closedBall 0 R) := hE.inter measurableSet_closedBall
  have hf₀_mem := indicator_exp_memLp_gaussian hER R inter_subset_right hγ_fin
  have hμ_ER_lt : μ₁ (E ∩ Metric.closedBall 0 R) < ∞ := by
    calc μ₁ (E ∩ Metric.closedBall 0 R)
        = ∫⁻ _ in E ∩ Metric.closedBall 0 R, 1 ∂μ₁ := by simp
      _ ≤ ∫⁻ y in E ∩ Metric.closedBall 0 R,
            ENNReal.ofReal (Real.exp ((R : ℝ) ^ 2)) * ENNReal.ofReal (Real.exp (-y ^ 2)) ∂μ₁ := by
          refine setLIntegral_mono (measurable_const.mul hw_meas.ennreal_ofReal) fun y hy ↦ ?_
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_one]
          have hyb : |y| ≤ (R : ℝ) := by simpa [Metric.mem_closedBall, Real.dist_eq] using hy.2
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← Real.exp_add, Real.one_le_exp_iff]; nlinarith [abs_nonneg y, sq_abs y]
      _ = ENNReal.ofReal (Real.exp ((R : ℝ) ^ 2)) *
            (μ₁.withDensity fun y ↦ ENNReal.ofReal (Real.exp (-y ^ 2)))
              (E ∩ Metric.closedBall 0 R) := by
          rw [lintegral_const_mul _ hw_meas.ennreal_ofReal, withDensity_apply _ hER]
      _ ≤ ENNReal.ofReal (Real.exp ((R : ℝ) ^ 2)) *
            ((μ₁ + volume).withDensity fun y ↦ ENNReal.ofReal (Real.exp (-y ^ 2))) Set.univ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [withDensity_apply _ hER, withDensity_apply _ MeasurableSet.univ,
            Measure.restrict_univ, lintegral_add_measure]
          exact (setLIntegral_le_lintegral _ _).trans (le_add_right le_rfl)
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hγ_fin
  have hv_ER_lt : volume (E ∩ Metric.closedBall 0 R) < ∞ :=
    (measure_mono inter_subset_right).trans_lt measure_closedBall_lt_top
  have hhr := InnerProductSpace.isRieszSequence_iff.mp hr
  have hA0 : 0 < A := hhr.1
  have hB0 : 0 < B := hhr.1.trans_le hhr.2.1
  have hreal := real_measure_bounds_of_dense_gaussian hER hA0 hB0 hdense hf₀_mem hpoly
  refine ⟨?_, ?_⟩
  · rw [← ENNReal.ofReal_toReal hμ_ER_lt.ne, ← ENNReal.ofReal_toReal hv_ER_lt.ne,
      ← ENNReal.ofReal_mul hA0.le]; exact ENNReal.ofReal_le_ofReal hreal.1
  · rw [← ENNReal.ofReal_toReal hμ_ER_lt.ne, ← ENNReal.ofReal_toReal hv_ER_lt.ne,
      ← ENNReal.ofReal_mul hB0.le]; exact ENNReal.ofReal_le_ofReal hreal.2

private lemma pushforward_measure_bounds_of_isRieszSequence {Ω : Set ℝ} {g : ℝ → ℝ} {A B : ℝ}
    (hΩ : IsOpen Ω) (hg : DifferentiableOn ℝ g Ω)
    (hmem : ∀ n, MemLp (inducedHermiteFun g n) 2 (volume.restrict Ω))
    (hr : InnerProductSpace.IsRieszSequence ℝ (inducedHermiteLp Ω g hmem) A B)
    {E : Set ℝ} (hE : MeasurableSet E) :
    ENNReal.ofReal A * volume E ≤ ((volume.restrict Ω).map (piecewiseZero' Ω g)) E ∧
      ((volume.restrict Ω).map (piecewiseZero' Ω g)) E ≤ ENNReal.ofReal B * volume E := by
  have hmono : Monotone fun R : ℕ ↦ E ∩ Metric.closedBall 0 R := fun _ _ hmn ↦
    inter_subset_inter_right E (Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hmn))
  have hU : (⋃ R : ℕ, E ∩ Metric.closedBall 0 R) = E := by
    rw [← inter_iUnion, Metric.iUnion_closedBall_nat 0, inter_univ]
  have hv : Tendsto (fun R : ℕ ↦ volume (E ∩ Metric.closedBall 0 R)) atTop (𝓝 (volume E)) := by
    have ht := tendsto_measure_iUnion_atTop (μ := volume) hmono
    rw [hU] at ht; exact ht
  have hμ : Tendsto (fun R : ℕ ↦ ((volume.restrict Ω).map (piecewiseZero' Ω g))
      (E ∩ Metric.closedBall 0 R)) atTop
      (𝓝 (((volume.restrict Ω).map (piecewiseZero' Ω g)) E)) := by
    have ht := tendsto_measure_iUnion_atTop
      (μ := (volume.restrict Ω).map (piecewiseZero' Ω g)) hmono
    rw [hU] at ht; exact ht
  exact ⟨le_of_tendsto_of_tendsto (ENNReal.Tendsto.const_mul hv (Or.inr ENNReal.ofReal_ne_top)) hμ
      (Eventually.of_forall fun R ↦ (pushforward_measure_bounds_bounded hΩ hg hmem hr hE R).1),
    le_of_tendsto_of_tendsto hμ (ENNReal.Tendsto.const_mul hv (Or.inr ENNReal.ofReal_ne_top))
      (Eventually.of_forall fun R ↦ (pushforward_measure_bounds_bounded hΩ hg hmem hr hE R).2)⟩

private lemma full_image_of_isRieszSequence {Ω : Set ℝ} {g : ℝ → ℝ} {A B : ℝ}
    (hΩ : IsOpen Ω) (hg : DifferentiableOn ℝ g Ω)
    (hmem : ∀ n, MemLp (inducedHermiteFun g n) 2 (volume.restrict Ω))
    (hr : InnerProductSpace.IsRieszSequence ℝ (inducedHermiteLp Ω g hmem) A B) :
    volume (Set.univ \ g '' Ω) = 0 := by
  have hcm : MeasurableSet (Set.univ \ g '' Ω) :=
    MeasurableSet.univ.diff (measurableSet_image_open' hΩ hg.continuousOn)
  have hmap0 : ((volume.restrict Ω).map (piecewiseZero' Ω g)) (Set.univ \ g '' Ω) = 0 := by
    rw [Measure.map_apply (measurable_piecewiseZero' hΩ hg) hcm,
      Measure.restrict_apply (measurable_piecewiseZero' hΩ hg hcm)]
    have hpre : piecewiseZero' Ω g ⁻¹' (Set.univ \ g '' Ω) ∩ Ω = ∅ := by
      ext x; simp only [mem_inter_iff, mem_preimage, Set.mem_sdiff, mem_empty_iff_false,
        iff_false, not_and]
      intro hnot hxΩ; exact hnot.2 ⟨x, hxΩ, (piecewiseZero'_apply_of_mem g hxΩ).symm⟩
    rw [hpre, measure_empty]
  have hlow := (pushforward_measure_bounds_of_isRieszSequence hΩ hg hmem hr hcm).1
  rw [hmap0, nonpos_iff_eq_zero, mul_eq_zero] at hlow
  exact hlow.resolve_left
    (ENNReal.ofReal_pos.mpr (InnerProductSpace.isRieszSequence_iff.mp hr).1).ne'

private lemma abs_deriv_lower_bound_of_isRieszSequence {Ω : Set ℝ} {g : ℝ → ℝ} {A B : ℝ}
    (hΩ : IsOpen Ω) (hg : DifferentiableOn ℝ g Ω)
    (hmem : ∀ n, MemLp (inducedHermiteFun g n) 2 (volume.restrict Ω))
    (hr : InnerProductSpace.IsRieszSequence ℝ (inducedHermiteLp Ω g hmem) A B) :
    ∀ᵐ x ∂volume.restrict Ω, B⁻¹ ≤ |deriv g x| := by
  have hhr := InnerProductSpace.isRieszSequence_iff.mp hr
  have hB0 : 0 < B := hhr.1.trans_le hhr.2.1
  have hle : ∀ s, MeasurableSet s → (volume.restrict Ω) s < ∞ →
      ∫⁻ _ in s, ENNReal.ofReal B⁻¹ ∂(volume.restrict Ω) ≤
        ∫⁻ x in s, ENNReal.ofReal |deriv g x| ∂(volume.restrict Ω) := fun s hs _ ↦ by
    have hsΩ : MeasurableSet (s ∩ Ω) := hs.inter hΩ.measurableSet
    set T := toMeasurable volume (g '' (s ∩ Ω))
    have hT : MeasurableSet T := measurableSet_toMeasurable volume (g '' (s ∩ Ω))
    have hsub : s ∩ Ω ⊆ piecewiseZero' Ω g ⁻¹' T ∩ Ω := fun x hx ↦
      ⟨by rw [mem_preimage, piecewiseZero'_apply_of_mem g hx.2]
          exact subset_toMeasurable _ _ ⟨x, hx, rfl⟩, hx.2⟩
    have hmu := (pushforward_measure_bounds_of_isRieszSequence hΩ hg hmem hr hT).2
    rw [Measure.map_apply (measurable_piecewiseZero' hΩ hg) hT,
      Measure.restrict_apply (measurable_piecewiseZero' hΩ hg hT), measure_toMeasurable] at hmu
    have hjac : volume (g '' (s ∩ Ω)) ≤ ∫⁻ x in s ∩ Ω, ENNReal.ofReal |deriv g x| := by
      simpa [ContinuousLinearMap.det_toSpanSingleton] using
        addHaar_image_le_lintegral_abs_det_fderiv volume hsΩ
          (f := g) (f' := fun x ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv g x))
          (fun x hx ↦ (hasDerivAt_of_open hΩ hg hx.2).hasFDerivAt.hasFDerivWithinAt)
    have hstep : volume (s ∩ Ω) ≤ ENNReal.ofReal B * ∫⁻ x in s ∩ Ω, ENNReal.ofReal |deriv g x| :=
      (measure_mono hsub).trans (hmu.trans (by gcongr))
    rw [Measure.restrict_restrict hs, setLIntegral_const, ENNReal.ofReal_inv_of_pos hB0]
    have hmul := mul_le_mul_of_nonneg_left hstep (by positivity : 0 ≤ (ENNReal.ofReal B)⁻¹)
    rwa [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hB0).ne'
      ENNReal.ofReal_ne_top, one_mul] at hmul
  filter_upwards [ae_le_of_forall_setLIntegral_le_of_sigmaFinite (μ := volume.restrict Ω)
    measurable_const hle] with _ hx
  exact (ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)).mp hx

private lemma abs_deriv_upper_bound_of_isRieszSequence_injOn {Ω : Set ℝ} {g : ℝ → ℝ} {A B : ℝ}
    (hΩ : IsOpen Ω) (hg : DifferentiableOn ℝ g Ω) (hinj : Set.InjOn g Ω)
    (hmem : ∀ n, MemLp (inducedHermiteFun g n) 2 (volume.restrict Ω))
    (hr : InnerProductSpace.IsRieszSequence ℝ (inducedHermiteLp Ω g hmem) A B) :
    ∀ᵐ x ∂volume.restrict Ω, |deriv g x| ≤ A⁻¹ := by
  have hA0 : 0 < A := (InnerProductSpace.isRieszSequence_iff.mp hr).1
  have hle : ∀ s, MeasurableSet s → (volume.restrict Ω) s < ∞ →
      ∫⁻ x in s, ENNReal.ofReal |deriv g x| ∂(volume.restrict Ω) ≤
        ∫⁻ _ in s, ENNReal.ofReal A⁻¹ ∂(volume.restrict Ω) := fun s hs _ ↦ by
    have hsΩ : MeasurableSet (s ∩ Ω) := hs.inter hΩ.measurableSet
    have himg : MeasurableSet (g '' (s ∩ Ω)) :=
      hsΩ.image_of_continuousOn_injOn (hg.continuousOn.mono inter_subset_right)
        (hinj.mono inter_subset_right)
    have hmu := (pushforward_measure_bounds_of_isRieszSequence hΩ hg hmem hr himg).1
    rw [Measure.map_apply (measurable_piecewiseZero' hΩ hg) himg,
      Measure.restrict_apply (measurable_piecewiseZero' hΩ hg himg)] at hmu
    have hpre : piecewiseZero' Ω g ⁻¹' (g '' (s ∩ Ω)) ∩ Ω = s ∩ Ω := by
      ext x; constructor
      · rintro ⟨⟨z, hz, hgz⟩, hxΩ⟩
        rw [piecewiseZero'_apply_of_mem g hxΩ] at hgz; rwa [hinj hz.2 hxΩ hgz] at hz
      · intro hx; exact ⟨⟨x, hx, (piecewiseZero'_apply_of_mem g hx.2).symm⟩, hx.2⟩
    have hcov : volume (g '' (s ∩ Ω)) = ∫⁻ x in s ∩ Ω, ENNReal.ofReal |deriv g x| := by
      simpa using lintegral_image_eq_lintegral_abs_deriv_mul hsΩ
        (fun x hx ↦ (hasDerivAt_of_open hΩ hg hx.2).hasDerivWithinAt)
        (hinj.mono inter_subset_right) 1
    rw [hpre, hcov] at hmu
    rw [Measure.restrict_restrict hs, setLIntegral_const, ENNReal.ofReal_inv_of_pos hA0]
    have hmul := mul_le_mul_of_nonneg_left hmu (by positivity : 0 ≤ (ENNReal.ofReal A)⁻¹)
    rwa [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hA0).ne'
      ENNReal.ofReal_ne_top, one_mul] at hmul
  filter_upwards [ae_le_of_forall_setLIntegral_le_of_sigmaFinite (μ := volume.restrict Ω)
    (measurable_abs_deriv' g).ennreal_ofReal hle] with _ hx
  exact (ENNReal.ofReal_le_ofReal_iff (inv_nonneg.mpr hA0.le)).mp hx

private lemma volume_inter_image_eq_zero_of_isRieszBasis {Ω : Set ℝ} {g : ℝ → ℝ} {A B : ℝ}
    (hΩ : IsOpen Ω) (hg : DifferentiableOn ℝ g Ω)
    (hmem : ∀ n, MemLp (inducedHermiteFun g n) 2 (volume.restrict Ω))
    (hb : InnerProductSpace.IsRieszBasis ℝ (inducedHermiteLp Ω g hmem) A B)
    {J₁ J₂ : Set ℝ} (hJ₁_meas : MeasurableSet J₁) (hJ₁_fin : volume J₁ < ∞)
    (hJ₁_sub : J₁ ⊆ Ω) (hJ₂_sub : J₂ ⊆ Ω) (hdisj : Disjoint J₁ J₂) :
    volume ((g '' J₁) ∩ (g '' J₂)) = 0 := by
  obtain ⟨hr, hdense⟩ := InnerProductSpace.isRieszBasis_iff.mp hb
  have hgm := measurable_piecewiseZero' hΩ hg
  have hmap_le : (volume.restrict Ω).map (piecewiseZero' Ω g) ≤ ENNReal.ofReal B • volume :=
    Measure.le_iff.mpr fun t ht ↦ (pushforward_measure_bounds_of_isRieszSequence hΩ hg hmem hr ht).2
  set T : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume.restrict Ω) :=
    Lp.compOfMapLeSmul ℝ hgm ENNReal.ofReal_ne_top hmap_le
  have hqmp : QuasiMeasurePreserving (piecewiseZero' Ω g) (volume.restrict Ω) volume :=
    QuasiMeasurePreserving.of_map_le_smul hgm hmap_le
  have hT_basis : ∀ n, T (TauCeti.hermiteFunctionLp ℝ n) = inducedHermiteLp Ω g hmem n := fun n ↦ by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_compOfMapLeSmul (𝕜 := ℝ) hgm ENNReal.ofReal_ne_top hmap_le
      (TauCeti.hermiteFunctionLp ℝ n), hqmp.ae_eq_comp (TauCeti.coeFn_hermiteFunctionLp_real n),
      coeFn_inducedHermiteLp Ω g hmem n, ae_restrict_mem hΩ.measurableSet] with x h1 h2 h3 hxΩ
    rw [h1, h3, inducedHermiteFun_apply]; simpa [piecewiseZero'_apply_of_mem g hxΩ] using h2
  have hA0 : 0 < A := (InnerProductSpace.isRieszSequence_iff.mp hr).1
  have hlow_all : ∀ u : Lp ℝ 2 (volume : Measure ℝ), √A * ‖u‖ ≤ ‖T u‖ := fun u ↦ by
    have hd := (InnerProductSpace.isRieszBasis_iff.mp
      (TauCeti.hermiteHilbertBasis ℝ).isRieszBasis).2
    rw [TauCeti.coe_hermiteHilbertBasis] at hd
    have hsq : A * ‖u‖ ^ 2 ≤ ‖T u‖ ^ 2 := by
      have hcl : IsClosed {w : Lp ℝ 2 (volume : Measure ℝ) | A * ‖w‖ ^ 2 ≤ ‖T w‖ ^ 2} :=
        isClosed_le (continuous_const.mul (continuous_norm.pow 2)) ((T.continuous.norm).pow 2)
      refine hcl.closure_subset_iff.mpr (fun w hw ↦ ?_) (hd u)
      obtain ⟨c₀, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hw
      change A * ‖∑ i ∈ c₀.support, c₀ i • TauCeti.hermiteFunctionLp ℝ i‖ ^ 2 ≤
        ‖T (∑ i ∈ c₀.support, c₀ i • TauCeti.hermiteFunctionLp ℝ i)‖ ^ 2
      rw [map_sum]
      have hsum_eq : ∑ x ∈ c₀.support, T (c₀ x • TauCeti.hermiteFunctionLp ℝ x) =
          ∑ x ∈ c₀.support, c₀ x • inducedHermiteLp Ω g hmem x :=
        Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, hT_basis i]
      have h2 : ‖∑ i ∈ c₀.support, c₀ i • TauCeti.hermiteFunctionLp ℝ i‖ ^ 2 =
          ∑ i ∈ c₀.support, ‖c₀ i‖ ^ 2 := by
        simpa [LinearIsometry.toSpanSingleton_apply] using
          (TauCeti.orthonormal_hermiteFunctionLp (𝕜 := ℝ)).orthogonalFamily.norm_sum c₀ c₀.support
      rw [hsum_eq, h2]; exact hr.le_norm_sum_sq c₀.support c₀
    rw [← Real.sqrt_sq (norm_nonneg (T u)), ← Real.sqrt_sq (norm_nonneg u), ← Real.sqrt_mul hA0.le]
    exact Real.sqrt_le_sqrt hsq
  have hanti : AntilipschitzWith (Real.toNNReal √A)⁻¹ T := T.antilipschitz_of_bound fun u ↦ by
    rw [NNReal.coe_inv, Real.coe_toNNReal _ (Real.sqrt_nonneg A),
      le_inv_mul_iff₀ (Real.sqrt_pos.mpr hA0)]
    exact hlow_all u
  have hsurj : Function.Surjective T :=
    (T.bijective_iff_dense_range_and_antilipschitz.mpr ⟨by
      rw [eq_top_iff, ← Submodule.dense_iff_topologicalClosure_eq_top.mp hdense]
      refine Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_)
      rintro _ ⟨n, rfl⟩; exact ⟨TauCeti.hermiteFunctionLp ℝ n, hT_basis n⟩, _, hanti⟩).2
  have hJ₁_res : (volume.restrict Ω) J₁ ≠ ∞ := by
    rw [Measure.restrict_apply hJ₁_meas]
    exact ((measure_mono inter_subset_left).trans_lt hJ₁_fin).ne
  obtain ⟨u, hu⟩ := hsurj (indicatorConstLp 2 hJ₁_meas hJ₁_res (1 : ℝ))
  have hae : (fun x ↦ (u : ℝ → ℝ) (g x)) =ᵐ[volume.restrict Ω] J₁.indicator (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [Lp.coeFn_compOfMapLeSmul (𝕜 := ℝ) hgm ENNReal.ofReal_ne_top hmap_le u,
      (hu ▸ indicatorConstLp_coeFn (p := 2) (hs := hJ₁_meas) (hμs := hJ₁_res) (c := (1 : ℝ))),
      ae_restrict_mem hΩ.measurableSet] with x h1 h2 hxΩ
    rw [← piecewiseZero'_apply_of_mem g hxΩ]; exact h1.symm.trans h2
  set S₁ : Set ℝ := {x ∈ J₁ | (u : ℝ → ℝ) (g x) = 1}
  set S₂ : Set ℝ := {x ∈ J₂ | (u : ℝ → ℝ) (g x) = 0}
  have hae' : volume {x | ¬(x ∈ Ω → (u : ℝ → ℝ) (g x) = J₁.indicator (fun _ ↦ (1 : ℝ)) x)} = 0 :=
    ae_iff.mp ((ae_restrict_iff' hΩ.measurableSet).mp hae)
  have hN₁ : volume (J₁ \ S₁) = 0 :=
    measure_mono_null (show J₁ \ S₁ ⊆ {x | ¬(x ∈ Ω → (u : ℝ → ℝ) (g x) =
      J₁.indicator (fun _ ↦ (1 : ℝ)) x)} from
      fun x hx h ↦ hx.2 ⟨hx.1, by simpa [hx.1] using h (hJ₁_sub hx.1)⟩) hae'
  have hN₂ : volume (J₂ \ S₂) = 0 :=
    measure_mono_null (show J₂ \ S₂ ⊆ {x | ¬(x ∈ Ω → (u : ℝ → ℝ) (g x) =
      J₁.indicator (fun _ ↦ (1 : ℝ)) x)} from fun x hx h ↦ hx.2 ⟨hx.1, by
        have hnot : x ∉ J₁ := Set.disjoint_right.mp hdisj hx.1
        simpa [hnot] using h (hJ₂_sub hx.1)⟩) hae'
  have hsub : (g '' J₁) ∩ (g '' J₂) ⊆ g '' (J₁ \ S₁) ∪ g '' (J₂ \ S₂) := by
    rintro y ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, hgx⟩⟩
    by_cases h1 : x₁ ∈ S₁
    · by_cases h2 : x₂ ∈ S₂
      · exfalso; have := h1.2; have := h2.2; rw [hgx] at this; linarith
      · exact Or.inr ⟨x₂, ⟨hx₂, h2⟩, hgx⟩
    · exact Or.inl ⟨x₁, ⟨hx₁, h1⟩, rfl⟩
  exact measure_mono_null hsub (measure_union_null
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (hg.mono (Set.sdiff_subset.trans hJ₁_sub)) hN₁)
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (hg.mono (Set.sdiff_subset.trans hJ₂_sub)) hN₂))

private lemma injOn_Ioo_of_isRieszBasis {Ω : Set ℝ} {g : ℝ → ℝ} {A B : ℝ}
    (hΩ : IsOpen Ω) (hg : DifferentiableOn ℝ g Ω)
    (hmem : ∀ n, MemLp (inducedHermiteFun g n) 2 (volume.restrict Ω))
    (hb : InnerProductSpace.IsRieszBasis ℝ (inducedHermiteLp Ω g hmem) A B)
    {a b : ℝ} (hab : Ioo a b ⊆ Ω) : Set.InjOn g (Ioo a b) := by
  have hr := (InnerProductSpace.isRieszBasis_iff.mp hb).1
  have hhr := InnerProductSpace.isRieszSequence_iff.mp hr
  have hB0 : 0 < B := hhr.1.trans_le hhr.2.1
  have hpos := abs_deriv_lower_bound_of_isRieszSequence hΩ hg hmem hr
  intro u hu v hv hguv
  by_contra hne
  wlog huv : u < v generalizing u v with h
  · exact h hv hu hguv.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp huv) (Ne.symm hne))
  have hIcc : Icc u v ⊆ Ω := (Icc_subset_Ioo hu.1 hv.2).trans hab
  have hnc : ∃ w ∈ Ioo u v, g w ≠ g u := by
    by_contra hc; push Not at hc
    have h0 : ∀ᵐ x ∂volume.restrict (Ioo u v), |deriv g x| = 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have heq : g =ᶠ[𝓝 x] fun _ ↦ g u := Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) hc
      rw [heq.deriv_eq, deriv_const, abs_zero]
    have hbot : ∀ᵐ x ∂volume.restrict (Ioo u v), False := by
      filter_upwards [ae_mono (Measure.restrict_mono (Ioo_subset_Icc_self.trans hIcc) le_rfl) hpos,
        h0] with _ h1 h2; linarith [inv_pos.mpr hB0]
    have hv0 : volume (Ioo u v) = 0 := by
      rw [← Measure.restrict_apply_univ]
      simpa using ae_iff.mp hbot
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hv0; linarith
  obtain ⟨w, hw, hgw⟩ := hnc
  have hv0 : volume ((g '' Ioo u w) ∩ (g '' Ioo w v)) = 0 :=
    volume_inter_image_eq_zero_of_isRieszBasis hΩ hg hmem hb measurableSet_Ioo
      (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
      ((Ioo_subset_Ioo_right hw.2.le).trans (Ioo_subset_Icc_self.trans hIcc))
      ((Ioo_subset_Ioo_left hw.1.le).trans (Ioo_subset_Icc_self.trans hIcc))
      (Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1])
  have hc₁ : ContinuousOn g (Icc u w) :=
    hg.continuousOn.mono ((Icc_subset_Icc_right hw.2.le).trans hIcc)
  have hc₂ : ContinuousOn g (Icc w v) :=
    hg.continuousOn.mono ((Icc_subset_Icc_left hw.1.le).trans hIcc)
  rcases lt_or_gt_of_ne hgw with hlt | hgt
  · have h1 : Ioo (g w) (g u) ⊆ g '' Ioo u w := fun y hy ↦ by
      obtain ⟨z, hz, hgz⟩ := intermediate_value_Icc' hw.1.le hc₁ (Ioo_subset_Icc_self hy)
      exact ⟨z, ⟨lt_of_le_of_ne hz.1 (by rintro rfl; linarith [hy.2]),
        lt_of_le_of_ne hz.2 (by rintro rfl; linarith [hy.1])⟩, hgz⟩
    have h2 : Ioo (g w) (g u) ⊆ g '' Ioo w v := fun y hy ↦ by
      rw [hguv] at hy
      obtain ⟨z, hz, hgz⟩ := intermediate_value_Icc hw.2.le hc₂ (Ioo_subset_Icc_self hy)
      exact ⟨z, ⟨lt_of_le_of_ne hz.1 (by rintro rfl; linarith [hy.1]),
        lt_of_le_of_ne hz.2 (by rintro rfl; linarith [hy.2])⟩, hgz⟩
    have h0 := measure_mono_null (subset_inter h1 h2) hv0
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h0; linarith
  · have h1 : Ioo (g u) (g w) ⊆ g '' Ioo u w := fun y hy ↦ by
      obtain ⟨z, hz, hgz⟩ := intermediate_value_Icc hw.1.le hc₁ (Ioo_subset_Icc_self hy)
      exact ⟨z, ⟨lt_of_le_of_ne hz.1 (by rintro rfl; linarith [hy.1]),
        lt_of_le_of_ne hz.2 (by rintro rfl; linarith [hy.2])⟩, hgz⟩
    have h2 : Ioo (g u) (g w) ⊆ g '' Ioo w v := fun y hy ↦ by
      rw [hguv] at hy
      obtain ⟨z, hz, hgz⟩ := intermediate_value_Icc' hw.2.le hc₂ (Ioo_subset_Icc_self hy)
      exact ⟨z, ⟨lt_of_le_of_ne hz.1 (by rintro rfl; linarith [hy.2]),
        lt_of_le_of_ne hz.2 (by rintro rfl; linarith [hy.1])⟩, hgz⟩
    have h0 := measure_mono_null (subset_inter h1 h2) hv0
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h0; linarith

private lemma injOn_of_isRieszBasis {Ω : Set ℝ} {g : ℝ → ℝ} {A B : ℝ}
    (hΩ : IsOpen Ω) (hg : DifferentiableOn ℝ g Ω)
    (hmem : ∀ n, MemLp (inducedHermiteFun g n) 2 (volume.restrict Ω))
    (hb : InnerProductSpace.IsRieszBasis ℝ (inducedHermiteLp Ω g hmem) A B) :
    Set.InjOn g Ω := by
  intro x₁ hx₁ x₂ hx₂ hgeq
  by_contra hne
  obtain ⟨r₁, hr₁, hb₁⟩ := Metric.isOpen_iff.mp hΩ x₁ hx₁
  obtain ⟨r₂, hr₂, hb₂⟩ := Metric.isOpen_iff.mp hΩ x₂ hx₂
  set r := min (min r₁ r₂) (|x₁ - x₂| / 2)
  have hr : 0 < r := lt_min (lt_min hr₁ hr₂) (half_pos (abs_pos.mpr (sub_ne_zero.mpr hne)))
  have hI₁ : Ioo (x₁ - r) (x₁ + r) ⊆ Ω := fun z hz ↦
    hb₁ (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))
      (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hz.1, hz.2]))
  have hI₂ : Ioo (x₂ - r) (x₂ + r) ⊆ Ω := fun z hz ↦
    hb₂ (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))
      (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hz.1, hz.2]))
  have hdisj : Disjoint (Ioo (x₁ - r) (x₁ + r)) (Ioo (x₂ - r) (x₂ + r)) :=
    Set.disjoint_left.mpr fun z h1 h2 ↦ by
      have := min_le_right (min r₁ r₂) (|x₁ - x₂| / 2)
      have ha : |z - x₁| < r := abs_lt.mpr ⟨by linarith [h1.1], by linarith [h1.2]⟩
      have hb' : |z - x₂| < r := abs_lt.mpr ⟨by linarith [h2.1], by linarith [h2.2]⟩
      have ht : |x₁ - x₂| ≤ |z - x₁| + |z - x₂| := by
        rw [show x₁ - x₂ = -(z - x₁) + (z - x₂) by ring]
        exact (abs_add_le _ _).trans (by rw [abs_neg])
      linarith
  have hnhds : ∀ {x : ℝ}, Ioo (x - r) (x + r) ⊆ Ω →
      ∃ ε > 0, Ioo (g x - ε) (g x + ε) ⊆ g '' Ioo (x - r) (x + r) := fun {x} hIx ↦ by
    have hIcc : Icc (x - r / 2) (x + r / 2) ⊆ Ioo (x - r) (x + r) := fun _ hz ↦
      ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hcC : ContinuousOn g (Icc (x - r / 2) (x + r / 2)) := hg.continuousOn.mono (hIcc.trans hIx)
    have hxl : x - r / 2 ∈ Ioo (x - r) (x + r) := hIcc ⟨by linarith, by linarith⟩
    have hxm : x ∈ Ioo (x - r) (x + r) := ⟨by linarith, by linarith⟩
    have hxu : x + r / 2 ∈ Ioo (x - r) (x + r) := hIcc ⟨by linarith, by linarith⟩
    rcases (hg.continuousOn.mono hIx).strictMonoOn_of_injOn_Ioo (by linarith)
        (injOn_Ioo_of_isRieszBasis hΩ hg hmem hb hIx) with hm | ha
    · have hl : g (x - r / 2) < g x := hm hxl hxm (by linarith)
      have hu : g x < g (x + r / 2) := hm hxm hxu (by linarith)
      set ε := min (g x - g (x - r / 2)) (g (x + r / 2) - g x)
      refine ⟨ε, lt_min (sub_pos.mpr hl) (sub_pos.mpr hu), fun y hy ↦ ?_⟩
      have hyC : y ∈ Icc (g (x - r / 2)) (g (x + r / 2)) :=
        ⟨by linarith [hy.1, min_le_left (g x - g (x - r / 2)) (g (x + r / 2) - g x)],
         by linarith [hy.2, min_le_right (g x - g (x - r / 2)) (g (x + r / 2) - g x)]⟩
      obtain ⟨z, hz, hgz⟩ := intermediate_value_Icc (by linarith : x - r / 2 ≤ x + r / 2) hcC hyC
      exact ⟨z, hIcc hz, hgz⟩
    · have hl : g (x + r / 2) < g x := ha hxm hxu (by linarith)
      have hu : g x < g (x - r / 2) := ha hxl hxm (by linarith)
      set ε := min (g x - g (x + r / 2)) (g (x - r / 2) - g x)
      refine ⟨ε, lt_min (sub_pos.mpr hl) (sub_pos.mpr hu), fun y hy ↦ ?_⟩
      have hyC : y ∈ Icc (g (x + r / 2)) (g (x - r / 2)) :=
        ⟨by linarith [hy.1, min_le_left (g x - g (x + r / 2)) (g (x - r / 2) - g x)],
         by linarith [hy.2, min_le_right (g x - g (x + r / 2)) (g (x - r / 2) - g x)]⟩
      obtain ⟨z, hz, hgz⟩ := intermediate_value_Icc' (by linarith : x - r / 2 ≤ x + r / 2) hcC hyC
      exact ⟨z, hIcc hz, hgz⟩
  obtain ⟨ε₁, hε₁, hs₁⟩ := hnhds hI₁
  obtain ⟨ε₂, hε₂, hs₂⟩ := hnhds hI₂
  rw [← hgeq] at hs₂
  set ε := min ε₁ ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂
  have hsub : Ioo (g x₁ - ε) (g x₁ + ε) ⊆
      (g '' Ioo (x₁ - r) (x₁ + r)) ∩ (g '' Ioo (x₂ - r) (x₂ + r)) :=
    subset_inter
      ((Ioo_subset_Ioo (by linarith [min_le_left ε₁ ε₂])
        (by linarith [min_le_left ε₁ ε₂])).trans hs₁)
      ((Ioo_subset_Ioo (by linarith [min_le_right ε₁ ε₂])
        (by linarith [min_le_right ε₁ ε₂])).trans hs₂)
  have h0 := measure_mono_null hsub (volume_inter_image_eq_zero_of_isRieszBasis hΩ hg hmem hb
    measurableSet_Ioo (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top) hI₁ hI₂ hdisj)
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h0; linarith

/-! #### Sharp Repaired Theorem 2.1, Whole-Line Specialization, and Orthonormality Rigidity -/

/-- **Sharp Riesz-basis characterization on an open subset `Ω ⊆ ℝ`.**
Let `Ω ⊆ ℝ` be open and `g : ℝ → ℝ` be differentiable at every point of `Ω` with `|g'|` essentially
bounded on `Ω`. Then the induced Hermite sequence `φ_n = h_n ∘ g` lies in `L²(Ω)` and forms a
Riesz basis of `L²(Ω)` if and only if `g` is injective on `Ω`, `|g'|` is essentially bounded away
from zero on `Ω`, and `ℝ \ g(Ω)` has Lebesgue measure zero. -/
theorem isRieszBasis_inducedHermite_iff {Ω : Set ℝ} {g : ℝ → ℝ}
    (hΩ : IsOpen Ω) (hg : ∀ x ∈ Ω, DifferentiableAt ℝ g x)
    (hK_ex : ∃ K, ∀ᵐ x ∂volume.restrict Ω, |deriv g x| ≤ K) :
    (∃ hmem : ∀ n, MemLp (inducedHermiteFun g n) 2 (volume.restrict Ω),
        ∃ A B, InnerProductSpace.IsRieszBasis ℝ (inducedHermiteLp Ω g hmem) A B) ↔
      Set.InjOn g Ω ∧ (∃ k > 0, ∀ᵐ x ∂volume.restrict Ω, k ≤ |deriv g x|) ∧
        volume (Set.univ \ g '' Ω) = 0 := by
  have hg_on : DifferentiableOn ℝ g Ω := fun x hx ↦ (hg x hx).differentiableWithinAt
  constructor
  · rintro ⟨hmem, A, B, hb⟩
    have hr := (InnerProductSpace.isRieszBasis_iff.mp hb).1
    have hhr := InnerProductSpace.isRieszSequence_iff.mp hr
    exact ⟨injOn_of_isRieszBasis hΩ hg_on hmem hb,
      ⟨B⁻¹, inv_pos.mpr (hhr.1.trans_le hhr.2.1),
        abs_deriv_lower_bound_of_isRieszSequence hΩ hg_on hmem hr⟩,
      full_image_of_isRieszSequence hΩ hg_on hmem hr⟩
  · rintro ⟨hinj, ⟨k, hk0, hk⟩, hfull⟩
    obtain ⟨K, hK⟩ := hK_ex
    exact ⟨memLp_inducedHermiteFun hΩ hg_on hinj hk0 hk, K⁻¹, k⁻¹,
      isRieszBasis_inducedHermiteLp hΩ hg_on hinj hk0 hk hK hfull⟩

/-- **Whole-line Riesz-basis characterization (`Ω = ℝ`).**
When `g : ℝ → ℝ` is differentiable everywhere with `|g'|` essentially bounded, the induced Hermite
sequence forms a Riesz basis of `L²(ℝ)` if and only if `g` is injective and `|g'|` is essentially
bounded away from zero (surjectivity onto `ℝ` follows automatically). -/
theorem isRieszBasis_inducedHermite_univ_iff {g : ℝ → ℝ}
    (hg : Differentiable ℝ g) (hK_ex : ∃ K, ∀ᵐ x ∂volume, |deriv g x| ≤ K) :
    (∃ hmem : ∀ n, MemLp (inducedHermiteFun g n) 2 (volume.restrict Set.univ),
        ∃ A B, InnerProductSpace.IsRieszBasis ℝ (inducedHermiteLp Set.univ g hmem) A B) ↔
      Function.Injective g ∧ ∃ k > 0, ∀ᵐ x ∂volume, k ≤ |deriv g x| := by
  rw [isRieszBasis_inducedHermite_iff isOpen_univ (fun x _ ↦ hg x)
    (by simpa [Measure.restrict_univ] using hK_ex)]
  refine ⟨fun ⟨hinj, ⟨k, hk0, hk⟩, _⟩ ↦
    ⟨Set.injOn_univ.mp hinj, k, hk0, by simpa [Measure.restrict_univ] using hk⟩,
    fun ⟨hinj, k, hk0, hk⟩ ↦ ⟨hinj.injOn, ⟨k, hk0, by simpa [Measure.restrict_univ] using hk⟩, ?_⟩⟩
  rw [Set.image_univ, (surjective_of_injective_deriv_lower_bound hg hinj hk0 hk).range_eq,
    Set.sdiff_self, measure_empty]

/-- **Orthonormality rigidity for unweighted induced Hermite functions.**
On open `Ω ⊆ ℝ` with `g` differentiable at every point of `Ω`, `φ_n = h_n ∘ g` lies in `L²(Ω)` and
forms a complete orthonormal system of `L²(Ω)` if and only if `g` is injective on `Ω`,
`volume (ℝ \ g(Ω)) = 0`, and `|g'(x)| = 1` almost everywhere on `Ω`. -/
theorem orthonormal_dense_inducedHermiteLp_iff {Ω : Set ℝ} {g : ℝ → ℝ}
    (hΩ : IsOpen Ω) (hg : ∀ x ∈ Ω, DifferentiableAt ℝ g x) :
    (∃ hmem : ∀ n, MemLp (inducedHermiteFun g n) 2 (volume.restrict Ω),
        Orthonormal ℝ (inducedHermiteLp Ω g hmem) ∧
          Dense (Submodule.span ℝ (Set.range (inducedHermiteLp Ω g hmem)) :
            Set (Lp ℝ 2 (volume.restrict Ω)))) ↔
      Set.InjOn g Ω ∧ volume (Set.univ \ g '' Ω) = 0 ∧
        ∀ᵐ x ∂volume.restrict Ω, |deriv g x| = 1 := by
  have hg_on : DifferentiableOn ℝ g Ω := fun x hx ↦ (hg x hx).differentiableWithinAt
  constructor
  · rintro ⟨hmem, horth, hdense⟩
    have hb : InnerProductSpace.IsRieszBasis ℝ (inducedHermiteLp Ω g hmem) 1 1 :=
      InnerProductSpace.isRieszBasis_iff.mpr ⟨horth.isRieszSequence, hdense⟩
    have hinj := injOn_of_isRieszBasis hΩ hg_on hmem hb
    refine ⟨hinj, full_image_of_isRieszSequence hΩ hg_on hmem horth.isRieszSequence, ?_⟩
    filter_upwards [abs_deriv_lower_bound_of_isRieszSequence hΩ hg_on hmem horth.isRieszSequence,
      abs_deriv_upper_bound_of_isRieszSequence_injOn hΩ hg_on hinj hmem horth.isRieszSequence]
      with _ h1 h2
    simp only [inv_one] at h1 h2; exact le_antisymm h2 h1
  · rintro ⟨hinj, hfull, hone⟩
    have hk : ∀ᵐ x ∂volume.restrict Ω, (1 : ℝ) ≤ |deriv g x| := hone.mono fun _ h ↦ h.ge
    have hK : ∀ᵐ x ∂volume.restrict Ω, |deriv g x| ≤ (1 : ℝ) := hone.mono fun _ h ↦ h.le
    have hmem := memLp_inducedHermiteFun hΩ hg_on hinj one_pos hk
    have hb := isRieszBasis_inducedHermiteLp hΩ hg_on hinj one_pos hk hK hfull hmem
    refine ⟨hmem, orthonormal_iff_ite.mpr fun m n ↦ ?_,
      (InnerProductSpace.isRieszBasis_iff.mp hb).2⟩
    have hmemAbs := memLp_inducedHermiteDualAbs hmem hK
    have heq : inducedHermiteDualAbsLp Ω g hmemAbs n = inducedHermiteLp Ω g hmem n := by
      refine Lp.ext ?_
      filter_upwards [coeFn_inducedHermiteDualAbsLp Ω g hmemAbs n,
        coeFn_inducedHermiteLp Ω g hmem n, hone] with _ h1 h2 hx
      rw [h1, h2, inducedHermiteDualAbs_apply, inducedHermiteFun_apply, hx, mul_one]
    rw [← heq]
    exact inner_inducedHermiteLp_dualAbsLp hΩ hg_on hinj one_pos hk hK hfull hmem hmemAbs m n

/-! #### Sharpness Counterexamples for Proper Open Unbounded Domains and Signed Duals -/

/-- **Counterexample on the open unbounded half-line `Ω = (0, ∞)` with `g = id`.**
All hypotheses of the unguarded statement hold (`IsOpen (Ioi 0)`, `¬ IsBounded (Ioi 0)`,
`Differentiable ℝ id`, `InjOn id (Ioi 0)`, `∀ x, deriv id x = 1`, `hmem : ∀ n, MemLp ...`), yet:
1. `(φ_n)` is not a Riesz basis of `L²(0, ∞)` for any `A, B : ℝ`;
2. `⟪φ_0, φ_0 g'⟫_{L²(0, ∞)} = 1 / 2 ≠ 1`;
3. `compLpCLM` has a nontrivial kernel. -/
theorem not_isRieszBasis_inducedHermite_Ioi_id :
    IsOpen (Set.Ioi (0 : ℝ)) ∧ ¬ Bornology.IsBounded (Set.Ioi (0 : ℝ)) ∧
      Differentiable ℝ (id : ℝ → ℝ) ∧ Set.InjOn (id : ℝ → ℝ) (Set.Ioi 0) ∧
      (∀ x : ℝ, deriv (id : ℝ → ℝ) x = 1) ∧
      ∃ hmem : ∀ n, MemLp (inducedHermiteFun id n) 2 (volume.restrict (Set.Ioi 0)),
        (¬ ∃ A B : ℝ,
            InnerProductSpace.IsRieszBasis ℝ (inducedHermiteLp (Set.Ioi 0) id hmem) A B) ∧
        (∃ hmemSig : ∀ n, MemLp (inducedHermiteDualSigned id n) 2 (volume.restrict (Set.Ioi 0)),
            ⟪inducedHermiteLp (Set.Ioi 0) id hmem 0,
              inducedHermiteDualSignedLp (Set.Ioi 0) id hmemSig 0⟫_ℝ = 1 / 2) ∧
        ∃ u : Lp ℝ 2 (volume : Measure ℝ), u ≠ 0 ∧
          compLpCLM (Ω := Set.Ioi (0 : ℝ)) isOpen_Ioi differentiable_id.differentiableOn
            Function.injective_id.injOn one_pos (Eventually.of_forall fun _ ↦ by simp) u = 0 := by
  have hk : ∀ᵐ x ∂volume.restrict (Set.Ioi (0 : ℝ)), (1 : ℝ) ≤ |deriv (id : ℝ → ℝ) x| :=
    Eventually.of_forall fun _ ↦ by simp
  have hK : ∀ᵐ x ∂volume.restrict (Set.Ioi (0 : ℝ)), |deriv (id : ℝ → ℝ) x| ≤ (1 : ℝ) :=
    Eventually.of_forall fun _ ↦ by simp
  have hmem := memLp_inducedHermiteFun isOpen_Ioi differentiable_id.differentiableOn
    Function.injective_id.injOn one_pos hk
  have hmemSig := memLp_inducedHermiteDualSigned hmem hK
  refine ⟨isOpen_Ioi, ?_, differentiable_id, Function.injective_id.injOn, fun _ ↦ deriv_id _,
    hmem, ?_, ⟨hmemSig, ?_⟩, ?_⟩
  · intro hbdd
    obtain ⟨C, hC⟩ := hbdd.subset_closedBall 0
    have hle : |max C 0 + 1| ≤ C := by
      simpa [Metric.mem_closedBall, Real.dist_eq] using
        hC (show max C 0 + 1 ∈ Set.Ioi (0 : ℝ) by simp; linarith [le_max_right C 0])
    linarith [le_abs_self (max C 0 + 1), le_max_left C 0]
  · rintro ⟨A, B, hb⟩
    have hfull := full_image_of_isRieszSequence isOpen_Ioi differentiable_id.differentiableOn
      hmem (InnerProductSpace.isRieszBasis_iff.mp hb).1
    have hsub : Ioo (-1 : ℝ) 0 ⊆ Set.univ \ (id : ℝ → ℝ) '' Set.Ioi 0 := fun y hy ↦
      ⟨mem_univ y, fun ⟨x, (hx : 0 < x), hxy⟩ ↦ by rw [id_eq] at hxy; linarith [hy.2]⟩
    have h0 := measure_mono_null hsub hfull
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h0; norm_num at h0
  · rw [L2.inner_def]
    have hae : (fun x ↦ ⟪inducedHermiteLp (Set.Ioi 0) id hmem 0 x,
        inducedHermiteDualSignedLp (Set.Ioi 0) id hmemSig 0 x⟫_ℝ) =ᵐ[volume.restrict (Set.Ioi 0)]
        fun x ↦ (Real.sqrt Real.pi)⁻¹ * Real.exp (-1 * x ^ 2) := by
      filter_upwards [coeFn_inducedHermiteLp (Set.Ioi 0) id hmem 0,
        coeFn_inducedHermiteDualSignedLp (Set.Ioi 0) id hmemSig 0] with x h1 h2
      rw [h1, h2, inducedHermiteFun_apply, inducedHermiteDualSigned_apply, id_eq, deriv_id,
        mul_one, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real,
        TauCeti.hermiteFunction_zero, div_mul_div_comm,
        Real.mul_self_sqrt (Real.sqrt_nonneg Real.pi), ← Real.exp_add,
        show -(x ^ 2 / 2) + -(x ^ 2 / 2) = -1 * x ^ 2 by ring, div_eq_inv_mul]
    rw [integral_congr_ae hae, integral_const_mul, integral_gaussian_Ioi 1]
    have hpi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    simp only [div_one]; field_simp
  · let u : Lp ℝ 2 (volume : Measure ℝ) :=
      indicatorConstLp 2 measurableSet_Ioo (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
        (1 : ℝ) (s := Ioo (-1 : ℝ) 0)
    refine ⟨u, ?_, ?_⟩
    · intro hu0
      have hnorm : ‖u‖ = 1 := by
        rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top]
        simp [Measure.real_def, Real.volume_Ioo]
      rw [hu0, norm_zero] at hnorm; norm_num at hnorm
    · refine Lp.ext ?_
      filter_upwards [coeFn_compLpCLM isOpen_Ioi differentiable_id.differentiableOn
        Function.injective_id.injOn one_pos hk u,
        (indicatorConstLp_coeFn (p := 2) (μ := (volume : Measure ℝ)) (s := Ioo (-1 : ℝ) 0)
          (hs := measurableSet_Ioo) (hμs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
          (c := (1 : ℝ))).filter_mono Measure.restrict_le_self.absolutelyContinuous.ae_le,
        Lp.coeFn_zero ℝ 2 (volume.restrict (Set.Ioi 0)),
        ae_restrict_mem isOpen_Ioi.measurableSet] with x h1 h2 h3 (hx : 0 < x)
      rw [h1, id_eq, h2, h3, Pi.zero_apply, Set.indicator_of_notMem]
      intro hm; linarith [hm.2]

/-- **Sign counterexample on `Ω = ℝ` with orientation-reversing `g(x) = -x`.**
The signed dual series `∑' n, ⟪φ_0, φ_n g'⟫_ℝ • φ_n` sums to `-φ_0 ≠ φ_0`. -/
theorem hasSum_signedDual_neg_id_eq_neg :
    ∃ (hmem : ∀ n, MemLp (inducedHermiteFun (fun x : ℝ ↦ -x) n) 2 (volume.restrict Set.univ))
      (hmemSig : ∀ n,
        MemLp (inducedHermiteDualSigned (fun x : ℝ ↦ -x) n) 2 (volume.restrict Set.univ)),
      HasSum (fun n ↦
          ⟪inducedHermiteLp Set.univ (fun x : ℝ ↦ -x) hmem 0,
            inducedHermiteDualSignedLp Set.univ (fun x : ℝ ↦ -x) hmemSig n⟫_ℝ •
            inducedHermiteLp Set.univ (fun x : ℝ ↦ -x) hmem n)
        (-inducedHermiteLp Set.univ (fun x : ℝ ↦ -x) hmem 0) ∧
      -inducedHermiteLp Set.univ (fun x : ℝ ↦ -x) hmem 0 ≠
        inducedHermiteLp Set.univ (fun x : ℝ ↦ -x) hmem 0 := by
  have hg : DifferentiableOn ℝ (fun x : ℝ ↦ -x) Set.univ := differentiable_neg.differentiableOn
  have hinj : Set.InjOn (fun x : ℝ ↦ -x) Set.univ := neg_injective.injOn
  have hderiv : ∀ x : ℝ, deriv (fun t : ℝ ↦ -t) x = -1 := fun x ↦ (hasDerivAt_neg x).deriv
  have hk : ∀ᵐ x ∂volume.restrict Set.univ, (1 : ℝ) ≤ |deriv (fun t : ℝ ↦ -t) x| :=
    Eventually.of_forall fun x ↦ by simp [hderiv x]
  have hK : ∀ᵐ x ∂volume.restrict Set.univ, |deriv (fun t : ℝ ↦ -t) x| ≤ (1 : ℝ) :=
    Eventually.of_forall fun x ↦ by simp [hderiv x]
  have hfull : volume (Set.univ \ (fun x : ℝ ↦ -x) '' Set.univ) = 0 := by
    rw [Set.image_univ, neg_surjective.range_eq, Set.sdiff_self, measure_empty]
  have hmem := memLp_inducedHermiteFun isOpen_univ hg hinj one_pos hk
  have hmemAbs := memLp_inducedHermiteDualAbs hmem hK
  have hmemSig := memLp_inducedHermiteDualSigned hmem hK
  refine ⟨hmem, hmemSig, ?_, ?_⟩
  · have hsig_neg : ∀ n, inducedHermiteDualSignedLp Set.univ (fun x : ℝ ↦ -x) hmemSig n =
        -inducedHermiteDualAbsLp Set.univ (fun x : ℝ ↦ -x) hmemAbs n := fun n ↦ by
      refine Lp.ext ?_
      filter_upwards [coeFn_inducedHermiteDualSignedLp Set.univ (fun x : ℝ ↦ -x) hmemSig n,
        coeFn_inducedHermiteDualAbsLp Set.univ (fun x : ℝ ↦ -x) hmemAbs n,
        Lp.coeFn_neg (inducedHermiteDualAbsLp Set.univ (fun x : ℝ ↦ -x) hmemAbs n)]
        with x h1 h2 h3
      rw [h1, h3, Pi.neg_apply, h2, inducedHermiteDualSigned_apply, inducedHermiteDualAbs_apply,
        hderiv x]; norm_num
    exact (hasSum_inducedHermiteLp_expansion isOpen_univ hg hinj one_pos hk hK hfull
      hmem hmemAbs (inducedHermiteLp Set.univ (fun x : ℝ ↦ -x) hmem 0)).neg.congr_fun fun n ↦ by
        rw [hsig_neg n, inner_neg_right, neg_smul]
  · intro heq
    have hzero : inducedHermiteLp Set.univ (fun x : ℝ ↦ -x) hmem 0 = 0 := by
      set v := inducedHermiteLp Set.univ (fun x : ℝ ↦ -x) hmem 0
      have h2 : (2 : ℝ) • v = 0 := by
        calc (2 : ℝ) • v = v + v := two_smul ℝ v
          _ = -v + v := by rw [heq]
          _ = 0 := neg_add_cancel v
      exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
    have h1 := inner_inducedHermiteLp_dualAbsLp isOpen_univ hg hinj one_pos hk hK hfull
      hmem hmemAbs 0 0
    rw [hzero, inner_zero_left] at h1; norm_num at h1

end RieszCharacterization

end Papers.arxiv_2604_16975
