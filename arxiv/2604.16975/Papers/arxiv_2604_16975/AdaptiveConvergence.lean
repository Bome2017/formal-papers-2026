module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yahya Saleh,
"Convergence theory for Hermite approximations under adaptive coordinate transformations",
arXiv:2604.16975 (v1), https://arxiv.org/abs/2604.16975. Original paper copyright (c) 2026
Yahya Saleh, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2604_16975.AdaptiveHermiteBases
public import Papers.arxiv_2604_16975.CoordinateTransforms
public import Papers.arxiv_2604_16975.HermiteConvergence
public import Papers.arxiv_2604_16975.WeightedComposition

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Equivalence Principles and Spectral/Geometric Convergence for Adaptive Hermite Bases

This module formalizes the main equivalence principles and optimal-transport convergence theorems
from Section 4 and Appendix A.1 of Yahya Saleh, *"Convergence theory for Hermite approximations
under adaptive coordinate transformations"* (`arXiv:2604.16975v1`):

* Orthogonal equivalence principle (`\label{thm:transfer}`): approximating $f \in L^2(\Omega)$ in
  the adaptive orthonormal Hermite span $\mathrm{span}(W_g h_0, \dots, W_g h_{N-1})$ has the
  exact same $L^2$ error as approximating $W_g^{-1} f$ (on $\Omega = \mathbb{R}$, $W_{g^{-1}} f$)
  in the standard Hermite span $\mathrm{span}(h_0, \dots, h_{N-1})$.
* Optimal-transport decay matching (`\label{thm:adapt_to_decay}`, `\label{cor:adapt_to_decay}`):
  for continuous $f \in L^2(\mathbb{R})$ (including functions with exponential or algebraic decay,
  such as $f_1(x) = \sin(x + 6/5) / (1 + x^2)^4$ from `\label{eq:target_function}`), the monotone
  transport diffeomorphism $g = K^{-1} \circ P$ yields a pullback $W_{g^{-1}} f$ with Gaussian
  decay along $\mathbb{R}$, implying spectral convergence whenever $W_{g^{-1}} f \in D(A^l)$ for
  all $l \in \mathbb{N}$ and geometric convergence ($\kappa = 1$) whenever $W_{g^{-1}} f$ extends
  to an entire function satisfying `HasEntireHermiteGrowth`.
* Riesz equivalence principle (`\label{thm:transfer_Riesz}`, Appendix A.1) and dual Riesz
  projection estimate (`\label{app:error_comp}`, Remark), together with a counterexample showing
  the necessity of the prefactor $K k^{-1/2}$ in the dual Riesz error bound.

## Main declarations

* `weightedHermiteProjCLM`, `weightedHermiteProjCLM_idem`, `inner_weightedHermiteBasis_eq`,
  `weightedCompLIE_symm_weightedHermiteProjCLM`, `norm_sub_weightedHermiteProjCLM_eq`:
  adaptive orthonormal Hermite projection $P_{N,W}$ on $L^2(\Omega)$ and equivalence principle.
* `weightedHermiteBasisUniv`, `weightedHermiteProjCLMUniv`,
  `norm_sub_weightedHermiteProjCLMUniv_eq`,
  `norm_sub_weightedHermiteProjCLMUniv_le_annihilation`,
  `exists_weightedHermiteProjCLMUniv_error_bound_of_hasEntireHermiteGrowth`:
  whole-line equivalence principle in terms of $W_{g^{-1}}$ and transferred algebraic/exponential
  error bounds.
* `monotoneTransportDiffeomorph`, `exists_openC1Diffeomorph_hasGaussianDecay_pullback`,
  `exists_openC1Diffeomorph_hasGaussianDecay_of_hasExponentialDecay`,
  `exists_openC1Diffeomorph_spectral_and_geometric_convergence`,
  `hasAlgebraicDecay_algebraicTarget`, `memLp_algebraicTarget`,
  `hasGaussianDecay_pullback_algebraicTarget`:
  optimal-transport decay matching, spectral/geometric convergence, and algebraic benchmark.
* `rieszHermiteProjCLM`, `norm_sub_rieszHermiteProjCLM_le`,
  `norm_sub_rieszHermiteProjCLM_signed_le`, `norm_sub_rieszHermiteProjCLMUniv_le`,
  `dualRieszHermiteProjCLM`, `norm_sub_dualRieszHermiteProjCLM_le`,
  `not_norm_sub_dualRieszHermiteProjCLM_le_one`:
  Riesz-basis equivalence principle, dual Riesz projection bound, and sharpness counterexample.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_16975

open Filter MeasureTheory Set Topology InnerProductSpace
open scoped Real ENNReal NNReal SchwartzMap

/-! ### 1. Equivalence Principle for Adaptive Orthonormal Bases (`\label{thm:transfer}`) -/

section OrthonormalTransfer

/-- Orthogonal projection `P_{N,W}` onto `span {W_g h_0, …, W_g h_{N-1}}` in `L²(Ω)`. -/
def weightedHermiteProjCLM {Ω : Set ℝ} (g : OpenC1Diffeomorph Ω) (N : ℕ) :
    Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Lp ℝ 2 (volume.restrict Ω) :=
  ∑ n ∈ Finset.range N,
    ((innerSL ℝ).flip (weightedHermiteBasis g n)).smulRight (weightedHermiteBasis g n)

/-- Definitional equation for `weightedHermiteProjCLM`. -/
theorem weightedHermiteProjCLM_def {Ω : Set ℝ} (g : OpenC1Diffeomorph Ω) (N : ℕ) :
    weightedHermiteProjCLM g N = ∑ n ∈ Finset.range N,
      ((innerSL ℝ).flip (weightedHermiteBasis g n)).smulRight (weightedHermiteBasis g n) := by rfl

@[simp, grind =] theorem weightedHermiteProjCLM_apply {Ω : Set ℝ} (g : OpenC1Diffeomorph Ω)
    (N : ℕ) (f : Lp ℝ 2 (volume.restrict Ω)) :
    weightedHermiteProjCLM g N f = ∑ n ∈ Finset.range N,
      ⟪f, weightedHermiteBasis g n⟫_ℝ • weightedHermiteBasis g n := by
  simp only [weightedHermiteProjCLM_def, sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.flip_apply, innerSL_apply_apply]

@[simp] theorem weightedHermiteProjCLM_zero {Ω : Set ℝ} (g : OpenC1Diffeomorph Ω) :
    weightedHermiteProjCLM g 0 = 0 := by simp [weightedHermiteProjCLM_def]

private lemma inner_weightedHermiteBasis_eq_ite {Ω : Set ℝ} (g : OpenC1Diffeomorph Ω) (m n : ℕ) :
    ⟪weightedHermiteBasis g m, weightedHermiteBasis g n⟫_ℝ = if m = n then 1 else 0 :=
  orthonormal_iff_ite.mp (orthonormal_weightedHermiteBasis g) m n

theorem inner_weightedHermiteProjCLM_weightedHermiteBasis {Ω : Set ℝ}
    (g : OpenC1Diffeomorph Ω) (N m : ℕ) (f : Lp ℝ 2 (volume.restrict Ω)) :
    ⟪weightedHermiteProjCLM g N f, weightedHermiteBasis g m⟫_ℝ =
      if m < N then ⟪f, weightedHermiteBasis g m⟫_ℝ else 0 := by
  rw [weightedHermiteProjCLM_apply, sum_inner]
  simp_rw [real_inner_smul_left, inner_weightedHermiteBasis_eq_ite]
  by_cases hm : m < N
  · rw [ite_eq_left hm, Finset.sum_eq_single m]
    · simp
    · intro n _ hnm; simp [hnm]
    · intro hm'; exact False.elim (hm' (Finset.mem_range.mpr hm))
  · rw [ite_eq_right hm]; exact Finset.sum_eq_zero fun n hn ↦ by
      have hnm : n ≠ m := fun h ↦ hm (h ▸ Finset.mem_range.mp hn); simp [hnm]

/-- Idempotence of the adaptive orthonormal Hermite projection `P_{N,W}`. -/
theorem weightedHermiteProjCLM_idem {Ω : Set ℝ} (g : OpenC1Diffeomorph Ω) (N : ℕ)
    (f : Lp ℝ 2 (volume.restrict Ω)) :
    weightedHermiteProjCLM g N (weightedHermiteProjCLM g N f) = weightedHermiteProjCLM g N f := by
  conv_lhs => rw [weightedHermiteProjCLM_apply]
  conv_rhs => rw [weightedHermiteProjCLM_apply]
  exact Finset.sum_congr rfl fun n hn ↦ by
    rw [inner_weightedHermiteProjCLM_weightedHermiteBasis,
      ite_eq_left (Finset.mem_range.mp hn)]

/-- Strong `L²(Ω)` convergence `P_{N,W} f → f` as `N → ∞`. -/
theorem tendsto_weightedHermiteProjCLM {Ω : Set ℝ} (g : OpenC1Diffeomorph Ω)
    (f : Lp ℝ 2 (volume.restrict Ω)) :
    Tendsto (fun N ↦ weightedHermiteProjCLM g N f) atTop (𝓝 f) := by
  refine (hasSum_weightedHermiteBasis_expansion g f).tendsto_sum_nat.congr fun N ↦ ?_
  rw [weightedHermiteProjCLM_apply]

/-- Adaptive expansion coefficients coincide with standard Hermite coefficients of the unitary
pullback: `⟪f, W_g h_n⟫_{L²(Ω)} = ⟪W_g⁻¹ f, h_n⟫_{L²(ℝ)}`. -/
theorem inner_weightedHermiteBasis_eq {Ω : Set ℝ} (g : OpenC1Diffeomorph Ω)
    (f : Lp ℝ 2 (volume.restrict Ω)) (n : ℕ) :
    ⟪f, weightedHermiteBasis g n⟫_ℝ =
      ⟪(weightedCompLIE g).symm f, TauCeti.hermiteFunctionLp ℝ n⟫_ℝ := by
  rw [weightedHermiteBasis_apply, ← (weightedCompLIE g).inner_map_map
    ((weightedCompLIE g).symm f) (TauCeti.hermiteFunctionLp ℝ n),
    (weightedCompLIE g).apply_symm_apply]

/-- Intertwining identity `W_g⁻¹ (P_{N,W} f) = P_N (W_g⁻¹ f)`. -/
theorem weightedCompLIE_symm_weightedHermiteProjCLM {Ω : Set ℝ} (g : OpenC1Diffeomorph Ω)
    (N : ℕ) (f : Lp ℝ 2 (volume.restrict Ω)) :
    (weightedCompLIE g).symm (weightedHermiteProjCLM g N f) =
      hermiteProjCLM N ((weightedCompLIE g).symm f) := by
  rw [weightedHermiteProjCLM_apply, hermiteProjCLM_apply, map_sum]
  exact Finset.sum_congr rfl fun n _ ↦ by
    rw [map_smul, inner_weightedHermiteBasis_eq, weightedHermiteBasis_apply,
      LinearIsometryEquiv.symm_apply_apply]

/-- **Equivalence principle for orthonormal bases (`\label{thm:transfer}`)**:
`‖f - P_{N,W} f‖_{L²(Ω)} = ‖W_g⁻¹ f - P_N (W_g⁻¹ f)‖_{L²(ℝ)}`. -/
theorem norm_sub_weightedHermiteProjCLM_eq {Ω : Set ℝ} (g : OpenC1Diffeomorph Ω)
    (N : ℕ) (f : Lp ℝ 2 (volume.restrict Ω)) :
    ‖f - weightedHermiteProjCLM g N f‖ =
      ‖(weightedCompLIE g).symm f - hermiteProjCLM N ((weightedCompLIE g).symm f)‖ := by
  calc ‖f - weightedHermiteProjCLM g N f‖
      = ‖(weightedCompLIE g).symm (f - weightedHermiteProjCLM g N f)‖ :=
          ((weightedCompLIE g).symm.norm_map _).symm
    _ = ‖(weightedCompLIE g).symm f -
          (weightedCompLIE g).symm (weightedHermiteProjCLM g N f)‖ := by rw [map_sub]
    _ = ‖(weightedCompLIE g).symm f - hermiteProjCLM N ((weightedCompLIE g).symm f)‖ := by
          rw [weightedCompLIE_symm_weightedHermiteProjCLM]

/-- Adaptive orthonormal Hermite `HilbertBasis` of `L²(ℝ)` induced by a global `C¹`
diffeomorphism `g : OpenC1Diffeomorph Set.univ`. -/
def weightedHermiteBasisUniv (g : OpenC1Diffeomorph Set.univ) :
    HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)) :=
  (TauCeti.hermiteHilbertBasis ℝ).mapₗᵢ (weightedCompLIEUniv g)

@[simp, grind =] theorem weightedHermiteBasisUniv_apply (g : OpenC1Diffeomorph Set.univ) (n : ℕ) :
    weightedHermiteBasisUniv g n = weightedCompLIEUniv g (TauCeti.hermiteFunctionLp ℝ n) := by
  rw [weightedHermiteBasisUniv, HilbertBasis.mapₗᵢ_apply, TauCeti.coe_hermiteHilbertBasis]

/-- Orthogonal projection `P_{N,W}` onto `span {W_g h_0, …, W_g h_{N-1}}` in `L²(ℝ)`. -/
def weightedHermiteProjCLMUniv (g : OpenC1Diffeomorph Set.univ) (N : ℕ) :
    Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  ∑ n ∈ Finset.range N,
    ((innerSL ℝ).flip (weightedHermiteBasisUniv g n)).smulRight (weightedHermiteBasisUniv g n)

@[simp, grind =] theorem weightedHermiteProjCLMUniv_apply (g : OpenC1Diffeomorph Set.univ)
    (N : ℕ) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    weightedHermiteProjCLMUniv g N f = ∑ n ∈ Finset.range N,
      ⟪f, weightedHermiteBasisUniv g n⟫_ℝ • weightedHermiteBasisUniv g n := by
  simp only [weightedHermiteProjCLMUniv, sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.flip_apply, innerSL_apply_apply]

/-- Whole-line adaptive expansion coefficient identity in terms of `W_{g⁻¹}`:
`⟪f, W_g h_n⟫_{L²(ℝ)} = ⟪W_{g⁻¹} f, h_n⟫_{L²(ℝ)}`. -/
theorem inner_weightedHermiteBasisUniv_eq (g : OpenC1Diffeomorph Set.univ)
    (f : Lp ℝ 2 (volume : Measure ℝ)) (n : ℕ) :
    ⟪f, weightedHermiteBasisUniv g n⟫_ℝ =
      ⟪weightedCompLIEUniv g.symm f, TauCeti.hermiteFunctionLp ℝ n⟫_ℝ := by
  rw [weightedHermiteBasisUniv_apply, ← weightedCompLIEUniv_symm_eq g,
    ← (weightedCompLIEUniv g).inner_map_map ((weightedCompLIEUniv g).symm f)
      (TauCeti.hermiteFunctionLp ℝ n),
    (weightedCompLIEUniv g).apply_symm_apply]

/-- Whole-line intertwining identity `W_{g⁻¹} (P_{N,W} f) = P_N (W_{g⁻¹} f)`. -/
theorem weightedCompLIEUniv_symm_weightedHermiteProjCLMUniv (g : OpenC1Diffeomorph Set.univ)
    (N : ℕ) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    weightedCompLIEUniv g.symm (weightedHermiteProjCLMUniv g N f) =
      hermiteProjCLM N (weightedCompLIEUniv g.symm f) := by
  rw [weightedHermiteProjCLMUniv_apply, hermiteProjCLM_apply, map_sum]
  exact Finset.sum_congr rfl fun n _ ↦ by
    rw [map_smul, inner_weightedHermiteBasisUniv_eq, weightedHermiteBasisUniv_apply,
      ← weightedCompLIEUniv_symm_eq g, LinearIsometryEquiv.symm_apply_apply,
      weightedCompLIEUniv_symm_eq g]

/-- **Whole-line equivalence principle (`\label{thm:transfer}` on `ℝ`)**:
`‖f - P_{N,W} f‖_{L²(ℝ)} = ‖W_{g⁻¹} f - P_N (W_{g⁻¹} f)‖_{L²(ℝ)}`. -/
theorem norm_sub_weightedHermiteProjCLMUniv_eq (g : OpenC1Diffeomorph Set.univ)
    (N : ℕ) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖f - weightedHermiteProjCLMUniv g N f‖ =
      ‖weightedCompLIEUniv g.symm f - hermiteProjCLM N (weightedCompLIEUniv g.symm f)‖ := by
  calc ‖f - weightedHermiteProjCLMUniv g N f‖
      = ‖(weightedCompLIEUniv g).symm (f - weightedHermiteProjCLMUniv g N f)‖ :=
          ((weightedCompLIEUniv g).symm.norm_map _).symm
    _ = ‖weightedCompLIEUniv g.symm (f - weightedHermiteProjCLMUniv g N f)‖ := by
          rw [weightedCompLIEUniv_symm_eq]
    _ = ‖weightedCompLIEUniv g.symm f -
          weightedCompLIEUniv g.symm (weightedHermiteProjCLMUniv g N f)‖ := by rw [map_sub]
    _ = ‖weightedCompLIEUniv g.symm f - hermiteProjCLM N (weightedCompLIEUniv g.symm f)‖ := by
          rw [weightedCompLIEUniv_symm_weightedHermiteProjCLMUniv]

/-- Transferred algebraic ladder error bound: for `1 ≤ l ≤ N` and `W_{g⁻¹} f ∈ D(A^l)`,
`‖f - P_{N,W} f‖_{L²(ℝ)} ≤ (√(N.descFactorial l))⁻¹ * ‖A^l (W_{g⁻¹} f)‖_{L²(ℝ)}`. -/
theorem norm_sub_weightedHermiteProjCLMUniv_le_annihilation (g : OpenC1Diffeomorph Set.univ)
    {l N : ℕ} (hl : 1 ≤ l) (hlN : l ≤ N) (f : Lp ℝ 2 (volume : Measure ℝ))
    (hfA : weightedCompLIEUniv g.symm f ∈ (hermiteAnnihilationIter l).domain) :
    ‖f - weightedHermiteProjCLMUniv g N f‖ ≤
      (Real.sqrt (Nat.descFactorial N l : ℝ))⁻¹ *
        ‖hermiteAnnihilationIter l ⟨weightedCompLIEUniv g.symm f, hfA⟩‖ := by
  rw [norm_sub_weightedHermiteProjCLMUniv_eq]
  exact norm_sub_hermiteProjCLM_le hl hlN (weightedCompLIEUniv g.symm f) hfA

/-- Transferred exponential error bound: if `W_{g⁻¹} f` agrees a.e. with a real function `u`
extending to an entire function `U : ℂ → ℂ` satisfying `HasEntireHermiteGrowth U c α β γ`, then
`‖f - P_{N,W} f‖_{L²(ℝ)} ≤ c'' * exp(-ν' * N ^ hermiteEntireExponent γ)`. -/
theorem exists_weightedHermiteProjCLMUniv_error_bound_of_hasEntireHermiteGrowth
    (g : OpenC1Diffeomorph Set.univ) (f : Lp ℝ 2 (volume : Measure ℝ))
    {U : ℂ → ℂ} {u : ℝ → ℝ} {c α β γ : ℝ} (hc : 0 < c) (hα : 0 < α) (hβ : 0 < β) (hγ : 1 ≤ γ)
    (hU : HasEntireHermiteGrowth U c α β γ) (hu_real : ∀ x : ℝ, U x = u x)
    (hu_eq : ⇑(weightedCompLIEUniv g.symm f) =ᵐ[volume] u) :
    ∃ c'' > 0, ∃ ν' > 0, ∀ N : ℕ, ‖f - weightedHermiteProjCLMUniv g N f‖ ≤
      c'' * Real.exp (-ν' * (N : ℝ) ^ hermiteEntireExponent γ) := by
  have hu_mem : MemLp u 2 (volume : Measure ℝ) :=
    memLp_of_hasEntireHermiteGrowth hc hα hβ hγ hU hu_real
  have hlp : weightedCompLIEUniv g.symm f = hu_mem.toLp u :=
    Lp.ext (hu_eq.trans hu_mem.coeFn_toLp.symm)
  obtain ⟨c'', hc'', ν', hν', hbound⟩ :=
    exists_hermiteProj_error_bound_of_hasEntireHermiteGrowth hc hα hβ hγ hU hu_real hu_mem
  refine ⟨c'', hc'', ν', hν', fun N ↦ ?_⟩
  rw [norm_sub_weightedHermiteProjCLMUniv_eq, hlp]
  exact hbound N

end OrthonormalTransfer

/-!
### 2. Optimal-Transport Decay Matching (`\label{thm:adapt_to_decay}`, `\label{cor:adapt_to_decay}`)
-/

section DecayMatching

private lemma quasiMeasurePreserving_of_c1Diffeomorph_univ (h : ℝ → ℝ)
    (hdiff : Differentiable ℝ h) (hinj : Function.Injective h)
    (hderiv_ne : ∀ x : ℝ, deriv h x ≠ 0) : QuasiMeasurePreserving h volume volume := by
  refine ⟨hdiff.continuous.measurable.aemeasurable, ?_⟩
  refine Measure.AbsolutelyContinuous.mk fun s hs hvol0 ↦ ?_
  have ht : MeasurableSet (h ⁻¹' s) := hs.preimage hdiff.continuous.measurable
  have himg0 : volume (h '' (h ⁻¹' s)) = 0 :=
    measure_mono_null (Set.image_preimage_subset h s) hvol0
  have hlint0 : ∫⁻ x in h ⁻¹' s, ENNReal.ofReal |deriv h x| = 0 := by
    have hcov := lintegral_image_eq_lintegral_abs_deriv_mul ht
      (fun x _ ↦ (hdiff x).hasDerivAt.hasDerivWithinAt) hinj.injOn 1
    simpa [himg0] using hcov.symm
  have hae0 : ∀ᵐ x ∂volume.restrict (h ⁻¹' s), ENNReal.ofReal |deriv h x| = 0 :=
    (lintegral_eq_zero_iff (by fun_prop)).mp hlint0
  rw [Measure.map_apply hdiff.continuous.measurable hs]
  rw [ae_restrict_iff' ht, ae_iff] at hae0
  convert hae0 using 2
  ext x; simp [hderiv_ne x]

/-- Global `C¹` diffeomorphism `g = K⁻¹ ∘ P : ℝ → ℝ` bundled as `OpenC1Diffeomorph Set.univ`
for any continuous `f : ℝ → ℝ` with `f^2` integrable on `ℝ`. -/
def monotoneTransportDiffeomorph {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_sq : Integrable (fun x ↦ f x ^ 2) volume) : OpenC1Diffeomorph Set.univ :=
  have hp_cont := continuous_regularizedDensity hf_cont
  have hp_pos := regularizedDensity_pos hf_sq
  have hp_int := integrable_regularizedDensity hf_sq
  have hp_one := integral_regularizedDensity hf_sq
  OpenC1Diffeomorph.ofGlobal
    (monotoneTransportMap (regularizedDensity f))
    (monotoneTransportInv (regularizedDensity f))
    (monotoneTransportInv_monotoneTransportMap hp_cont hp_pos hp_int hp_one)
    (monotoneTransportMap_monotoneTransportInv hp_cont hp_pos hp_int hp_one)
    (contDiff_one_monotoneTransportMap hp_cont hp_pos hp_int hp_one)
    (contDiff_one_monotoneTransportInv hp_cont hp_pos hp_int hp_one)

@[simp, grind =] theorem monotoneTransportDiffeomorph_toFun {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_sq : Integrable (fun x ↦ f x ^ 2) volume) :
    (monotoneTransportDiffeomorph hf_cont hf_sq).toFun =
      monotoneTransportMap (regularizedDensity f) := by
  rw [monotoneTransportDiffeomorph, OpenC1Diffeomorph.ofGlobal_toFun]

@[simp, grind =] theorem monotoneTransportDiffeomorph_invFun {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_sq : Integrable (fun x ↦ f x ^ 2) volume) :
    (monotoneTransportDiffeomorph hf_cont hf_sq).invFun =
      monotoneTransportInv (regularizedDensity f) := by
  rw [monotoneTransportDiffeomorph, OpenC1Diffeomorph.ofGlobal_invFun]

/-- Pointwise a.e. formula for the unitary pullback `W_{g⁻¹} f` under
`g = monotoneTransportDiffeomorph hf_cont hf.integrable_sq`. -/
theorem coeFn_weightedCompLIEUniv_symm_monotoneTransportDiffeomorph {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf : MemLp f 2 (volume : Measure ℝ)) :
    ⇑(weightedCompLIEUniv (monotoneTransportDiffeomorph hf_cont hf.integrable_sq).symm
        (hf.toLp f)) =ᵐ[volume]
      fun y : ℝ ↦ f (monotoneTransportInv (regularizedDensity f) y) *
        Real.sqrt |deriv (monotoneTransportInv (regularizedDensity f)) y| := by
  let g := monotoneTransportDiffeomorph hf_cont hf.integrable_sq
  have hqmp : QuasiMeasurePreserving g.invFun volume volume :=
    quasiMeasurePreserving_of_c1Diffeomorph_univ g.invFun g.differentiable_invFun
      (Set.injOn_univ.mp (by rw [← OpenC1Diffeomorph.symm_toFun]; exact g.symm.injOn))
      (fun y ↦ by
        rw [← OpenC1Diffeomorph.symm_toFun]
        exact g.symm.deriv_toFun_ne_zero (mem_univ y))
  filter_upwards [coeFn_weightedCompLIEUniv g.symm (hf.toLp f),
    hqmp.ae_eq_comp hf.coeFn_toLp] with y h1 h2
  rw [h1]
  simp only [OpenC1Diffeomorph.symm_toFun]
  change (⇑(hf.toLp f) ∘ g.invFun) y * Real.sqrt |deriv g.invFun y| = _
  rw [h2]
  simp only [Function.comp_apply, g, monotoneTransportDiffeomorph_invFun]

/-- **Decay matching by optimal transport (`\label{thm:adapt_to_decay}`)**:
For any continuous `f : ℝ → ℝ` in `L²(ℝ)`, there exists a global `C¹` diffeomorphism
`g : OpenC1Diffeomorph Set.univ` (which is `C^∞` whenever `f` is `C^∞`) such that the weighted
pullback `y ↦ f(g⁻¹(y)) √|(g⁻¹)'(y)|` has Gaussian decay along `ℝ` and agrees a.e. with
`W_{g⁻¹} f`. -/
theorem exists_openC1Diffeomorph_hasGaussianDecay_pullback {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf : MemLp f 2 (volume : Measure ℝ)) :
    ∃ g : OpenC1Diffeomorph Set.univ,
      (ContDiff ℝ (⊤ : ℕ∞) f → ContDiff ℝ (⊤ : ℕ∞) g.toFun ∧ ContDiff ℝ (⊤ : ℕ∞) g.invFun) ∧
      HasGaussianDecay (fun y : ℝ ↦ f (g.invFun y) * Real.sqrt |deriv g.invFun y|) ∧
      ⇑(weightedCompLIEUniv g.symm (hf.toLp f)) =ᵐ[volume]
        fun y : ℝ ↦ f (g.invFun y) * Real.sqrt |deriv g.invFun y| := by
  refine ⟨monotoneTransportDiffeomorph hf_cont hf.integrable_sq, fun hf_smooth ↦ ?_, ?_, ?_⟩
  · simp only [monotoneTransportDiffeomorph_toFun, monotoneTransportDiffeomorph_invFun]
    have hp_pos := regularizedDensity_pos hf.integrable_sq
    have hp_int := integrable_regularizedDensity hf.integrable_sq
    have hp_one := integral_regularizedDensity hf.integrable_sq
    exact ⟨contDiff_top_monotoneTransportMap (contDiff_regularizedDensity hf_smooth)
        hp_pos hp_int hp_one,
      contDiff_top_monotoneTransportInv (contDiff_regularizedDensity hf_smooth)
        hp_pos hp_int hp_one⟩
  · simp only [monotoneTransportDiffeomorph_invFun]
    exact hasGaussianDecay_pullback_regularizedDensity hf_cont hf.integrable_sq
  · simp only [monotoneTransportDiffeomorph_invFun]
    exact coeFn_weightedCompLIEUniv_symm_monotoneTransportDiffeomorph hf_cont hf

private lemma memLp_of_hasExponentialDecay {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_exp : HasExponentialDecay f) : MemLp f 2 (volume : Measure ℝ) := by
  obtain ⟨γ, hγ, c, hc, α, hα, hbound⟩ := (hasExponentialDecay_iff f).mp hf_exp
  obtain ⟨B, hB_pos, hB⟩ := rpow_mul_exp_neg_le_const 1 zero_le_one α γ hα hγ
  let C : ℝ := c * (2 + 2 * B)
  refine (memLp_two_iff_integrable_sq_norm hf_cont.aestronglyMeasurable).mpr ?_
  refine (integrable_inv_one_add_sq.const_mul (C ^ 2)).mono'
    (hf_cont.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
  have h1 : (1 + |x|) * Real.exp (-α * |x| ^ γ) ≤ 2 + 2 * B := by
    rcases le_total |x| 1 with hx | hx
    · have hexp1 : Real.exp (-α * |x| ^ γ) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [Real.rpow_nonneg (abs_nonneg x) γ])
      nlinarith [abs_nonneg x]
    · have hBx := hB |x| hx
      rw [Real.rpow_one] at hBx
      nlinarith
  have hfx : |f x| ≤ C / (1 + |x|) := by
    rw [le_div_iff₀ (by linarith [abs_nonneg x])]
    calc |f x| * (1 + |x|) ≤ (c * Real.exp (-α * |x| ^ γ)) * (1 + |x|) :=
          mul_le_mul_of_nonneg_right (hbound x) (by linarith [abs_nonneg x])
      _ = c * ((1 + |x|) * Real.exp (-α * |x| ^ γ)) := by ring
      _ ≤ C := mul_le_mul_of_nonneg_left h1 hc.le
  calc |f x| ^ 2 ≤ (C / (1 + |x|)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hfx 2
    _ = C ^ 2 / (1 + |x|) ^ 2 := by rw [div_pow]
    _ ≤ C ^ 2 / (1 + x ^ 2) :=
        div_le_div_of_nonneg_left (sq_nonneg C) (by positivity)
          (by nlinarith [sq_abs x, abs_nonneg x])
    _ = C ^ 2 * (1 + x ^ 2)⁻¹ := div_eq_mul_inv _ _

/-- Specialization of `exists_openC1Diffeomorph_hasGaussianDecay_pullback` to continuous functions
exhibiting exponential decay along `ℝ` (`HasExponentialDecay f`). -/
theorem exists_openC1Diffeomorph_hasGaussianDecay_of_hasExponentialDecay {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_exp : HasExponentialDecay f) :
    ∃ g : OpenC1Diffeomorph Set.univ,
      HasGaussianDecay (fun y : ℝ ↦ f (g.invFun y) * Real.sqrt |deriv g.invFun y|) := by
  obtain ⟨g, _, hgauss, _⟩ :=
    exists_openC1Diffeomorph_hasGaussianDecay_pullback hf_cont
      (memLp_of_hasExponentialDecay hf_cont hf_exp)
  exact ⟨g, hgauss⟩

/-- **Spectral and geometric convergence via decay matching (`\label{cor:adapt_to_decay}`)**:
For any smooth function `f : ℝ → ℝ` in `L²(ℝ)`, the monotone transport diffeomorphism `g` is
`C^∞`, its pullback `u = W_{g⁻¹} f` has Gaussian decay along `ℝ`, and:
1. If `W_{g⁻¹} f ∈ D(A^l)` for all `l : ℕ` (in particular, when `u` is Schwartz), then
   `‖f - P_{N,W} f‖_{L²(ℝ)} ≤ (√(N.descFactorial l))⁻¹ * ‖A^l (W_{g⁻¹} f)‖_{L²(ℝ)}` for all
   `1 ≤ l ≤ N` (spectral convergence);
2. If in addition `u` extends to an entire function `U : ℂ → ℂ` satisfying
   `HasEntireHermiteGrowth U c α β 2` (`c, α, β > 0`), then there exist `c'' > 0` and `ν' > 0`
   such that `‖f - P_{N,W} f‖_{L²(ℝ)} ≤ c'' * exp(-ν' * N)` for all `N : ℕ` (geometric
   convergence). -/
theorem exists_openC1Diffeomorph_spectral_and_geometric_convergence {f : ℝ → ℝ}
    (hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f) (hf : MemLp f 2 (volume : Measure ℝ)) :
    ∃ g : OpenC1Diffeomorph Set.univ,
      ContDiff ℝ (⊤ : ℕ∞) g.toFun ∧ ContDiff ℝ (⊤ : ℕ∞) g.invFun ∧
      HasGaussianDecay (fun y : ℝ ↦ f (g.invFun y) * Real.sqrt |deriv g.invFun y|) ∧
      ((∀ l : ℕ, weightedCompLIEUniv g.symm (hf.toLp f) ∈ (hermiteAnnihilationIter l).domain) →
        ∀ ⦃l N : ℕ⦄, 1 ≤ l → l ≤ N →
          ∀ hfA : weightedCompLIEUniv g.symm (hf.toLp f) ∈ (hermiteAnnihilationIter l).domain,
            ‖hf.toLp f - weightedHermiteProjCLMUniv g N (hf.toLp f)‖ ≤
              (Real.sqrt (Nat.descFactorial N l : ℝ))⁻¹ *
                ‖hermiteAnnihilationIter l ⟨weightedCompLIEUniv g.symm (hf.toLp f), hfA⟩‖) ∧
      (∀ {U : ℂ → ℂ} {c α β : ℝ}, 0 < c → 0 < α → 0 < β →
        HasEntireHermiteGrowth U c α β 2 →
        (∀ y : ℝ, U y = f (g.invFun y) * Real.sqrt |deriv g.invFun y|) →
        ∃ c'' > 0, ∃ ν' > 0, ∀ N : ℕ,
          ‖hf.toLp f - weightedHermiteProjCLMUniv g N (hf.toLp f)‖ ≤
            c'' * Real.exp (-ν' * (N : ℝ))) := by
  obtain ⟨g, hsmooth, hgauss, hae⟩ :=
    exists_openC1Diffeomorph_hasGaussianDecay_pullback hf_smooth.continuous hf
  obtain ⟨hg_to, hg_inv⟩ := hsmooth hf_smooth
  refine ⟨g, hg_to, hg_inv, hgauss, ?_, ?_⟩
  · intro _ l N hl hlN hfA
    exact norm_sub_weightedHermiteProjCLMUniv_le_annihilation g hl hlN (hf.toLp f) hfA
  · intro U c α β hc hα hβ hU hU_real
    obtain ⟨c'', hc'', ν', hν', hbound⟩ :=
      exists_weightedHermiteProjCLMUniv_error_bound_of_hasEntireHermiteGrowth
        g (hf.toLp f) hc hα hβ one_le_two hU (fun x ↦ by push_cast; exact hU_real x) hae
    exact ⟨c'', hc'', ν', hν', fun N ↦ by
      simpa only [hermiteEntireExponent_two, Real.rpow_one] using hbound N⟩

/-! #### Algebraic benchmark `f₁(x) = sin(x + 6/5) / (1 + x^2)^4` (`\label{eq:target_function}`) -/

/-- The algebraic benchmark target function `x ↦ Real.sin (x + 6 / 5) / (1 + x ^ 2) ^ 4` from
`\label{eq:target_function}` has algebraic decay of order `8` along `ℝ`. -/
theorem hasAlgebraicDecay_algebraicTarget :
    HasAlgebraicDecay (fun x : ℝ ↦ Real.sin (x + 6 / 5) / (1 + x ^ 2) ^ 4) := by
  rw [hasAlgebraicDecay_def]
  refine ⟨16, by norm_num, 8, by norm_num, fun x ↦ ?_⟩
  rw [abs_div, abs_of_pos (by positivity : 0 < (1 + x ^ 2) ^ 4)]
  have h1 : (1 + |x|) ^ (8 : ℝ) ≤ 16 * (1 + x ^ 2) ^ 4 := by
    rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      show (8 : ℕ) = 2 * 4 by rfl, pow_mul, show (16 : ℝ) = 2 ^ 4 by norm_num, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 4
    calc (1 + |x|) ^ 2 ≤ (1 + |x|) ^ 2 + (1 - |x|) ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
      _ = 2 * (1 + x ^ 2) := by rw [← sq_abs x]; ring
  calc |Real.sin (x + 6 / 5)| / (1 + x ^ 2) ^ 4
      ≤ 1 / (1 + x ^ 2) ^ 4 :=
        div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
    _ ≤ 16 / (1 + |x|) ^ (8 : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        exact h1

/-- `L²(ℝ)` membership for `x ↦ Real.sin (x + 6 / 5) / (1 + x ^ 2) ^ 4`. -/
theorem memLp_algebraicTarget :
    MemLp (fun x : ℝ ↦ Real.sin (x + 6 / 5) / (1 + x ^ 2) ^ 4) 2 (volume : Measure ℝ) := by
  have hcont : Continuous (fun x : ℝ ↦ Real.sin (x + 6 / 5) / (1 + x ^ 2) ^ 4) := by
    refine (Real.continuous_sin.comp (continuous_id.add continuous_const)).div ?_
      fun x ↦ (by positivity : (1 + x ^ 2) ^ 4 ≠ 0)
    fun_prop
  refine (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr ?_
  refine integrable_inv_one_add_sq.mono' (hcont.norm.pow 2).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, abs_div,
    abs_of_pos (by positivity : 0 < (1 + x ^ 2) ^ 4), div_pow]
  have hbase : 1 ≤ 1 + x ^ 2 := by linarith [sq_nonneg x]
  have hpow : 1 + x ^ 2 ≤ ((1 + x ^ 2) ^ 4) ^ 2 := by
    calc 1 + x ^ 2 = (1 + x ^ 2) ^ 1 := (pow_one _).symm
      _ ≤ (1 + x ^ 2) ^ 8 := pow_le_pow_right₀ hbase (by norm_num)
      _ = ((1 + x ^ 2) ^ 4) ^ 2 := by ring
  rw [div_le_iff₀ (by positivity)]
  calc |Real.sin (x + 6 / 5)| ^ 2 ≤ 1 ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_one _) 2
    _ = (1 + x ^ 2)⁻¹ * (1 + x ^ 2) := by
        rw [one_pow, inv_mul_cancel₀ (by positivity)]
    _ ≤ (1 + x ^ 2)⁻¹ * ((1 + x ^ 2) ^ 4) ^ 2 :=
        mul_le_mul_of_nonneg_left hpow (by positivity)

/-- Smoothness (`ContDiff ℝ (⊤ : ℕ∞)`) of `x ↦ Real.sin (x + 6 / 5) / (1 + x ^ 2) ^ 4`. -/
theorem contDiff_algebraicTarget :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ Real.sin (x + 6 / 5) / (1 + x ^ 2) ^ 4) := by
  refine ContDiff.div (Real.contDiff_sin.comp (contDiff_id.add contDiff_const)) ?_
    fun x ↦ (by positivity : (1 + x ^ 2) ^ 4 ≠ 0)
  fun_prop

/-- Non-vacuity instantiation of optimal-transport decay matching on the algebraic benchmark
`f₁(x) = Real.sin (x + 6 / 5) / (1 + x ^ 2) ^ 4`: its transport pullback has Gaussian decay. -/
theorem hasGaussianDecay_pullback_algebraicTarget :
    let f₁ : ℝ → ℝ := fun x ↦ Real.sin (x + 6 / 5) / (1 + x ^ 2) ^ 4
    let g := monotoneTransportDiffeomorph contDiff_algebraicTarget.continuous
      memLp_algebraicTarget.integrable_sq
    ContDiff ℝ (⊤ : ℕ∞) g.toFun ∧ ContDiff ℝ (⊤ : ℕ∞) g.invFun ∧
      HasGaussianDecay (fun y : ℝ ↦ f₁ (g.invFun y) * Real.sqrt |deriv g.invFun y|) := by
  dsimp only
  simp only [monotoneTransportDiffeomorph_toFun, monotoneTransportDiffeomorph_invFun]
  have hp_pos := regularizedDensity_pos memLp_algebraicTarget.integrable_sq
  have hp_int := integrable_regularizedDensity memLp_algebraicTarget.integrable_sq
  have hp_one := integral_regularizedDensity memLp_algebraicTarget.integrable_sq
  exact ⟨contDiff_top_monotoneTransportMap (contDiff_regularizedDensity contDiff_algebraicTarget)
      hp_pos hp_int hp_one,
    contDiff_top_monotoneTransportInv (contDiff_regularizedDensity contDiff_algebraicTarget)
      hp_pos hp_int hp_one,
    hasGaussianDecay_pullback_regularizedDensity contDiff_algebraicTarget.continuous
      memLp_algebraicTarget.integrable_sq⟩

end DecayMatching

/-! ### 3. Equivalence Principle for Induced Riesz Bases (`\label{thm:transfer_Riesz}`) -/

section RieszTransfer

/-- Oblique Riesz projection `P_{N,C} f = ∑_{n < N} ⟪f, φ_n |g'|⟫_Ω • φ_n` in `L²(Ω)`. -/
def rieszHermiteProjCLM {Ω : Set ℝ} {g : ℝ → ℝ} {k K : ℝ}
    (hΩ : IsOpen Ω) (hg : DifferentiableOn ℝ g Ω) (hinj : Set.InjOn g Ω)
    (hk0 : 0 < k) (hk : ∀ᵐ x ∂volume.restrict Ω, k ≤ |deriv g x|)
    (hK : ∀ᵐ x ∂volume.restrict Ω, |deriv g x| ≤ K)
    (hmem : ∀ n, MemLp (inducedHermiteFun g n) 2 (volume.restrict Ω) :=
      memLp_inducedHermiteFun hΩ hg hinj hk0 hk)
    (hmemAbs : ∀ n, MemLp (inducedHermiteDualAbs g n) 2 (volume.restrict Ω) :=
      memLp_inducedHermiteDualAbs hmem hK) (N : ℕ) :
    Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Lp ℝ 2 (volume.restrict Ω) :=
  ∑ n ∈ Finset.range N,
    ((innerSL ℝ).flip (inducedHermiteDualAbsLp Ω g hmemAbs n)).smulRight
      (inducedHermiteLp Ω g hmem n)

@[simp, grind =] theorem rieszHermiteProjCLM_apply {Ω : Set ℝ} {g : ℝ → ℝ} {k K : ℝ}
    (hΩ : IsOpen Ω) (hg : DifferentiableOn ℝ g Ω) (hinj : Set.InjOn g Ω)
    (hk0 : 0 < k) (hk : ∀ᵐ x ∂volume.restrict Ω, k ≤ |deriv g x|)
    (hK : ∀ᵐ x ∂volume.restrict Ω, |deriv g x| ≤ K)
    (hmem : ∀ n, MemLp (inducedHermiteFun g n) 2 (volume.restrict Ω) :=
      memLp_inducedHermiteFun hΩ hg hinj hk0 hk)
    (hmemAbs : ∀ n, MemLp (inducedHermiteDualAbs g n) 2 (volume.restrict Ω) :=
      memLp_inducedHermiteDualAbs hmem hK)
    (N : ℕ) (f : Lp ℝ 2 (volume.restrict Ω)) :
    rieszHermiteProjCLM hΩ hg hinj hk0 hk hK hmem hmemAbs N f = ∑ n ∈ Finset.range N,
      ⟪f, inducedHermiteDualAbsLp Ω g hmemAbs n⟫_ℝ • inducedHermiteLp Ω g hmem n := by
  simp only [rieszHermiteProjCLM, sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.flip_apply, innerSL_apply_apply]

/-- Intertwining identity `C_g⁻¹ (P_{N,C} f) = P_N (C_g⁻¹ f)`. -/
theorem compLpCLE_symm_rieszHermiteProjCLM {Ω : Set ℝ} {g : ℝ → ℝ} {k K : ℝ}
    (hΩ : IsOpen Ω) (hg : DifferentiableOn ℝ g Ω) (hinj : Set.InjOn g Ω)
    (hk0 : 0 < k) (hk : ∀ᵐ x ∂volume.restrict Ω, k ≤ |deriv g x|)
    (hK : ∀ᵐ x ∂volume.restrict Ω, |deriv g x| ≤ K)
    (hfull : volume (Set.univ \ g '' Ω) = 0)
    (hmem : ∀ n, MemLp (inducedHermiteFun g n) 2 (volume.restrict Ω) :=
      memLp_inducedHermiteFun hΩ hg hinj hk0 hk)
    (hmemAbs : ∀ n, MemLp (inducedHermiteDualAbs g n) 2 (volume.restrict Ω) :=
      memLp_inducedHermiteDualAbs hmem hK)
    (N : ℕ) (f : Lp ℝ 2 (volume.restrict Ω)) :
    (compLpCLE hΩ hg hinj hk0 hk hK hfull).symm
        (rieszHermiteProjCLM hΩ hg hinj hk0 hk hK hmem hmemAbs N f) =
      hermiteProjCLM N ((compLpCLE hΩ hg hinj hk0 hk hK hfull).symm f) := by
  set e := compLpCLE hΩ hg hinj hk0 hk hK hfull
  rw [rieszHermiteProjCLM_apply, hermiteProjCLM_apply, map_sum]
  exact Finset.sum_congr rfl fun n _ ↦ by
    have he_map : e.symm (inducedHermiteLp Ω g hmem n) = TauCeti.hermiteFunctionLp ℝ n := by
      rw [← compLpCLM_hermiteFunctionLp hΩ hg hinj hk0 hk hmem n,
        ← coe_compLpCLE hΩ hg hinj hk0 hk hK hfull, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.symm_apply_apply]
    rw [map_smul, he_map,
      inner_inducedHermiteDualAbsLp_right hΩ hg hinj hk0 hk hK hfull hmemAbs f n]

/-- **Equivalence principle for Riesz bases (`\label{thm:transfer_Riesz}`)**:
`‖f - P_{N,C} f‖_{L²(Ω)} ≤ k ^ (-1 / 2) * ‖C_g⁻¹ f - P_N (C_g⁻¹ f)‖_{L²(ℝ)}`. -/
theorem norm_sub_rieszHermiteProjCLM_le {Ω : Set ℝ} {g : ℝ → ℝ} {k K : ℝ}
    (hΩ : IsOpen Ω) (hg : DifferentiableOn ℝ g Ω) (hinj : Set.InjOn g Ω)
    (hk0 : 0 < k) (hk : ∀ᵐ x ∂volume.restrict Ω, k ≤ |deriv g x|)
    (hK : ∀ᵐ x ∂volume.restrict Ω, |deriv g x| ≤ K)
    (hfull : volume (Set.univ \ g '' Ω) = 0)
    (hmem : ∀ n, MemLp (inducedHermiteFun g n) 2 (volume.restrict Ω) :=
      memLp_inducedHermiteFun hΩ hg hinj hk0 hk)
    (hmemAbs : ∀ n, MemLp (inducedHermiteDualAbs g n) 2 (volume.restrict Ω) :=
      memLp_inducedHermiteDualAbs hmem hK)
    (N : ℕ) (f : Lp ℝ 2 (volume.restrict Ω)) :
    ‖f - rieszHermiteProjCLM hΩ hg hinj hk0 hk hK hmem hmemAbs N f‖ ≤
      k ^ (-1 / 2 : ℝ) *
        ‖(compLpCLE hΩ hg hinj hk0 hk hK hfull).symm f -
          hermiteProjCLM N ((compLpCLE hΩ hg hinj hk0 hk hK hfull).symm f)‖ := by
  set e := compLpCLE hΩ hg hinj hk0 hk hK hfull
  have hdiff : f - rieszHermiteProjCLM hΩ hg hinj hk0 hk hK hmem hmemAbs N f =
      e (e.symm f - hermiteProjCLM N (e.symm f)) := by
    rw [map_sub, e.apply_symm_apply,
      ← compLpCLE_symm_rieszHermiteProjCLM hΩ hg hinj hk0 hk hK hfull hmem hmemAbs N f,
      e.apply_symm_apply]
  rw [hdiff]
  exact (e.toContinuousLinearMap.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right
      (by rw [coe_compLpCLE]; exact norm_compLpCLM_le hΩ hg hinj hk0 hk) (norm_nonneg _))

/-- Signed-derivative Riesz equivalence bound when `0 ≤ deriv g` a.e. on `Ω`. -/
theorem norm_sub_rieszHermiteProjCLM_signed_le {Ω : Set ℝ} {g : ℝ → ℝ} {k K : ℝ}
    (hΩ : IsOpen Ω) (hg : DifferentiableOn ℝ g Ω) (hinj : Set.InjOn g Ω)
    (hk0 : 0 < k) (hk : ∀ᵐ x ∂volume.restrict Ω, k ≤ |deriv g x|)
    (hK : ∀ᵐ x ∂volume.restrict Ω, |deriv g x| ≤ K)
    (hfull : volume (Set.univ \ g '' Ω) = 0)
    (hnn : ∀ᵐ x ∂volume.restrict Ω, 0 ≤ deriv g x)
    (hmem : ∀ n, MemLp (inducedHermiteFun g n) 2 (volume.restrict Ω) :=
      memLp_inducedHermiteFun hΩ hg hinj hk0 hk)
    (hmemSig : ∀ n, MemLp (inducedHermiteDualSigned g n) 2 (volume.restrict Ω) :=
      memLp_inducedHermiteDualSigned hmem hK)
    (N : ℕ) (f : Lp ℝ 2 (volume.restrict Ω)) :
    ‖f - ∑ n ∈ Finset.range N,
        ⟪f, inducedHermiteDualSignedLp Ω g hmemSig n⟫_ℝ • inducedHermiteLp Ω g hmem n‖ ≤
      k ^ (-1 / 2 : ℝ) *
        ‖(compLpCLE hΩ hg hinj hk0 hk hK hfull).symm f -
          hermiteProjCLM N ((compLpCLE hΩ hg hinj hk0 hk hK hfull).symm f)‖ := by
  have hmemAbs := memLp_inducedHermiteDualAbs hmem hK
  have heq : (∑ n ∈ Finset.range N,
      ⟪f, inducedHermiteDualSignedLp Ω g hmemSig n⟫_ℝ • inducedHermiteLp Ω g hmem n) =
      rieszHermiteProjCLM hΩ hg hinj hk0 hk hK hmem hmemAbs N f := by
    rw [rieszHermiteProjCLM_apply]
    exact Finset.sum_congr rfl fun n _ ↦ by
      rw [inducedHermiteDualAbsLp_eq_signed hmemAbs hmemSig hnn n]
  rw [heq]
  exact norm_sub_rieszHermiteProjCLM_le hΩ hg hinj hk0 hk hK hfull hmem hmemAbs N f

/-- Whole-line (`Ω = ℝ`) Riesz equivalence bound expressed directly via `C_{g⁻¹}`:
`‖f - P_{N,C} f‖_{L²(ℝ)} ≤ k ^ (-1 / 2) * ‖C_{g⁻¹} f - P_N (C_{g⁻¹} f)‖_{L²(ℝ)}`. -/
theorem norm_sub_rieszHermiteProjCLMUniv_le {g : ℝ → ℝ} {k K : ℝ}
    (hg : Differentiable ℝ g) (hbij : Function.Bijective g)
    (hk0 : 0 < k) (hk : ∀ᵐ x ∂volume, k ≤ |deriv g x|)
    (hK : ∀ᵐ x ∂volume, |deriv g x| ≤ K)
    (hmem : ∀ n, MemLp (inducedHermiteFun g n) 2 (volume.restrict Set.univ) :=
      memLp_inducedHermiteFun isOpen_univ hg.differentiableOn hbij.1.injOn hk0
        (by simpa [Measure.restrict_univ] using hk))
    (hmemAbs : ∀ n, MemLp (inducedHermiteDualAbs g n) 2 (volume.restrict Set.univ) :=
      memLp_inducedHermiteDualAbs (K := K) hmem (by simpa [Measure.restrict_univ] using hK))
    (N : ℕ) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    let hinv := abs_deriv_invFun_bounds hg hbij hk0 hk hK
    let Cinv := compLpCLEUniv
      (differentiable_invFun_of_bijective_deriv_bounds hg hbij hk0 hk hK)
      ⟨(Function.rightInverse_invFun hbij.2).injective,
        (Function.leftInverse_invFun hbij.1).surjective⟩
      (inv_pos.mpr hinv.1) hinv.2.1 hinv.2.2
    ‖f - (TauCeti.castLpₗᵢ (𝕜 := ℝ) Measure.restrict_univ)
        (rieszHermiteProjCLM (K := K) isOpen_univ hg.differentiableOn hbij.1.injOn hk0
          (by simpa [Measure.restrict_univ] using hk)
          (by simpa [Measure.restrict_univ] using hK)
          hmem hmemAbs N ((TauCeti.castLpₗᵢ (𝕜 := ℝ) Measure.restrict_univ).symm f))‖ ≤
      k ^ (-1 / 2 : ℝ) * ‖Cinv f - hermiteProjCLM N (Cinv f)‖ := by
  dsimp only
  have hfull : volume (Set.univ \ g '' Set.univ) = 0 := by
    rw [Set.image_univ, hbij.2.range_eq, Set.sdiff_self, measure_empty]
  let castU : Lp ℝ 2 (volume.restrict Set.univ) ≃ₗᵢ[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
    TauCeti.castLpₗᵢ (𝕜 := ℝ) Measure.restrict_univ
  have hnorm_lhs : ‖f - castU (rieszHermiteProjCLM (K := K) isOpen_univ hg.differentiableOn
      hbij.1.injOn hk0 (by simpa [Measure.restrict_univ] using hk)
      (by simpa [Measure.restrict_univ] using hK) hmem hmemAbs N (castU.symm f))‖ =
      ‖castU.symm f - rieszHermiteProjCLM (K := K) isOpen_univ hg.differentiableOn
        hbij.1.injOn hk0 (by simpa [Measure.restrict_univ] using hk)
        (by simpa [Measure.restrict_univ] using hK) hmem hmemAbs N (castU.symm f)‖ := by
    calc ‖f - castU _‖ = ‖castU.symm (f - castU _)‖ := (castU.symm.norm_map _).symm
      _ = ‖castU.symm f - _‖ := by rw [map_sub, castU.symm_apply_apply]
  rw [hnorm_lhs]
  refine (norm_sub_rieszHermiteProjCLM_le isOpen_univ hg.differentiableOn hbij.1.injOn hk0
    (by simpa [Measure.restrict_univ] using hk) (by simpa [Measure.restrict_univ] using hK)
    hfull hmem hmemAbs N (castU.symm f)).trans_eq ?_
  have harg : (compLpCLE isOpen_univ hg.differentiableOn hbij.1.injOn hk0
      (by simpa [Measure.restrict_univ] using hk) (by simpa [Measure.restrict_univ] using hK)
      hfull).symm (castU.symm f) =
      compLpCLEUniv
        (differentiable_invFun_of_bijective_deriv_bounds hg hbij hk0 hk hK)
        ⟨(Function.rightInverse_invFun hbij.2).injective,
          (Function.leftInverse_invFun hbij.1).surjective⟩
        (inv_pos.mpr (abs_deriv_invFun_bounds hg hbij hk0 hk hK).1)
        (abs_deriv_invFun_bounds hg hbij hk0 hk hK).2.1
        (abs_deriv_invFun_bounds hg hbij hk0 hk hK).2.2 f := by
    refine Lp.ext ?_
    have h0 := coeFn_compLpCLE_symm isOpen_univ hg.differentiableOn hbij.1.injOn hk0
      (by simpa [Measure.restrict_univ] using hk) (by simpa [Measure.restrict_univ] using hK)
      hfull (castU.symm f)
    have h1 := coeFn_compLpCLEUniv
      (differentiable_invFun_of_bijective_deriv_bounds hg hbij hk0 hk hK)
      ⟨(Function.rightInverse_invFun hbij.2).injective,
        (Function.leftInverse_invFun hbij.1).surjective⟩
      (inv_pos.mpr (abs_deriv_invFun_bounds hg hbij hk0 hk hK).1)
      (abs_deriv_invFun_bounds hg hbij hk0 hk hK).2.1
      (abs_deriv_invFun_bounds hg hbij hk0 hk hK).2.2 f
    filter_upwards [h0, h1] with y hy0 hy1
    rw [hy0, hy1]
    dsimp only [castU]
    rw [TauCeti.castLpₗᵢ_symm, TauCeti.coeFn_castLpₗᵢ]
    congr 1
    exact hbij.1 ((Function.invFunOn_eq ⟨Function.invFun g y, mem_univ _,
      Function.rightInverse_invFun hbij.2 y⟩).trans (Function.rightInverse_invFun hbij.2 y).symm)
  rw [harg]

/-- Dual Riesz projection `\tilde{P}_{N,C} f = ∑_{n < N} ⟪f, φ_n⟫_Ω • (φ_n |g'|)` in `L²(Ω)`
(Appendix A.1, Remark). -/
def dualRieszHermiteProjCLM {Ω : Set ℝ} {g : ℝ → ℝ} {k K : ℝ}
    (hΩ : IsOpen Ω) (hg : DifferentiableOn ℝ g Ω) (hinj : Set.InjOn g Ω)
    (hk0 : 0 < k) (hk : ∀ᵐ x ∂volume.restrict Ω, k ≤ |deriv g x|)
    (hK : ∀ᵐ x ∂volume.restrict Ω, |deriv g x| ≤ K)
    (hmem : ∀ n, MemLp (inducedHermiteFun g n) 2 (volume.restrict Ω) :=
      memLp_inducedHermiteFun hΩ hg hinj hk0 hk)
    (hmemAbs : ∀ n, MemLp (inducedHermiteDualAbs g n) 2 (volume.restrict Ω) :=
      memLp_inducedHermiteDualAbs hmem hK) (N : ℕ) :
    Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Lp ℝ 2 (volume.restrict Ω) :=
  ∑ n ∈ Finset.range N,
    ((innerSL ℝ).flip (inducedHermiteLp Ω g hmem n)).smulRight
      (inducedHermiteDualAbsLp Ω g hmemAbs n)

@[simp, grind =] theorem dualRieszHermiteProjCLM_apply {Ω : Set ℝ} {g : ℝ → ℝ} {k K : ℝ}
    (hΩ : IsOpen Ω) (hg : DifferentiableOn ℝ g Ω) (hinj : Set.InjOn g Ω)
    (hk0 : 0 < k) (hk : ∀ᵐ x ∂volume.restrict Ω, k ≤ |deriv g x|)
    (hK : ∀ᵐ x ∂volume.restrict Ω, |deriv g x| ≤ K)
    (hmem : ∀ n, MemLp (inducedHermiteFun g n) 2 (volume.restrict Ω) :=
      memLp_inducedHermiteFun hΩ hg hinj hk0 hk)
    (hmemAbs : ∀ n, MemLp (inducedHermiteDualAbs g n) 2 (volume.restrict Ω) :=
      memLp_inducedHermiteDualAbs hmem hK)
    (N : ℕ) (f : Lp ℝ 2 (volume.restrict Ω)) :
    dualRieszHermiteProjCLM hΩ hg hinj hk0 hk hK hmem hmemAbs N f = ∑ n ∈ Finset.range N,
      ⟪f, inducedHermiteLp Ω g hmem n⟫_ℝ • inducedHermiteDualAbsLp Ω g hmemAbs n := by
  simp only [dualRieszHermiteProjCLM, sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.flip_apply, innerSL_apply_apply]

/-- Sharp repaired dual Riesz projection error bound (Appendix A.1, Remark):
when `f = |g'| * f_quot` in `L²(Ω)` (`f_quot = f / |g'|`),
`‖f - \tilde{P}_{N,C} f‖_{L²(Ω)} ≤ K * k ^ (-1 / 2) * ‖C_g⁻¹ f_quot - P_N (C_g⁻¹ f_quot)‖_{L²(ℝ)}`.
-/
theorem norm_sub_dualRieszHermiteProjCLM_le {Ω : Set ℝ} {g : ℝ → ℝ} {k K : ℝ}
    (hΩ : IsOpen Ω) (hg : DifferentiableOn ℝ g Ω) (hinj : Set.InjOn g Ω)
    (hk0 : 0 < k) (hk : ∀ᵐ x ∂volume.restrict Ω, k ≤ |deriv g x|)
    (hK : ∀ᵐ x ∂volume.restrict Ω, |deriv g x| ≤ K)
    (hfull : volume (Set.univ \ g '' Ω) = 0)
    (hmem : ∀ n, MemLp (inducedHermiteFun g n) 2 (volume.restrict Ω) :=
      memLp_inducedHermiteFun hΩ hg hinj hk0 hk)
    (hmemAbs : ∀ n, MemLp (inducedHermiteDualAbs g n) 2 (volume.restrict Ω) :=
      memLp_inducedHermiteDualAbs hmem hK)
    (N : ℕ) (f f_quot : Lp ℝ 2 (volume.restrict Ω))
    (hf_eq : (f : ℝ → ℝ) =ᵐ[volume.restrict Ω] fun x ↦ |deriv g x| * f_quot x) :
    ‖f - dualRieszHermiteProjCLM hΩ hg hinj hk0 hk hK hmem hmemAbs N f‖ ≤
      K * k ^ (-1 / 2 : ℝ) *
        ‖(compLpCLE hΩ hg hinj hk0 hk hK hfull).symm f_quot -
          hermiteProjCLM N ((compLpCLE hΩ hg hinj hk0 hk hK hfull).symm f_quot)‖ := by
  have hK_nn : 0 ≤ K := by
    have hpos : 0 < (volume.restrict Ω) Set.univ := by
      rw [Measure.restrict_apply_univ]
      refine hΩ.measure_pos volume ?_
      by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h; subst h; simp at hfull
    obtain ⟨S, hS, hsub⟩ := (hk.and hK |>.mono fun _ ⟨h1, h2⟩ ↦ h1.trans h2).exists_mem
    have hSne : S.Nonempty := nonempty_of_measure_ne_zero fun h0 ↦
      hpos.ne' (by rw [← Set.union_compl_self S]; exact measure_union_null h0 (mem_ae_iff.mp hS))
    exact hk0.le.trans (hsub hSne.some hSne.some_mem)
  let r := rieszHermiteProjCLM hΩ hg hinj hk0 hk hK hmem hmemAbs N f_quot
  have hinner_eq : ∀ n : ℕ, ⟪f, inducedHermiteLp Ω g hmem n⟫_ℝ =
      ⟪f_quot, inducedHermiteDualAbsLp Ω g hmemAbs n⟫_ℝ := fun n ↦ by
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf_eq, coeFn_inducedHermiteLp Ω g hmem n,
      coeFn_inducedHermiteDualAbsLp Ω g hmemAbs n] with x hfx h1 h2
    rw [hfx, h1, h2, inducedHermiteFun_apply, inducedHermiteDualAbs_apply,
      real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real,
      real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real]; ring
  have hdiff_ae : ⇑(f - dualRieszHermiteProjCLM hΩ hg hinj hk0 hk hK hmem hmemAbs N f) =ᵐ[
      volume.restrict Ω] fun x ↦
        |deriv g x| * ((f_quot - r : Lp ℝ 2 (volume.restrict Ω)) : ℝ → ℝ) x := by
    have hsum_ae : ⇑(dualRieszHermiteProjCLM hΩ hg hinj hk0 hk hK hmem hmemAbs N f) =ᵐ[
        volume.restrict Ω] fun x ↦
          ∑ n ∈ Finset.range N,
            ⟪f, inducedHermiteLp Ω g hmem n⟫_ℝ * inducedHermiteDualAbs g n x := by
      rw [dualRieszHermiteProjCLM_apply]
      have hs := Lp.coeFn_finsetSum (Finset.range N) fun n ↦
        ⟪f, inducedHermiteLp Ω g hmem n⟫_ℝ • inducedHermiteDualAbsLp Ω g hmemAbs n
      have hi : ∀ n ∈ Finset.range N,
          ⇑(⟪f, inducedHermiteLp Ω g hmem n⟫_ℝ • inducedHermiteDualAbsLp Ω g hmemAbs n) =ᵐ[
            volume.restrict Ω] fun x ↦
              ⟪f, inducedHermiteLp Ω g hmem n⟫_ℝ * inducedHermiteDualAbs g n x := fun n _ ↦ by
        filter_upwards [Lp.coeFn_smul (⟪f, inducedHermiteLp Ω g hmem n⟫_ℝ)
          (inducedHermiteDualAbsLp Ω g hmemAbs n),
          coeFn_inducedHermiteDualAbsLp Ω g hmemAbs n] with x h1 h2
        rw [h1, Pi.smul_apply, smul_eq_mul, h2]
      filter_upwards [hs, eventuallyEq_sum hi] with x h1 h2; rw [h1, h2]; simp
    have hr_ae : ⇑r =ᵐ[volume.restrict Ω] fun x ↦
        ∑ n ∈ Finset.range N,
          ⟪f_quot, inducedHermiteDualAbsLp Ω g hmemAbs n⟫_ℝ * inducedHermiteFun g n x := by
      dsimp only [r]; rw [rieszHermiteProjCLM_apply]
      have hs := Lp.coeFn_finsetSum (Finset.range N) fun n ↦
        ⟪f_quot, inducedHermiteDualAbsLp Ω g hmemAbs n⟫_ℝ • inducedHermiteLp Ω g hmem n
      have hi : ∀ n ∈ Finset.range N,
          ⇑(⟪f_quot, inducedHermiteDualAbsLp Ω g hmemAbs n⟫_ℝ • inducedHermiteLp Ω g hmem n) =ᵐ[
            volume.restrict Ω] fun x ↦
              ⟪f_quot, inducedHermiteDualAbsLp Ω g hmemAbs n⟫_ℝ *
                inducedHermiteFun g n x := fun n _ ↦ by
        filter_upwards [Lp.coeFn_smul (⟪f_quot, inducedHermiteDualAbsLp Ω g hmemAbs n⟫_ℝ)
          (inducedHermiteLp Ω g hmem n),
          coeFn_inducedHermiteLp Ω g hmem n] with x h1 h2
        rw [h1, Pi.smul_apply, smul_eq_mul, h2]
      filter_upwards [hs, eventuallyEq_sum hi] with x h1 h2; rw [h1, h2]; simp
    filter_upwards [Lp.coeFn_sub f (dualRieszHermiteProjCLM hΩ hg hinj hk0 hk hK hmem hmemAbs N f),
      Lp.coeFn_sub f_quot r, hf_eq, hsum_ae, hr_ae] with x hsub1 hsub2 hfx hsum hr_x
    rw [hsub1, Pi.sub_apply, hfx, hsum, hsub2, Pi.sub_apply, hr_x]
    simp_rw [hinner_eq, inducedHermiteDualAbs_apply, inducedHermiteFun_apply]
    rw [mul_sub, Finset.mul_sum]
    refine congrArg (_ - ·) (Finset.sum_congr rfl fun n _ ↦ by ring)
  have hnorm_le : ‖f - dualRieszHermiteProjCLM hΩ hg hinj hk0 hk hK hmem hmemAbs N f‖ ≤
      K * ‖f_quot - r‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    have he1 : eLpNorm ⇑(f - dualRieszHermiteProjCLM hΩ hg hinj hk0 hk hK hmem hmemAbs N f) 2
        (volume.restrict Ω) ≤ ENNReal.ofReal K * eLpNorm ⇑(f_quot - r) 2 (volume.restrict Ω) := by
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
        (Lp.aestronglyMeasurable _) ?_ 2
      filter_upwards [hdiff_ae, hK] with x hx hKx
      rw [hx, Real.norm_eq_abs, abs_mul, abs_abs, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hKx (abs_nonneg _)
    have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (Lp.eLpNorm_ne_top (f_quot - r))) he1
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK_nn] at htr
  calc ‖f - dualRieszHermiteProjCLM hΩ hg hinj hk0 hk hK hmem hmemAbs N f‖
      ≤ K * ‖f_quot - r‖ := hnorm_le
    _ ≤ K * (k ^ (-1 / 2 : ℝ) *
          ‖(compLpCLE hΩ hg hinj hk0 hk hK hfull).symm f_quot -
            hermiteProjCLM N ((compLpCLE hΩ hg hinj hk0 hk hK hfull).symm f_quot)‖) :=
        mul_le_mul_of_nonneg_left
          (norm_sub_rieszHermiteProjCLM_le hΩ hg hinj hk0 hk hK hfull hmem hmemAbs N f_quot) hK_nn
    _ = K * k ^ (-1 / 2 : ℝ) *
          ‖(compLpCLE hΩ hg hinj hk0 hk hK hfull).symm f_quot -
            hermiteProjCLM N ((compLpCLE hΩ hg hinj hk0 hk hK hfull).symm f_quot)‖ := by ring

/-- **Counterexample to the unit-constant dual Riesz bound (`Appendix A.1`, line 1301)**:
For `Ω = ℝ`, `g(x) = 2 * x` (`k = K = 2`), `N = 0`, and `f(x) = 2 * h_0(2 * x)`
(`f / g' = h_0 ∘ g`),
`‖f - \tilde{P}_{0,C} f‖_{L²(ℝ)} = √2 > 1 = ‖C_g⁻¹ (f / g') - P_0 (C_g⁻¹ (f / g'))‖_{L²(ℝ)}`.
-/
theorem not_norm_sub_dualRieszHermiteProjCLM_le_one :
    let g : ℝ → ℝ := fun x ↦ 2 * x
    have hg : DifferentiableOn ℝ g Set.univ := (differentiable_id.const_mul 2).differentiableOn
    have hinj : Set.InjOn g Set.univ := (mul_right_injective₀ two_ne_zero).injOn
    have hk : ∀ᵐ x ∂volume.restrict Set.univ, (2 : ℝ) ≤ |deriv g x| :=
      Eventually.of_forall fun x ↦ by
        have : deriv g x = 2 := by simp [g]
        simp [this]
    have hK : ∀ᵐ x ∂volume.restrict Set.univ, |deriv g x| ≤ (2 : ℝ) :=
      Eventually.of_forall fun x ↦ by
        have : deriv g x = 2 := by simp [g]
        simp [this]
    have hfull : volume (Set.univ \ g '' Set.univ) = 0 := by
      have hsurj : Function.Surjective g := fun y ↦ ⟨y / 2, by dsimp [g]; ring⟩
      rw [Set.image_univ, hsurj.range_eq, Set.sdiff_self, measure_empty]
    let hmem := memLp_inducedHermiteFun isOpen_univ hg hinj two_pos hk
    let hmemAbs := memLp_inducedHermiteDualAbs hmem hK
    let f_quot : Lp ℝ 2 (volume.restrict Set.univ) := inducedHermiteLp Set.univ g hmem 0
    let f : Lp ℝ 2 (volume.restrict Set.univ) := (2 : ℝ) • f_quot
    ‖(compLpCLE isOpen_univ hg hinj two_pos hk hK hfull).symm f_quot -
        hermiteProjCLM 0 ((compLpCLE isOpen_univ hg hinj two_pos hk hK hfull).symm f_quot)‖ <
      ‖f - dualRieszHermiteProjCLM isOpen_univ hg hinj two_pos hk hK hmem hmemAbs 0 f‖ := by
  dsimp only
  set g : ℝ → ℝ := fun x ↦ 2 * x
  have hg : DifferentiableOn ℝ g Set.univ := (differentiable_id.const_mul 2).differentiableOn
  have hinj : Set.InjOn g Set.univ := (mul_right_injective₀ two_ne_zero).injOn
  have hderiv : ∀ x : ℝ, deriv g x = 2 := fun x ↦ by simp [g]
  have hk : ∀ᵐ x ∂volume.restrict Set.univ, (2 : ℝ) ≤ |deriv g x| :=
    Eventually.of_forall fun x ↦ by simp [hderiv x]
  have hK : ∀ᵐ x ∂volume.restrict Set.univ, |deriv g x| ≤ (2 : ℝ) :=
    Eventually.of_forall fun x ↦ by simp [hderiv x]
  have hfull : volume (Set.univ \ g '' Set.univ) = 0 := by
    have hsurj : Function.Surjective g := fun y ↦ ⟨y / 2, by dsimp [g]; ring⟩
    rw [Set.image_univ, hsurj.range_eq, Set.sdiff_self, measure_empty]
  let hmem := memLp_inducedHermiteFun isOpen_univ hg hinj two_pos hk
  let hmemAbs := memLp_inducedHermiteDualAbs hmem hK
  let f_quot := inducedHermiteLp Set.univ g hmem 0
  let f := (2 : ℝ) • f_quot
  let e := compLpCLE isOpen_univ hg hinj two_pos hk hK hfull
  have he_fq : e.symm f_quot = TauCeti.hermiteFunctionLp ℝ 0 := by
    dsimp only [f_quot, e]
    rw [← compLpCLM_hermiteFunctionLp isOpen_univ hg hinj two_pos hk hmem 0,
      ← coe_compLpCLE isOpen_univ hg hinj two_pos hk hK hfull, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply]
  have hrhs_eq : ‖e.symm f_quot - hermiteProjCLM 0 (e.symm f_quot)‖ = 1 := by
    rw [he_fq, hermiteProjCLM_zero, zero_apply, sub_zero]
    exact (TauCeti.orthonormal_hermiteFunctionLp (𝕜 := ℝ)).1 0
  have hfq_norm_sq : ‖f_quot‖ ^ 2 = 1 / 2 := by
    have hinner := inner_inducedHermiteLp_dualAbsLp isOpen_univ hg hinj two_pos hk hK hfull
      hmem hmemAbs 0 0
    simp only [↓reduceIte] at hinner
    have hdual_eq : inducedHermiteDualAbsLp Set.univ g hmemAbs 0 = (2 : ℝ) • f_quot := by
      refine Lp.ext ?_
      filter_upwards [coeFn_inducedHermiteDualAbsLp Set.univ g hmemAbs 0,
        Lp.coeFn_smul (2 : ℝ) f_quot, coeFn_inducedHermiteLp Set.univ g hmem 0] with x h1 h2 h3
      rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, inducedHermiteDualAbs_apply,
        inducedHermiteFun_apply, hderiv x]
      norm_num; ring
    rw [hdual_eq, real_inner_smul_right, real_inner_self_eq_norm_sq] at hinner
    linarith
  have hlhs_eq : ‖f - dualRieszHermiteProjCLM isOpen_univ hg hinj two_pos hk hK hmem hmemAbs 0 f‖ =
      Real.sqrt 2 := by
    have hp0 : dualRieszHermiteProjCLM isOpen_univ hg hinj two_pos hk hK hmem hmemAbs 0 f = 0 := by
      simp [dualRieszHermiteProjCLM_apply]
    rw [hp0, sub_zero]
    refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
    rw [Real.sq_sqrt zero_le_two]
    calc ‖f‖ ^ 2 = ‖(2 : ℝ) • f_quot‖ ^ 2 := rfl
      _ = (‖(2 : ℝ)‖ * ‖f_quot‖) ^ 2 := by rw [norm_smul]
      _ = 4 * ‖f_quot‖ ^ 2 := by norm_num; ring
      _ = 2 := by rw [hfq_norm_sq]; ring
  rw [hrhs_eq, hlhs_eq]
  exact Real.lt_sqrt_of_sq_lt (by norm_num)

end RieszTransfer

end Papers.arxiv_2604_16975
