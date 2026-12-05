module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Tian, "Bernoulli cylinder frame
   operators: filtration, Haar structure, and self-similarity", arXiv:2604.04257,
   https://arxiv.org/abs/2604.04257. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Papers.arxiv_2604_04257.Resolvent
public import Papers.arxiv_2604_04257.SymmetricHaar
public import TauCeti.Analysis.InnerProductSpace.BorelCalculus.DiagonalMeasure

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Probability.Moments.CompactDeterminacy

/-!
# Rooted Spectral Measure, Symmetric Collapse, and Top-Eigenvalue Equation (`arxiv-2604.04257`)

Formalization of the second half of Section 7 of `arXiv:2604.04257` under standard Lean axioms for
Bernoulli Cantor parameters `0 < p < 1`: construction and Hausdorff moment/resolvent uniqueness of
the rooted spectral probability measure `ν_φ` supported on `[0, ‖K_∞‖]` representing both the
scalar resolvent `m(z)` and the rooted moments `μ_n`; symmetric collapse `K_∞ φ = 2 φ`,
`μ_n = 2^n`, and `ν_φ = δ_2` at `p = 1 / 2`; and the Birman-Schwinger rank-one perturbation
characterization of eigenvalues `λ > α L` (`α = max(p, 1 - p)`, `L = λ_max(K_∞)`) via the scalar
resolvent equation `m(λ / p) + m(λ / (1 - p)) = 1`, proving that `L` is its greatest root above
`α L` and has geometric multiplicity `1`.

## Main declarations

* `Papers.arxiv_2604_04257.cantorRootSpectralMeasure`,
  `Papers.arxiv_2604_04257.isProbabilityMeasure_cantorRootSpectralMeasure`,
  `Papers.arxiv_2604_04257.cantorRootSpectralMeasure_compl_Icc`,
  `Papers.arxiv_2604_04257.cantorRootResolvent_eq_integral_cantorRootSpectralMeasure`,
  `Papers.arxiv_2604_04257.cantorRootMoment_eq_integral_cantorRootSpectralMeasure`,
  `Papers.arxiv_2604_04257.cantorRootMomentReal_eq_integral_cantorRootSpectralMeasure`,
  `Papers.arxiv_2604_04257.eq_cantorRootSpectralMeasure_of_moments`,
  `Papers.arxiv_2604_04257.eq_cantorRootSpectralMeasure_of_resolvent`,
  `Papers.arxiv_2604_04257.existsUnique_cantorRootSpectralMeasure`: rooted spectral measure
  `ν_φ` on `[0, ‖K_∞‖]`, Cauchy-Stieltjes resolvent representation, moment representation, and
  uniqueness.
* `Papers.arxiv_2604_04257.cantorLimitOp_half_eq_symmLimitOp`,
  `Papers.arxiv_2604_04257.cantorLimitOp_half_rootVector`,
  `Papers.arxiv_2604_04257.cantorLimitOp_half_pow_rootVector`,
  `Papers.arxiv_2604_04257.norm_cantorLimitOp_half`,
  `Papers.arxiv_2604_04257.cantorRootMoment_half`,
  `Papers.arxiv_2604_04257.cantorRootMomentReal_half`,
  `Papers.arxiv_2604_04257.cantorRootSpectralMeasure_half`: symmetric (`p = 1 / 2`) eigenvector
  property `K_∞ φ = 2 φ`, moments `μ_n = 2^n`, and atomic spectral measure `ν_φ = δ_2`.
* `Papers.arxiv_2604_04257.hasEigenvalue_cantorLimitOp_iff_resolvent_sum_eq_one`,
  `Papers.arxiv_2604_04257.finrank_eigenspace_cantorLimitOp_eq_one_of_gt`,
  `Papers.arxiv_2604_04257.cantorMaxBranchParam_mul_topEigenvalue_lt_topEigenvalue`,
  `Papers.arxiv_2604_04257.cantorRootResolvent_topEigenvalue_sum_eq_one`,
  `Papers.arxiv_2604_04257.le_topEigenvalue_cantorLimitOp_of_resolvent_sum_eq_one`,
  `Papers.arxiv_2604_04257.isGreatest_topEigenvalue_resolvent_sum_eq_one`,
  `Papers.arxiv_2604_04257.finrank_eigenspace_topEigenvalue_cantorLimitOp`: scalar resolvent
  characterization and simplicity of eigenvalues above `α L` and of `L = λ_max(K_∞)`.

## Source correspondence

* Source: `cantor.tex` (`arXiv:2604.04257`), Section 7:
  `cor:7-4`, `cor:7-5`, and `thm:7-6`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace Topology lp

namespace Papers.arxiv_2604_04257

section RootedSpectralMeasure

/-- `cantorLimitOp p` is a star-normal operator on `CantorL2 p` for `0 < p < 1`. -/
theorem isStarNormal_cantorLimitOp {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    IsStarNormal (cantorLimitOp p) :=
  ⟨by rw [(isSelfAdjoint_cantorLimitOp hp0 hp1).star_eq]⟩

private lemma measurable_spectrum_re {p : ℝ} :
    Measurable (fun x : spectrum ℂ (cantorLimitOp p) ↦ x.1.re) :=
  (Complex.continuous_re.comp continuous_subtype_val).measurable

private lemma spectrum_cantorLimitOp_re_mem_and_ofReal {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (x : spectrum ℂ (cantorLimitOp p)) :
    x.1.re ∈ Set.Icc 0 ‖cantorLimitOp p‖ ∧ (x.1.re : ℂ) = x.1 := by
  obtain ⟨r, hr, hrx⟩ :=
    spectrum_subset_ofReal_Icc_norm (isPositive_cantorLimitOp hp0 hp1) x.2
  have hre : x.1.re = r := by rw [← hrx, Complex.ofReal_re]
  exact ⟨hre ▸ hr, by rw [hre, hrx]⟩

/-- The rooted spectral measure `ν_φ` on `ℝ` associated with `cantorLimitOp p` at
`φ = rootVector p` (`0 < p < 1`), defined as the pushforward along `x ↦ x.1.re` of the diagonal
spectral measure on `spectrum ℂ (cantorLimitOp p)`. -/
noncomputable def cantorRootSpectralMeasure {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Measure ℝ :=
  have : IsStarNormal (cantorLimitOp p) := isStarNormal_cantorLimitOp hp0 hp1
  ((cantorLimitOp p).diagMeasure (rootVector p)).map
    (fun x : spectrum ℂ (cantorLimitOp p) ↦ x.1.re)

/-- Definitional formula for `cantorRootSpectralMeasure`. -/
lemma cantorRootSpectralMeasure_def {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    cantorRootSpectralMeasure hp0 hp1 =
      have : IsStarNormal (cantorLimitOp p) := isStarNormal_cantorLimitOp hp0 hp1
      ((cantorLimitOp p).diagMeasure (rootVector p)).map
        (fun x : spectrum ℂ (cantorLimitOp p) ↦ x.1.re) := by rfl

/-- `cantorRootSpectralMeasure hp0 hp1` is a Borel probability measure (hence finite) on `ℝ`. -/
instance isProbabilityMeasure_cantorRootSpectralMeasure {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    IsProbabilityMeasure (cantorRootSpectralMeasure hp0 hp1) where
  measure_univ := by
    have : IsStarNormal (cantorLimitOp p) := isStarNormal_cantorLimitOp hp0 hp1
    rw [cantorRootSpectralMeasure_def,
      Measure.map_apply measurable_spectrum_re MeasurableSet.univ,
      Set.preimage_univ, ContinuousLinearMap.diagMeasure_univ, ← ofReal_norm, norm_rootVector,
      ENNReal.ofReal_one, one_pow]

/-- Support concentration of `cantorRootSpectralMeasure hp0 hp1` on `[0, ‖cantorLimitOp p‖]`. -/
theorem cantorRootSpectralMeasure_compl_Icc {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (cantorRootSpectralMeasure hp0 hp1) (Set.Icc 0 ‖cantorLimitOp p‖)ᶜ = 0 := by
  have : IsStarNormal (cantorLimitOp p) := isStarNormal_cantorLimitOp hp0 hp1
  rw [cantorRootSpectralMeasure_def,
    Measure.map_apply measurable_spectrum_re isClosed_Icc.measurableSet.compl]
  have hempty : (fun x : spectrum ℂ (cantorLimitOp p) ↦ x.1.re) ⁻¹'
      (Set.Icc 0 ‖cantorLimitOp p‖)ᶜ = ∅ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false,
      Classical.not_not]
    exact (spectrum_cantorLimitOp_re_mem_and_ofReal hp0 hp1 x).1
  rw [hempty, measure_empty]

private lemma restrict_Icc_eq_self_of_compl_eq_zero {ν : Measure ℝ} {M : ℝ}
    (hν : ν (Set.Icc 0 M)ᶜ = 0) :
    ν.restrict (Set.Icc 0 M) = ν :=
  Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hν)

private lemma setIntegral_cantorRootSpectralMeasure_eq_inner_cfc {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (f : ℂ → ℂ)
    (hf : ContinuousOn f (Complex.ofReal '' Set.Icc 0 ‖cantorLimitOp p‖)) :
    ∫ lam in Set.Icc 0 ‖cantorLimitOp p‖, f (lam : ℂ) ∂(cantorRootSpectralMeasure hp0 hp1) =
      ⟪rootVector p, cfc f (cantorLimitOp p) (rootVector p)⟫_ℂ := by
  have : IsStarNormal (cantorLimitOp p) := isStarNormal_cantorLimitOp hp0 hp1
  have hrest := restrict_Icc_eq_self_of_compl_eq_zero
    (cantorRootSpectralMeasure_compl_Icc hp0 hp1)
  have hf_spec : ContinuousOn f (spectrum ℂ (cantorLimitOp p)) :=
    hf.mono (spectrum_subset_ofReal_Icc_norm (isPositive_cantorLimitOp hp0 hp1))
  have hF_cont : ContinuousOn (fun lam : ℝ ↦ f (lam : ℂ)) (Set.Icc 0 ‖cantorLimitOp p‖) :=
    hf.comp Complex.continuous_ofReal.continuousOn (Set.mapsTo_image _ _)
  have hF_aesm : AEStronglyMeasurable (fun lam : ℝ ↦ f (lam : ℂ))
      (cantorRootSpectralMeasure hp0 hp1) := by
    rw [← hrest]
    exact hF_cont.aestronglyMeasurable isClosed_Icc.measurableSet
  change ∫ lam, f (lam : ℂ) ∂((cantorRootSpectralMeasure hp0 hp1).restrict
    (Set.Icc 0 ‖cantorLimitOp p‖)) = _
  rw [hrest, cantorRootSpectralMeasure_def,
    MeasureTheory.integral_map measurable_spectrum_re.aemeasurable hF_aesm]
  have hcongr : (fun x : spectrum ℂ (cantorLimitOp p) ↦ f (x.1.re : ℂ)) =
      fun x : spectrum ℂ (cantorLimitOp p) ↦ f x.1 := by
    funext x
    rw [(spectrum_cantorLimitOp_re_mem_and_ofReal hp0 hp1 x).2]
  rw [hcongr]
  exact ContinuousLinearMap.integral_diagMeasure_eq_inner_cfc (cantorLimitOp p) (rootVector p)
    f hf_spec

private lemma cfc_sub_inv_eq_resolvent {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {z : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Icc 0 ‖cantorLimitOp p‖) :
    cfc (fun w : ℂ ↦ (z - w)⁻¹) (cantorLimitOp p) = resolvent (cantorLimitOp p) z := by
  have : IsStarNormal (cantorLimitOp p) := isStarNormal_cantorLimitOp hp0 hp1
  have hz_not_spec : z ∉ spectrum ℂ (cantorLimitOp p) := fun hmem ↦
    hz (spectrum_subset_ofReal_Icc_norm (isPositive_cantorLimitOp hp0 hp1) hmem)
  have hz_res : z ∈ resolventSet ℂ (cantorLimitOp p) := spectrum.notMem_iff.mp hz_not_spec
  have hne : ∀ w ∈ spectrum ℂ (cantorLimitOp p), z - w ≠ 0 := fun w hw h0 ↦
    hz_not_spec (sub_eq_zero.mp h0 ▸ hw)
  have hcont : ContinuousOn (fun w : ℂ ↦ z - w) (spectrum ℂ (cantorLimitOp p)) :=
    continuousOn_const.sub continuousOn_id
  rw [cfc_inv (f := fun w : ℂ ↦ z - w) (a := cantorLimitOp p) hne hcont,
    cfc_sub (fun _ : ℂ ↦ z) (fun w : ℂ ↦ w) (cantorLimitOp p) continuousOn_const continuousOn_id,
    cfc_const z (cantorLimitOp p), cfc_id' ℂ (cantorLimitOp p), spectrum.resolvent_eq hz_res]
  exact Ring.inverse_unit hz_res.unit

/-- Cauchy-Stieltjes integral representation of the rooted resolvent:
`m(z) = ∫_{λ ∈ [0, ‖K_∞‖]} (z - λ)⁻¹ dν_φ(λ)` for every `z ∉ [0, ‖K_∞‖]` (`0 < p < 1`). -/
theorem cantorRootResolvent_eq_integral_cantorRootSpectralMeasure {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) {z : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Icc 0 ‖cantorLimitOp p‖) :
    cantorRootResolvent p z =
      ∫ lam in Set.Icc 0 ‖cantorLimitOp p‖,
        (z - (lam : ℂ))⁻¹ ∂(cantorRootSpectralMeasure hp0 hp1) := by
  have hf : ContinuousOn (fun w : ℂ ↦ (z - w)⁻¹)
      (Complex.ofReal '' Set.Icc 0 ‖cantorLimitOp p‖) :=
    ContinuousOn.inv₀ (continuousOn_const.sub continuousOn_id) fun w hw h0 ↦
      hz (by simpa [sub_eq_zero.mp h0] using hw)
  rw [setIntegral_cantorRootSpectralMeasure_eq_inner_cfc hp0 hp1 _ hf,
    cfc_sub_inv_eq_resolvent hp0 hp1 hz, ← cantorRootResolvent_def]

/-- Spectral integral representation of the complex rooted moments:
`μ_n = ∫_{λ ∈ [0, ‖K_∞‖]} λ^n dν_φ(λ)` for every `n : ℕ` (`0 < p < 1`). -/
theorem cantorRootMoment_eq_integral_cantorRootSpectralMeasure {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (n : ℕ) :
    cantorRootMoment p n =
      ((∫ lam in Set.Icc 0 ‖cantorLimitOp p‖,
        lam ^ n ∂(cantorRootSpectralMeasure hp0 hp1) : ℝ) : ℂ) := by
  have : IsStarNormal (cantorLimitOp p) := isStarNormal_cantorLimitOp hp0 hp1
  rw [← integral_complex_ofReal]
  have hcast : (fun lam : ℝ ↦ ((lam ^ n : ℝ) : ℂ)) = fun lam : ℝ ↦ (lam : ℂ) ^ n := by
    funext lam; exact Complex.ofReal_pow lam n
  rw [hcast, setIntegral_cantorRootSpectralMeasure_eq_inner_cfc hp0 hp1 (fun w : ℂ ↦ w ^ n)
      (continuous_pow n).continuousOn, cfc_pow_id (cantorLimitOp p) n, ← cantorRootMoment_def]

/-- Real spectral integral representation `cantorRootMomentReal p n = ∫_{[0, ‖K_∞‖]} λ^n dν_φ(λ)`
for every `n : ℕ` (`0 < p < 1`). -/
theorem cantorRootMomentReal_eq_integral_cantorRootSpectralMeasure {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (n : ℕ) :
    cantorRootMomentReal p n =
      ∫ lam in Set.Icc 0 ‖cantorLimitOp p‖,
        lam ^ n ∂(cantorRootSpectralMeasure hp0 hp1) := by
  apply Complex.ofReal_injective
  rw [ofReal_cantorRootMomentReal hp0 hp1 n,
    cantorRootMoment_eq_integral_cantorRootSpectralMeasure hp0 hp1 n]

/-- Hausdorff moment uniqueness: any finite Borel measure `ν` supported on `[0, ‖K_∞‖]` whose
moments match `cantorRootMomentReal p` equals `cantorRootSpectralMeasure hp0 hp1`. -/
theorem eq_cantorRootSpectralMeasure_of_moments {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {ν : Measure ℝ} [IsFiniteMeasure ν] (hν : ν (Set.Icc 0 ‖cantorLimitOp p‖)ᶜ = 0)
    (hmom : ∀ n : ℕ, ∫ lam in Set.Icc 0 ‖cantorLimitOp p‖, lam ^ n ∂ν =
      cantorRootMomentReal p n) :
    ν = cantorRootSpectralMeasure hp0 hp1 := by
  have hν_rest := restrict_Icc_eq_self_of_compl_eq_zero hν
  have hμ_rest := restrict_Icc_eq_self_of_compl_eq_zero
    (cantorRootSpectralMeasure_compl_Icc hp0 hp1)
  refine TauCeti.Measure.ext_of_forall_integral_pow_eq_of_support isCompact_Icc hν
    (cantorRootSpectralMeasure_compl_Icc hp0 hp1) fun n ↦ ?_
  calc ∫ x, x ^ n ∂ν
      = ∫ x in Set.Icc 0 ‖cantorLimitOp p‖, x ^ n ∂ν := by rw [hν_rest]
    _ = cantorRootMomentReal p n := hmom n
    _ = ∫ x in Set.Icc 0 ‖cantorLimitOp p‖, x ^ n ∂(cantorRootSpectralMeasure hp0 hp1) :=
          cantorRootMomentReal_eq_integral_cantorRootSpectralMeasure hp0 hp1 n
    _ = ∫ x, x ^ n ∂(cantorRootSpectralMeasure hp0 hp1) := by rw [hμ_rest]

private lemma notMem_ofReal_Icc_of_norm_gt {M : ℝ} {z : ℂ} (hz : M < ‖z‖) :
    z ∉ Complex.ofReal '' Set.Icc 0 M := by
  rintro ⟨r, ⟨hr0, hrM⟩, rfl⟩
  rw [Complex.norm_real, Real.norm_of_nonneg hr0] at hz
  linarith

private lemma hasSum_setIntegral_pow_div_eq_resolventIntegral {M : ℝ} (hM : 0 ≤ M)
    {ν : Measure ℝ} [IsFiniteMeasure ν] {z : ℂ} (hz : M < ‖z‖) :
    HasSum (fun n : ℕ ↦ ((∫ lam in Set.Icc 0 M, lam ^ n ∂ν : ℝ) : ℂ) / z ^ (n + 1))
      (∫ lam in Set.Icc 0 M, (z - (lam : ℂ))⁻¹ ∂ν) := by
  have hz_pos : 0 < ‖z‖ := hM.trans_lt hz
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp hz_pos.ne'
  have hr0 : 0 ≤ M / ‖z‖ := div_nonneg hM hz_pos.le
  have hr1 : M / ‖z‖ < 1 := (div_lt_one hz_pos).mpr hz
  let s : Set ℝ := Set.Icc 0 M
  let μs : Measure ℝ := ν.restrict s
  let F : ℕ → ℝ → ℂ := fun n lam ↦ ((lam : ℂ) ^ n) / z ^ (n + 1)
  let bnd : ℕ → ℝ → ℝ := fun n _ ↦ ‖z‖⁻¹ * (M / ‖z‖) ^ n
  have hae_mem : ∀ᵐ lam ∂μs, lam ∈ s := ae_restrict_mem isClosed_Icc.measurableSet
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) μs := fun n ↦
    (((continuous_pow n).comp Complex.continuous_ofReal).div_const _).aestronglyMeasurable
  have h_bound : ∀ n : ℕ, ∀ᵐ lam ∂μs, ‖F n lam‖ ≤ bnd n lam := fun n ↦ by
    filter_upwards [hae_mem] with lam hlam
    dsimp only [F, bnd]
    rw [norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hlam.1,
      pow_succ, inv_mul_eq_div, div_pow, div_div]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hlam.1 hlam.2 n)
      (mul_nonneg (pow_nonneg hz_pos.le n) hz_pos.le)
  have h_summ : ∀ᵐ lam ∂μs, Summable (fun n : ℕ ↦ bnd n lam) :=
    Eventually.of_forall fun _ ↦ (summable_geometric_of_lt_one hr0 hr1).mul_left ‖z‖⁻¹
  have h_int : Integrable (fun lam ↦ ∑' n : ℕ, bnd n lam) μs :=
    integrable_const (∑' n : ℕ, ‖z‖⁻¹ * (M / ‖z‖) ^ n)
  have h_lim : ∀ᵐ lam ∂μs, HasSum (fun n : ℕ ↦ F n lam) ((z - (lam : ℂ))⁻¹) := by
    filter_upwards [hae_mem] with lam hlam
    have hlt : ‖(lam : ℂ) / z‖ < 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hlam.1]
      exact (div_le_div_of_nonneg_right hlam.2 hz_pos.le).trans_lt hr1
    have hgeom := (hasSum_geometric_of_norm_lt_one hlt).mul_left z⁻¹
    have hsub_ne : z - (lam : ℂ) ≠ 0 := by
      intro h0
      have heq : z = (lam : ℂ) := sub_eq_zero.mp h0
      have hn : ‖z‖ = lam := by rw [heq, Complex.norm_real, Real.norm_of_nonneg hlam.1]
      linarith [hlam.2]
    have hlim_eq : z⁻¹ * (1 - (lam : ℂ) / z)⁻¹ = (z - (lam : ℂ))⁻¹ := by
      field_simp
    rw [hlim_eq] at hgeom
    refine hgeom.congr_fun fun n ↦ ?_
    dsimp only [F]
    rw [div_pow, pow_succ, inv_mul_eq_div, div_div]
  have hdom := MeasureTheory.hasSum_integral_of_dominated_convergence bnd hF_meas h_bound
    h_summ h_int h_lim
  refine hdom.congr_fun fun n ↦ ?_
  dsimp only [F, μs]
  have hcast : (fun lam : ℝ ↦ ((lam : ℂ) ^ n) / z ^ (n + 1)) =
      fun lam : ℝ ↦ ((lam ^ n : ℝ) : ℂ) / z ^ (n + 1) := by
    funext lam; rw [Complex.ofReal_pow]
  rw [hcast, integral_div, integral_complex_ofReal]

/-- Resolvent uniqueness: any finite Borel measure `ν` supported on `[0, ‖K_∞‖]` representing
`cantorRootResolvent p z` for all `z ∉ [0, ‖K_∞‖]` equals `cantorRootSpectralMeasure hp0 hp1`. -/
theorem eq_cantorRootSpectralMeasure_of_resolvent {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {ν : Measure ℝ} [IsFiniteMeasure ν] (hν : ν (Set.Icc 0 ‖cantorLimitOp p‖)ᶜ = 0)
    (hres : ∀ z : ℂ, z ∉ Complex.ofReal '' Set.Icc 0 ‖cantorLimitOp p‖ →
      cantorRootResolvent p z =
        ∫ lam in Set.Icc 0 ‖cantorLimitOp p‖, (z - (lam : ℂ))⁻¹ ∂ν) :
    ν = cantorRootSpectralMeasure hp0 hp1 := by
  set M : ℝ := ‖cantorLimitOp p‖
  have hM : 0 ≤ M := norm_nonneg _
  set s : Set ℝ := Set.Icc 0 M
  let c : ℕ → ℂ := fun n ↦ ((∫ lam in s, lam ^ n ∂ν : ℝ) : ℂ)
  have hc_bound : ∀ n : ℕ, ‖c n‖ ≤ ν.real s * M ^ n := fun n ↦ by
    dsimp only [c]
    rw [Complex.norm_real, mul_comm]
    exact MeasureTheory.norm_setIntegral_le_of_norm_le_const (measure_lt_top ν s)
      fun lam hlam ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg hlam.1 n)]
        exact pow_le_pow_left₀ hlam.1 hlam.2 n
  have hc_eq : c = cantorRootMoment p := by
    refine cantorRootMoment_eq_of_hasSum_cantorRootResolvent measureReal_nonneg hM hc_bound
      fun z hz ↦ ?_
    have hMz : M < ‖z‖ := (le_max_right _ _).trans_lt hz
    rw [hres z (notMem_ofReal_Icc_of_norm_gt hMz)]
    exact hasSum_setIntegral_pow_div_eq_resolventIntegral hM hMz
  refine eq_cantorRootSpectralMeasure_of_moments hp0 hp1 hν fun n ↦ ?_
  have hn := congrFun hc_eq n
  rw [← ofReal_cantorRootMomentReal hp0 hp1 n] at hn
  exact Complex.ofReal_injective hn

/-- Existence and uniqueness of a finite Borel measure on `[0, ‖K_∞‖]` representing the rooted
scalar resolvent `m(z)` (`0 < p < 1`). -/
theorem existsUnique_cantorRootSpectralMeasure {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃! ν : Measure ℝ, IsFiniteMeasure ν ∧
      ν (Set.Icc 0 ‖cantorLimitOp p‖)ᶜ = 0 ∧
      ∀ z : ℂ, z ∉ Complex.ofReal '' Set.Icc 0 ‖cantorLimitOp p‖ →
        cantorRootResolvent p z =
          ∫ lam in Set.Icc 0 ‖cantorLimitOp p‖, (z - (lam : ℂ))⁻¹ ∂ν :=
  ⟨cantorRootSpectralMeasure hp0 hp1,
    ⟨inferInstance, cantorRootSpectralMeasure_compl_Icc hp0 hp1,
      fun _ hz ↦ cantorRootResolvent_eq_integral_cantorRootSpectralMeasure hp0 hp1 hz⟩,
    fun ν ⟨hfin, hsupp, hres⟩ ↦ by
      have : IsFiniteMeasure ν := hfin
      exact eq_cantorRootSpectralMeasure_of_resolvent hp0 hp1 hsupp hres⟩

end RootedSpectralMeasure

section SymmetricSpectralMeasure

/-- Identification of the general limit operator `cantorLimitOp (1 / 2)` with `symmLimitOp`. -/
theorem cantorLimitOp_half_eq_symmLimitOp :
    cantorLimitOp (1 / 2) = symmLimitOp := by
  rw [cantorLimitOp_def, symmLimitOp_def]
  refine tsum_congr fun n ↦ ?_
  rw [cantorMassOp_half n]
  refine ContinuousLinearMap.ext fun f ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, smul_apply, one_apply_eq_self]

/-- At the symmetric parameter `p = 1 / 2`, `φ = rootVector (1 / 2)` is an eigenvector of
`cantorLimitOp (1 / 2)` with eigenvalue `2`. -/
theorem cantorLimitOp_half_rootVector :
    cantorLimitOp (1 / 2) (rootVector (1 / 2)) = (2 : ℂ) • rootVector (1 / 2) := by
  rw [cantorLimitOp_half_eq_symmLimitOp, symmLimitOp_rootVector]

/-- Iterated action `(K_∞^n) φ = 2^n φ` at `p = 1 / 2` for every `n : ℕ`. -/
theorem cantorLimitOp_half_pow_rootVector (n : ℕ) :
    ((cantorLimitOp (1 / 2)) ^ n) (rootVector (1 / 2)) = ((2 : ℂ) ^ n) • rootVector (1 / 2) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, one_smul, one_apply_eq_self]
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, cantorLimitOp_half_rootVector,
      smul_smul, mul_comm, ← pow_succ']

/-- Operator norm `‖cantorLimitOp (1 / 2)‖ = 2` at `p = 1 / 2`. -/
theorem norm_cantorLimitOp_half : ‖cantorLimitOp (1 / 2)‖ = 2 := by
  rw [cantorLimitOp_half_eq_symmLimitOp, norm_symmLimitOp]

/-- Exact rooted moments `cantorRootMoment (1 / 2) n = 2 ^ n` for every `n : ℕ` at `p = 1 / 2`,
recovering `μ_1 = 2, μ_2 = 4, μ_3 = 8` via the direct eigenvector computation. -/
theorem cantorRootMoment_half (n : ℕ) :
    cantorRootMoment (1 / 2) n = (2 : ℂ) ^ n := by
  rw [cantorRootMoment_def, cantorLimitOp_half_pow_rootVector n, inner_smul_right,
    inner_self_eq_norm_sq_to_K, norm_rootVector]
  simp

/-- Real rooted moments `cantorRootMomentReal (1 / 2) n = 2 ^ n` for every `n : ℕ` at
`p = 1 / 2`. -/
theorem cantorRootMomentReal_half (n : ℕ) :
    cantorRootMomentReal (1 / 2) n = (2 : ℝ) ^ n := by
  apply Complex.ofReal_injective
  rw [ofReal_cantorRootMomentReal (by norm_num) (by norm_num) n, cantorRootMoment_half n,
    Complex.ofReal_pow, Complex.ofReal_ofNat]

/-- In the symmetric case `p = 1 / 2`, the rooted spectral measure collapses to the Dirac point
mass `δ_2` at `2`. -/
theorem cantorRootSpectralMeasure_half :
    cantorRootSpectralMeasure (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) =
      Measure.dirac 2 := by
  symm
  refine eq_cantorRootSpectralMeasure_of_moments (by norm_num) (by norm_num) ?_ fun n ↦ ?_
  · rw [norm_cantorLimitOp_half, Measure.dirac_apply, Set.indicator_of_notMem]
    simp
  · rw [norm_cantorLimitOp_half, MeasureTheory.setIntegral_dirac]
    simp only [show (2 : ℝ) ∈ Set.Icc (0 : ℝ) 2 by norm_num, ↓reduceIte,
      cantorRootMomentReal_half]

end SymmetricSpectralMeasure

section TopEigenvalueCharacterization

private lemma norm_cantorLimitOp_lt_div_of_gt {p c lam : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hc0 : 0 < c) (hcα : c ≤ cantorMaxBranchParam p)
    (hlam : cantorMaxBranchParam p * topEigenvalue (cantorLimitOp p) < lam) :
    ‖cantorLimitOp p‖ < ‖((lam / c : ℝ) : ℂ)‖ := by
  have hL_eq : topEigenvalue (cantorLimitOp p) = ‖cantorLimitOp p‖ :=
    topEigenvalue_eq_norm (isCompactOperator_cantorLimitOp hp0 hp1)
      (isPositive_cantorLimitOp hp0 hp1)
  have hL_pos : 0 < topEigenvalue (cantorLimitOp p) := topEigenvalue_cantorLimitOp_pos hp0 hp1
  have hcL : c * topEigenvalue (cantorLimitOp p) < lam := by
    calc c * topEigenvalue (cantorLimitOp p)
        ≤ cantorMaxBranchParam p * topEigenvalue (cantorLimitOp p) :=
          mul_le_mul_of_nonneg_right hcα hL_pos.le
      _ < lam := hlam
  have hdiv : topEigenvalue (cantorLimitOp p) < lam / c :=
    (lt_div_iff₀ hc0).mpr (by linarith)
  have hdiv_nonneg : 0 ≤ lam / c := (hL_pos.trans hdiv).le
  rw [← hL_eq, Complex.norm_real, Real.norm_of_nonneg hdiv_nonneg]
  exact hdiv

private noncomputable def cantorDiagBlockOp (p : ℝ) :
    WithLp 2 (CantorL2 p × CantorL2 p) →L[ℂ] WithLp 2 (CantorL2 p × CantorL2 p) :=
  ContinuousLinearMap.blockOp ((p : ℂ) • cantorLimitOp p) 0 0
    (((1 - p : ℝ) : ℂ) • cantorLimitOp p)

private noncomputable def cantorDiagBlockResolvent (p lam : ℝ) :
    WithLp 2 (CantorL2 p × CantorL2 p) →L[ℂ] WithLp 2 (CantorL2 p × CantorL2 p) :=
  ContinuousLinearMap.blockOp
    ((p : ℂ)⁻¹ • resolvent (cantorLimitOp p) ((lam / p : ℝ) : ℂ)) 0 0
    (((1 - p : ℝ) : ℂ)⁻¹ • resolvent (cantorLimitOp p) ((lam / (1 - p) : ℝ) : ℂ))

private lemma branch_block_resolvent_mul {p c lam : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hc0 : 0 < c) (hcα : c ≤ cantorMaxBranchParam p)
    (hlam : cantorMaxBranchParam p * topEigenvalue (cantorLimitOp p) < lam) :
    (algebraMap ℂ (CantorL2 p →L[ℂ] CantorL2 p) (lam : ℂ) - (c : ℂ) • cantorLimitOp p) ∘L
        ((c : ℂ)⁻¹ • resolvent (cantorLimitOp p) ((lam / c : ℝ) : ℂ)) = 1 ∧
      ((c : ℂ)⁻¹ • resolvent (cantorLimitOp p) ((lam / c : ℝ) : ℂ)) ∘L
        (algebraMap ℂ (CantorL2 p →L[ℂ] CantorL2 p) (lam : ℂ) -
          (c : ℂ) • cantorLimitOp p) = 1 := by
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc0.ne'
  have hnorm_lt := norm_cantorLimitOp_lt_div_of_gt hp0 hp1 hc0 hcα hlam
  have hres : ((lam / c : ℝ) : ℂ) ∈ resolventSet ℂ (cantorLimitOp p) :=
    spectrum.mem_resolventSet_of_norm_lt hnorm_lt
  have hfactor : algebraMap ℂ (CantorL2 p →L[ℂ] CantorL2 p) (lam : ℂ) -
      (c : ℂ) • cantorLimitOp p =
      (c : ℂ) • (algebraMap ℂ (CantorL2 p →L[ℂ] CantorL2 p) ((lam / c : ℝ) : ℂ) -
        cantorLimitOp p) := by
    have hmul : (c : ℂ) * ((lam / c : ℝ) : ℂ) = (lam : ℂ) := by
      exact_mod_cast mul_div_cancel₀ lam hc0.ne'
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_sub, smul_smul, hmul]
  have hr : (algebraMap ℂ _ ((lam / c : ℝ) : ℂ) - cantorLimitOp p) *
      resolvent (cantorLimitOp p) ((lam / c : ℝ) : ℂ) = 1 := by
    rw [spectrum.resolvent_eq hres]; exact hres.mul_val_inv
  have hl : resolvent (cantorLimitOp p) ((lam / c : ℝ) : ℂ) *
      (algebraMap ℂ _ ((lam / c : ℝ) : ℂ) - cantorLimitOp p) = 1 := by
    rw [spectrum.resolvent_eq hres]; exact hres.val_inv_mul
  rw [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def,
    hfactor, smul_mul_smul_comm, mul_inv_cancel₀ hcC, one_smul, hr,
    smul_mul_smul_comm, inv_mul_cancel₀ hcC, one_smul, hl]
  exact ⟨rfl, rfl⟩

private lemma cantorDiagBlockResolvent_mul {p lam : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hlam : cantorMaxBranchParam p * topEigenvalue (cantorLimitOp p) < lam) :
    (algebraMap ℂ _ (lam : ℂ) - cantorDiagBlockOp p) ∘L cantorDiagBlockResolvent p lam = 1 ∧
      cantorDiagBlockResolvent p lam ∘L (algebraMap ℂ _ (lam : ℂ) - cantorDiagBlockOp p) = 1 := by
  obtain ⟨hpr, hpl⟩ := branch_block_resolvent_mul hp0 hp1 hp0
    (le_cantorMaxBranchParam_left p) hlam
  obtain ⟨hqr, hql⟩ := branch_block_resolvent_mul hp0 hp1 (sub_pos.mpr hp1)
    (le_cantorMaxBranchParam_right p) hlam
  have hsub_block : algebraMap ℂ _ (lam : ℂ) - cantorDiagBlockOp p =
      ContinuousLinearMap.blockOp
        (algebraMap ℂ _ (lam : ℂ) - (p : ℂ) • cantorLimitOp p) 0 0
        (algebraMap ℂ _ (lam : ℂ) - ((1 - p : ℝ) : ℂ) • cantorLimitOp p) := by
    refine ContinuousLinearMap.ext fun x ↦ WithLp.ofLp_injective 2 (Prod.ext ?_ ?_) <;>
      simp only [cantorDiagBlockOp, Algebra.algebraMap_eq_smul_one, sub_apply, smul_apply,
        one_apply_eq_self, ContinuousLinearMap.blockOp_apply, zero_apply, add_zero, zero_add,
        WithLp.ofLp_fst, WithLp.ofLp_snd, WithLp.sub_fst, WithLp.sub_snd, WithLp.smul_fst,
        WithLp.smul_snd, WithLp.toLp_fst, WithLp.toLp_snd]
  rw [hsub_block, cantorDiagBlockResolvent]
  constructor
  · rw [← ContinuousLinearMap.mul_def, ContinuousLinearMap.blockOp_mul_blockOp]
    simp only [ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp, add_zero, zero_add,
      hpr, hqr, ContinuousLinearMap.blockOp_one]
  · rw [← ContinuousLinearMap.mul_def, ContinuousLinearMap.blockOp_mul_blockOp]
    simp only [ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp, add_zero, zero_add,
      hpl, hql, ContinuousLinearMap.blockOp_one]

private lemma inner_cantorRootSplitVec_cantorDiagBlockResolvent {p lam : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) :
    ⟪cantorRootSplitVec p, cantorDiagBlockResolvent p lam (cantorRootSplitVec p)⟫_ℂ =
      cantorRootResolvent p ((lam / p : ℝ) : ℂ) +
        cantorRootResolvent p ((lam / (1 - p) : ℝ) : ℂ) := by
  have hpC : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp0.ne'
  have hqC : ((1 - p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr hp1).ne'
  have hsqrt_p : (Real.sqrt p : ℂ) * ((Real.sqrt p : ℂ) * (p : ℂ)⁻¹) = 1 := by
    have hsq : (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ) = (p : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt hp0.le
    rw [← mul_assoc, hsq, mul_inv_cancel₀ hpC]
  have hsqrt_q :
      (Real.sqrt (1 - p) : ℂ) * ((Real.sqrt (1 - p) : ℂ) * ((1 - p : ℝ) : ℂ)⁻¹) = 1 := by
    have hsq : (Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ) = ((1 - p : ℝ) : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (sub_pos.mpr hp1).le
    rw [← mul_assoc, hsq, mul_inv_cancel₀ hqC]
  rw [cantorDiagBlockResolvent, ContinuousLinearMap.blockOp_apply, WithLp.prod_inner_apply]
  simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, cantorRootSplitVec_fst, cantorRootSplitVec_snd,
    zero_apply, smul_zero, add_zero, zero_add, smul_apply, map_smul, inner_smul_left,
    inner_smul_right, Complex.conj_ofReal, ← cantorRootResolvent_def]
  calc (Real.sqrt p : ℂ) * ((p : ℂ)⁻¹ *
          ((Real.sqrt p : ℂ) * cantorRootResolvent p ((lam / p : ℝ) : ℂ))) +
        (Real.sqrt (1 - p) : ℂ) * (((1 - p : ℝ) : ℂ)⁻¹ *
          ((Real.sqrt (1 - p) : ℂ) * cantorRootResolvent p ((lam / (1 - p) : ℝ) : ℂ)))
      = ((Real.sqrt p : ℂ) * ((Real.sqrt p : ℂ) * (p : ℂ)⁻¹)) *
          cantorRootResolvent p ((lam / p : ℝ) : ℂ) +
        ((Real.sqrt (1 - p) : ℂ) * ((Real.sqrt (1 - p) : ℂ) * ((1 - p : ℝ) : ℂ)⁻¹)) *
          cantorRootResolvent p ((lam / (1 - p) : ℝ) : ℂ) := by ring
    _ = cantorRootResolvent p ((lam / p : ℝ) : ℂ) +
          cantorRootResolvent p ((lam / (1 - p) : ℝ) : ℂ) := by
        rw [hsqrt_p, hsqrt_q, one_mul, one_mul]

private lemma cantorLimitOp_apply_eq_unitary_diag_add_proj {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (x : WithLp 2 (CantorL2 p × CantorL2 p)) :
    (cantorBranchUnitary hp0 hp1).symm (cantorLimitOp p (cantorBranchUnitary hp0 hp1 x)) =
      cantorDiagBlockOp p x + ⟪cantorRootSplitVec p, x⟫_ℂ • cantorRootSplitVec p := by
  have hconj := cantorBranchUnitary_conj_cantorLimitOp_eq_diag_add_proj hp0 hp1
  rw [adjoint_cantorBranchUnitary hp0 hp1] at hconj
  have happ := DFunLike.congr_fun hconj x
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, add_apply,
    cantorRootSplitProj_apply] at happ
  exact happ

private lemma eigenvector_block_eq_smul_resolvent {p lam : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hlam : cantorMaxBranchParam p * topEigenvalue (cantorLimitOp p) < lam)
    {u : CantorL2 p} (hu : cantorLimitOp p u = (lam : ℂ) • u) :
    (cantorBranchUnitary hp0 hp1).symm u =
      ⟪cantorRootSplitVec p, (cantorBranchUnitary hp0 hp1).symm u⟫_ℂ •
        cantorDiagBlockResolvent p lam (cantorRootSplitVec p) := by
  set W := cantorBranchUnitary hp0 hp1
  set x := W.symm u
  have hWx : W x = u := W.apply_symm_apply u
  have hAx : cantorDiagBlockOp p x + ⟪cantorRootSplitVec p, x⟫_ℂ • cantorRootSplitVec p =
      (lam : ℂ) • x := by
    rw [← cantorLimitOp_apply_eq_unitary_diag_add_proj hp0 hp1 x, hWx, hu, map_smul]
  have hsub : (algebraMap ℂ _ (lam : ℂ) - cantorDiagBlockOp p) x =
      ⟪cantorRootSplitVec p, x⟫_ℂ • cantorRootSplitVec p := by
    rw [Algebra.algebraMap_eq_smul_one, sub_apply, smul_apply, one_apply_eq_self, ← hAx]
    abel
  obtain ⟨_, hleft⟩ := cantorDiagBlockResolvent_mul hp0 hp1 hlam
  have hinv := DFunLike.congr_fun hleft x
  simp only [ContinuousLinearMap.comp_apply, one_apply_eq_self] at hinv
  conv_lhs => rw [← hinv, hsub, map_smul]

private lemma build_eigenvector_of_resolvent_sum_eq_one {p lam : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hlam : cantorMaxBranchParam p * topEigenvalue (cantorLimitOp p) < lam)
    (hsum : cantorRootResolvent p ((lam / p : ℝ) : ℂ) +
      cantorRootResolvent p ((lam / (1 - p) : ℝ) : ℂ) = 1) :
    let v₀ : CantorL2 p := cantorBranchUnitary hp0 hp1
      (cantorDiagBlockResolvent p lam (cantorRootSplitVec p))
    v₀ ≠ 0 ∧ cantorLimitOp p v₀ = (lam : ℂ) • v₀ := by
  set W := cantorBranchUnitary hp0 hp1
  set b := cantorRootSplitVec p
  set x₀ := cantorDiagBlockResolvent p lam b
  dsimp only
  obtain ⟨hright, _⟩ := cantorDiagBlockResolvent_mul hp0 hp1 hlam
  have hright_b : (algebraMap ℂ _ (lam : ℂ) - cantorDiagBlockOp p) x₀ = b := by
    simpa only [ContinuousLinearMap.comp_apply, one_apply_eq_self, x₀] using
      DFunLike.congr_fun hright b
  have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero] at hright_b
    exact cantorRootSplitVec_ne_zero hp0.le hp1.le hright_b.symm
  have hv₀_ne : W x₀ ≠ 0 := fun h0 ↦ hx₀_ne (W.map_eq_zero_iff.mp h0)
  have hinner : ⟪b, x₀⟫_ℂ = 1 := by
    rw [inner_cantorRootSplitVec_cantorDiagBlockResolvent hp0 hp1, hsum]
  have hDx₀ : cantorDiagBlockOp p x₀ + ⟪b, x₀⟫_ℂ • b = (lam : ℂ) • x₀ := by
    rw [hinner, one_smul, ← hright_b, Algebra.algebraMap_eq_smul_one, sub_apply, smul_apply,
      one_apply_eq_self]
    abel
  have hKv₀ : cantorLimitOp p (W x₀) = (lam : ℂ) • W x₀ := by
    apply W.symm.injective
    rw [cantorLimitOp_apply_eq_unitary_diag_add_proj hp0 hp1 x₀, hDx₀, map_smul,
      W.symm_apply_apply]
  exact ⟨hv₀_ne, hKv₀⟩

/-- Birman-Schwinger scalar resolvent characterization of eigenvalues above `α L`:
for `0 < p < 1` and `lam > cantorMaxBranchParam p * topEigenvalue (cantorLimitOp p)`, `lam` is an
eigenvalue of `cantorLimitOp p` if and only if
`m(lam / p) + m(lam / (1 - p)) = 1`. -/
theorem hasEigenvalue_cantorLimitOp_iff_resolvent_sum_eq_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {lam : ℝ} (hlam : cantorMaxBranchParam p * topEigenvalue (cantorLimitOp p) < lam) :
    Module.End.HasEigenvalue (cantorLimitOp p : Module.End ℂ (CantorL2 p)) (lam : ℂ) ↔
      cantorRootResolvent p ((lam / p : ℝ) : ℂ) +
        cantorRootResolvent p ((lam / (1 - p) : ℝ) : ℂ) = 1 := by
  constructor
  · intro heig
    obtain ⟨u, hu⟩ := heig.exists_hasEigenvector
    have hu_eq : cantorLimitOp p u = (lam : ℂ) • u := hu.apply_eq_smul
    have hu_ne : u ≠ 0 := hu.2
    set x := (cantorBranchUnitary hp0 hp1).symm u
    have hx_ne : x ≠ 0 := fun h0 ↦
      hu_ne ((cantorBranchUnitary hp0 hp1).symm.map_eq_zero_iff.mp h0)
    have hx_smul : x = ⟪cantorRootSplitVec p, x⟫_ℂ •
        cantorDiagBlockResolvent p lam (cantorRootSplitVec p) :=
      eigenvector_block_eq_smul_resolvent hp0 hp1 hlam hu_eq
    have hbx_ne : ⟪cantorRootSplitVec p, x⟫_ℂ ≠ 0 := fun h0 ↦ by
      rw [h0, zero_smul] at hx_smul
      exact hx_ne hx_smul
    have hpair : ⟪cantorRootSplitVec p, x⟫_ℂ * 1 =
        ⟪cantorRootSplitVec p, x⟫_ℂ *
          ⟪cantorRootSplitVec p, cantorDiagBlockResolvent p lam (cantorRootSplitVec p)⟫_ℂ := by
      rw [mul_one, ← inner_smul_right, ← hx_smul]
    have h1 := (mul_left_cancel₀ hbx_ne hpair).symm
    rwa [inner_cantorRootSplitVec_cantorDiagBlockResolvent hp0 hp1] at h1
  · intro hsum
    obtain ⟨hv₀_ne, hKv₀⟩ := build_eigenvector_of_resolvent_sum_eq_one hp0 hp1 hlam hsum
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr hKv₀, hv₀_ne⟩

/-- Simplicity (`finrank = 1`) of every eigenvalue `lam > α L` of `cantorLimitOp p`
(`0 < p < 1`). -/
theorem finrank_eigenspace_cantorLimitOp_eq_one_of_gt {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {lam : ℝ} (hlam : cantorMaxBranchParam p * topEigenvalue (cantorLimitOp p) < lam)
    (heig : Module.End.HasEigenvalue (cantorLimitOp p : Module.End ℂ (CantorL2 p)) (lam : ℂ)) :
    Module.finrank ℂ
      (Module.End.eigenspace (cantorLimitOp p : Module.End ℂ (CantorL2 p)) (lam : ℂ)) = 1 := by
  have hsum := (hasEigenvalue_cantorLimitOp_iff_resolvent_sum_eq_one hp0 hp1 hlam).mp heig
  obtain ⟨hv₀_ne, hKv₀⟩ := build_eigenvector_of_resolvent_sum_eq_one hp0 hp1 hlam hsum
  set v₀ : CantorL2 p := cantorBranchUnitary hp0 hp1
    (cantorDiagBlockResolvent p lam (cantorRootSplitVec p))
  have heq_span : Module.End.eigenspace (cantorLimitOp p : Module.End ℂ (CantorL2 p)) (lam : ℂ) =
      Submodule.span ℂ {v₀} := by
    apply le_antisymm
    · intro u hu
      rw [Module.End.mem_eigenspace_iff] at hu
      have hx := eigenvector_block_eq_smul_resolvent hp0 hp1 hlam hu
      have hu_eq : u = ⟪cantorRootSplitVec p, (cantorBranchUnitary hp0 hp1).symm u⟫_ℂ • v₀ := by
        conv_lhs => rw [← (cantorBranchUnitary hp0 hp1).apply_symm_apply u, hx, map_smul]
      rw [hu_eq, Submodule.mem_span_singleton]
      exact ⟨_, rfl⟩
    · rw [Submodule.span_singleton_le_iff_mem, Module.End.mem_eigenspace_iff]
      exact hKv₀
  rw [heq_span]
  exact finrank_span_singleton hv₀_ne

/-- Strict gap `cantorMaxBranchParam p * topEigenvalue (cantorLimitOp p) <
topEigenvalue (cantorLimitOp p)` for `0 < p < 1`. -/
theorem cantorMaxBranchParam_mul_topEigenvalue_lt_topEigenvalue {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) :
    cantorMaxBranchParam p * topEigenvalue (cantorLimitOp p) <
      topEigenvalue (cantorLimitOp p) := by
  calc cantorMaxBranchParam p * topEigenvalue (cantorLimitOp p)
      < 1 * topEigenvalue (cantorLimitOp p) :=
        mul_lt_mul_of_pos_right (cantorMaxBranchParam_lt_one hp0 hp1)
          (topEigenvalue_cantorLimitOp_pos hp0 hp1)
    _ = topEigenvalue (cantorLimitOp p) := one_mul _

/-- The top eigenvalue `L = topEigenvalue (cantorLimitOp p)` satisfies the scalar resolvent
equation `m(L / p) + m(L / (1 - p)) = 1` (`0 < p < 1`). -/
theorem cantorRootResolvent_topEigenvalue_sum_eq_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    cantorRootResolvent p ((topEigenvalue (cantorLimitOp p) / p : ℝ) : ℂ) +
      cantorRootResolvent p ((topEigenvalue (cantorLimitOp p) / (1 - p) : ℝ) : ℂ) = 1 :=
  (hasEigenvalue_cantorLimitOp_iff_resolvent_sum_eq_one hp0 hp1
    (cantorMaxBranchParam_mul_topEigenvalue_lt_topEigenvalue hp0 hp1)).mp
    (hasEigenvalue_topEigenvalue (isCompactOperator_cantorLimitOp hp0 hp1)
      (isPositive_cantorLimitOp hp0 hp1))

/-- Every real root `lam > α L` of `m(lam / p) + m(lam / (1 - p)) = 1` satisfies
`lam ≤ topEigenvalue (cantorLimitOp p)` (`0 < p < 1`). -/
theorem le_topEigenvalue_cantorLimitOp_of_resolvent_sum_eq_one {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) {lam : ℝ}
    (hlam : cantorMaxBranchParam p * topEigenvalue (cantorLimitOp p) < lam)
    (hsum : cantorRootResolvent p ((lam / p : ℝ) : ℂ) +
      cantorRootResolvent p ((lam / (1 - p) : ℝ) : ℂ) = 1) :
    lam ≤ topEigenvalue (cantorLimitOp p) :=
  le_topEigenvalue_of_hasEigenvalue (isCompactOperator_cantorLimitOp hp0 hp1)
    (isPositive_cantorLimitOp hp0 hp1)
    ((hasEigenvalue_cantorLimitOp_iff_resolvent_sum_eq_one hp0 hp1 hlam).mpr hsum)

/-- `topEigenvalue (cantorLimitOp p)` is the greatest real number above `α L` satisfying
`m(lam / p) + m(lam / (1 - p)) = 1` (`0 < p < 1`). -/
theorem isGreatest_topEigenvalue_resolvent_sum_eq_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    IsGreatest
      {lam : ℝ | cantorMaxBranchParam p * topEigenvalue (cantorLimitOp p) < lam ∧
        cantorRootResolvent p ((lam / p : ℝ) : ℂ) +
          cantorRootResolvent p ((lam / (1 - p) : ℝ) : ℂ) = 1}
      (topEigenvalue (cantorLimitOp p)) :=
  ⟨⟨cantorMaxBranchParam_mul_topEigenvalue_lt_topEigenvalue hp0 hp1,
    cantorRootResolvent_topEigenvalue_sum_eq_one hp0 hp1⟩,
    fun _ ⟨hlam, hsum⟩ ↦ le_topEigenvalue_cantorLimitOp_of_resolvent_sum_eq_one hp0 hp1 hlam hsum⟩

/-- Simplicity (`finrank = 1`) of the top eigenvalue `topEigenvalue (cantorLimitOp p)`
(`0 < p < 1`). -/
theorem finrank_eigenspace_topEigenvalue_cantorLimitOp {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Module.finrank ℂ
      (Module.End.eigenspace (cantorLimitOp p : Module.End ℂ (CantorL2 p))
        (topEigenvalue (cantorLimitOp p) : ℂ)) = 1 :=
  finrank_eigenspace_cantorLimitOp_eq_one_of_gt hp0 hp1
    (cantorMaxBranchParam_mul_topEigenvalue_lt_topEigenvalue hp0 hp1)
    (hasEigenvalue_topEigenvalue (isCompactOperator_cantorLimitOp hp0 hp1)
      (isPositive_cantorLimitOp hp0 hp1))

end TopEigenvalueCharacterization

end Papers.arxiv_2604_04257
