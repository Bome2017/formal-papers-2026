module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amandip Sangha, "Recovering Riemannian
   Geometry from Diffusion", arXiv:2601.17166, https://arxiv.org/abs/2601.17166. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2601_17166.Defs

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.Convex.Slope
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.Midpoint
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Haar.OfBasis
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts
import TauCeti.Probability.Distributions.Gaussian.L2

/-!
# Multidimensional Ornstein–Uhlenbeck Diffusion System

This module constructs a genuine multidimensional diffusion semigroup and smooth first-order
diffusion calculus on `E := EuclideanSpace ℝ (Fin (n + 2))` (`n : ℕ`, so `dim E = n + 2 ≥ 2`)
equipped with the standard Gaussian probability measure `μ := ProbabilityTheory.stdGaussian E`.

## Main declarations

* `Papers.arxiv_2601_17166.isSmoothPositiveMeasure_stdGaussian`: `stdGaussian E` satisfies
  `IsSmoothPositiveMeasure 𝓘(ℝ, E)`.
* `Papers.arxiv_2601_17166.ouCore`: the smooth algebraic core of `C^∞` functions whose
  iterated Fréchet derivatives of all orders grow at most polynomially.
* `Papers.arxiv_2601_17166.ouSemigroup` and `Papers.arxiv_2601_17166.ouL2Semigroup`: the
  multidimensional Mehler semigroup `(P_t)_{t ≥ 0}` pointwise and as contractions on `L^2(μ)`.
* `Papers.arxiv_2601_17166.ouGenerator`: the Ornstein–Uhlenbeck generator
  `L f x = Δ f x - ⟪x, ∇ f x⟫_ℝ`.
* `Papers.arxiv_2601_17166.ouDiffusionSemigroup`: the `DiffusionSemigroup` instance on
  `EuclideanSpace ℝ (Fin (n + 2))`.
* `Papers.arxiv_2601_17166.ouGamma` and
  `Papers.arxiv_2601_17166.ouFirstOrderDiffusionCalculus`: the `FirstOrderDiffusionCalculus`
  with carré du champ `Γ(f, g)(x) = ⟪∇ f x, ∇ g x⟫_ℝ`.

## Source correspondence

* `main.tex` (`arXiv:2601.17166v1`):
  * Intended-domain witness for Assumptions 2.1–2.2 (`\label{ass:D}` and Section 2.1) on
    `ℝ^{n+2}` (`n + 2 ≥ 2`) with standard Gaussian invariant measure.
-/

public section

open Filter Function MeasureTheory Metric ProbabilityTheory Real Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2601_17166

/-! ### 1. Smooth positivity of the standard Gaussian measure -/

section SmoothPositive

private lemma setLIntegral_addHaar_congr_borel {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (b : Module.Basis ι ℝ E)
    (m₁ : MeasurableSpace E) (hm₁ : m₁ = borel E)
    (m₂ : MeasurableSpace E) (hm₂ : m₂ = borel E) (s : Set E) (f : E → ℝ≥0∞) :
    (let _ := m₁; have : BorelSpace E := ⟨hm₁⟩; ∫⁻ y in s, f y ∂b.addHaar) =
      (let _ := m₂; have : BorelSpace E := ⟨hm₂⟩; ∫⁻ y in s, f y ∂b.addHaar) := by
  subst hm₁ hm₂
  rfl

/-- On `E := EuclideanSpace ℝ (Fin (n + 2))`, the standard Gaussian probability measure
`stdGaussian E` satisfies `IsSmoothPositiveMeasure 𝓘(ℝ, E)`. -/
theorem isSmoothPositiveMeasure_stdGaussian (n : ℕ) :
    IsSmoothPositiveMeasure 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 2)))
      (stdGaussian (EuclideanSpace ℝ (Fin (n + 2)))) := by
  let E := EuclideanSpace ℝ (Fin (n + 2))
  let b := (stdOrthonormalBasis ℝ E).toBasis
  let b' := Module.finBasis ℝ E
  have hdet : b.det b' ≠ 0 := (b.isUnit_det b').ne_zero
  set c : ℝ := |b.det b'|
  have hc_pos : 0 < c := abs_pos.mpr hdet
  have hvol_eq : (volume : Measure E) = ENNReal.ofReal c • b'.addHaar := by
    have hb_vol : b.addHaar = (volume : Measure E) := (stdOrthonormalBasis ℝ E).addHaar_eq_volume
    have hch : b'.addHaar = ENNReal.ofReal |(b.det b')⁻¹| • b.addHaar :=
      Module.Basis.addHaar_eq_smul_of_basis b b'
    rw [hb_vol, abs_inv] at hch
    rw [hch, smul_smul, ← ENNReal.ofReal_mul hc_pos.le, mul_inv_cancel₀ hc_pos.ne',
      ENNReal.ofReal_one, one_smul]
  let d : ℝ := (Fintype.card (Fin (n + 2)) : ℝ)
  let w : E → ℝ := fun x ↦ c * ((2 * π) ^ (-d / 2) * Real.exp (-‖x‖ ^ 2 / 2))
  rw [isSmoothPositiveMeasure_def]
  intro _
  refine ⟨w, ?_, ?_, ?_⟩
  · refine (contMDiff_iff_contDiff.mpr ?_).contMDiffOn
    have hnorm : ContDiff ℝ ∞ (fun x : E ↦ ‖x‖ ^ 2) := by
      have hsq : (fun x : E ↦ ‖x‖ ^ 2) = fun x : E ↦ ⟪x, x⟫_ℝ := by
        ext x
        exact (real_inner_self_eq_norm_sq x).symm
      rw [hsq]
      exact contDiff_id.inner ℝ contDiff_id
    have hexp : ContDiff ℝ ∞ (fun x : E ↦ Real.exp (-‖x‖ ^ 2 / 2)) :=
      ((hnorm.neg).div_const 2).exp
    exact contDiff_const.mul (contDiff_const.mul hexp)
  · intro x _
    dsimp only [w]
    positivity
  · intro s hs _
    rw [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Set.image_id]
    have hdens := TauCeti.Probability.stdGaussian_eq_withDensity (ι := Fin (n + 2))
    rw [hdens, withDensity_apply _ hs, hvol_eq, setLIntegral_smul_measure]
    have hm1 : (TauCeti.extChartAtMeasurableSpaceE (E := E)) = borel E := rfl
    have hm2 : (inferInstance : MeasurableSpace E) = borel E := BorelSpace.measurable_eq
    have hadd := setLIntegral_addHaar_congr_borel b'
      (TauCeti.extChartAtMeasurableSpaceE (E := E)) hm1
      (inferInstance : MeasurableSpace E) hm2 s (fun y ↦ ENNReal.ofReal (w y))
    rw [smul_eq_mul, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hcongr :
        (∫⁻ y in s, ENNReal.ofReal c *
          ENNReal.ofReal ((2 * π) ^ (-d / 2) * Real.exp (-‖y‖ ^ 2 / 2)) ∂b'.addHaar) =
          ∫⁻ y in s, ENNReal.ofReal (w y) ∂b'.addHaar := by
      refine setLIntegral_congr_fun hs fun y _ ↦ ?_
      dsimp only [w]
      rw [← ENNReal.ofReal_mul hc_pos.le]
    rw [hcongr]
    simpa only [PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq] using hadd.symm

end SmoothPositive

/-! ### 2. Smooth polynomial-growth core `ouCore` -/

section SmoothCore

variable {n : ℕ}

/-- Ambient multidimensional Euclidean state space `ℝ^{n+2}` (`d = n + 2 ≥ 2`). -/
abbrev OUSpace (n : ℕ) : Type := EuclideanSpace ℝ (Fin (n + 2))

/-- Standard Gaussian probability measure on `OUSpace n`. -/
abbrev ouMeasure (n : ℕ) : Measure (OUSpace n) :=
  stdGaussian (OUSpace n)

private lemma polyBound_integrable (n N : ℕ) :
    Integrable (fun x : OUSpace n ↦ (1 + ‖x‖) ^ N) (ouMeasure n) := by
  have hmem : MemLp (fun x : OUSpace n ↦ ‖x‖) (N : ℝ≥0∞) (ouMeasure n) := by
    simpa using (IsGaussian.memLp_id (μ := ouMeasure n) (p := (N : ℝ≥0∞)) (by simp)).norm
  have hadd : MemLp (fun x : OUSpace n ↦ 1 + ‖x‖) (N : ℝ≥0∞) (ouMeasure n) :=
    (memLp_const (1 : ℝ)).add hmem
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · have hpow := hadd.integrable_norm_rpow (p := (N : ℝ≥0∞)) (by simp [hN]) (by simp)
    refine hpow.congr (ae_of_all _ fun x ↦ ?_)
    have hx : 0 ≤ 1 + ‖x‖ := by positivity
    simp [Real.norm_of_nonneg hx, Real.rpow_natCast]

private lemma polyBound_memLp (n N : ℕ) (p : ℝ≥0∞) (hp : p ≠ (∞ : ℝ≥0∞)) :
    MemLp (fun x : OUSpace n ↦ (1 + ‖x‖) ^ N) p (ouMeasure n) := by
  have hmem : MemLp (fun x : OUSpace n ↦ ‖x‖) ((N : ℝ≥0∞) * p) (ouMeasure n) := by
    simpa using (IsGaussian.memLp_id (μ := ouMeasure n)
      (p := (N : ℝ≥0∞) * p) (ENNReal.mul_ne_top (by simp) hp)).norm
  have hadd : MemLp (fun x : OUSpace n ↦ 1 + ‖x‖) ((N : ℝ≥0∞) * p) (ouMeasure n) :=
    (memLp_const (1 : ℝ)).add hmem
  rcases eq_or_ne N 0 with rfl | hN
  · simpa using memLp_const (1 : ℝ)
  · rcases eq_or_ne p 0 with rfl | hp0
    · exact memLp_zero_iff_aestronglyMeasurable.mpr (by fun_prop)
    · have hsub : AEStronglyMeasurable (fun x : OUSpace n ↦ (1 + ‖x‖) ^ N) (ouMeasure n) :=
        by fun_prop
      have hnp_ne : (N : ℝ≥0∞) * p ≠ (∞ : ℝ≥0∞) := ENNReal.mul_ne_top (by simp) hp
      have hnp_0 : (N : ℝ≥0∞) * p ≠ 0 := mul_ne_zero (by simp [hN]) hp0
      have hint_np :
          Integrable (fun x : OUSpace n ↦ (1 + ‖x‖) ^ ((N : ℝ) * p.toReal)) (ouMeasure n) := by
        have h' := hadd.integrable_norm_rpow (p := (N : ℝ≥0∞) * p) hnp_0 hnp_ne
        refine h'.congr (ae_of_all _ fun x ↦ ?_)
        have hx : 0 ≤ 1 + ‖x‖ := by positivity
        dsimp only
        rw [Real.norm_of_nonneg hx, ENNReal.toReal_mul, ENNReal.toReal_natCast]
      rw [← integrable_norm_rpow_iff hsub hp0 hp]
      refine hint_np.congr (ae_of_all _ fun x ↦ ?_)
      have hx : 0 ≤ 1 + ‖x‖ := by positivity
      dsimp only
      rw [Real.norm_of_nonneg (pow_nonneg hx N), ← Real.rpow_natCast (1 + ‖x‖) N,
        ← Real.rpow_mul hx]

/-- The smooth polynomial-growth core `ouCore`: functions `f : OUSpace n → ℝ` of class `C^∞`
whose iterated Fréchet derivatives of all orders grow at most polynomially. -/
def ouCore (n : ℕ) : Set (OUSpace n → ℝ) :=
  { f : OUSpace n → ℝ |
    ContDiff ℝ ∞ f ∧
      ∀ k : ℕ, ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧
        ∀ x : OUSpace n, ‖iteratedFDeriv ℝ k f x‖ ≤ C * (1 + ‖x‖) ^ N }

/-- Membership characterization for `ouCore`. -/
theorem mem_ouCore_iff {f : OUSpace n → ℝ} :
    f ∈ ouCore n ↔
      ContDiff ℝ ∞ f ∧
        ∀ k : ℕ, ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧
          ∀ x : OUSpace n, ‖iteratedFDeriv ℝ k f x‖ ≤ C * (1 + ‖x‖) ^ N := by
  rfl

/-- Every function in `ouCore n` is `C^∞` as a map into `ℝ` on the normed model
`𝓘(ℝ, OUSpace n)`. -/
theorem ouCore_contMDiff {f : OUSpace n → ℝ} (hf : f ∈ ouCore n) :
    ContMDiff 𝓘(ℝ, OUSpace n) 𝓘(ℝ) ∞ f :=
  contMDiff_iff_contDiff.mpr hf.1

/-- Every function in `ouCore n` belongs to `L^2(stdGaussian (OUSpace n))`. -/
theorem ouCore_memLp {f : OUSpace n → ℝ} (hf : f ∈ ouCore n) :
    MemLp f 2 (ouMeasure n) := by
  obtain ⟨C, N, _, hbound⟩ := hf.2 0
  have hpoly : MemLp (fun x : OUSpace n ↦ C * (1 + ‖x‖) ^ N) 2 (ouMeasure n) :=
    (polyBound_memLp n N 2 (by simp)).const_smul C
  refine hpoly.mono hf.1.continuous.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  have h0 := hbound x
  rw [norm_iteratedFDeriv_zero] at h0
  exact h0.trans (le_abs_self _)

/-- Every compactly supported `C^∞` function belongs to `ouCore n`. -/
theorem cc_mem_ouCore {f : OUSpace n → ℝ} (hf : ContMDiff 𝓘(ℝ, OUSpace n) 𝓘(ℝ) ∞ f)
    (hfc : HasCompactSupport f) : f ∈ ouCore n := by
  have hf_diff : ContDiff ℝ ∞ f := contMDiff_iff_contDiff.mp hf
  refine ⟨hf_diff, fun k ↦ ?_⟩
  have hcont : Continuous (fun x : OUSpace n ↦ ‖iteratedFDeriv ℝ k f x‖) :=
    (hf_diff.continuous_iteratedFDeriv (mod_cast le_top)).norm
  have hcpct : HasCompactSupport (fun x : OUSpace n ↦ ‖iteratedFDeriv ℝ k f x‖) := by
    refine HasCompactSupport.of_support_subset_isCompact hfc.isCompact fun x hx ↦ ?_
    have hsupp : x ∈ support (iteratedFDeriv ℝ k f) := by
      simpa [Function.mem_support] using hx
    exact support_iteratedFDeriv_subset k hsupp
  obtain ⟨C, hC⟩ := hcont.bounded_above_of_compact_support hcpct
  refine ⟨max C 0, 0, le_max_right _ _, fun x ↦ ?_⟩
  have hx : ‖iteratedFDeriv ℝ k f x‖ ≤ max C 0 := by
    refine (le_trans ?_ (le_max_left C 0))
    simpa only [Real.norm_eq_abs, abs_norm] using hC x
  simpa using hx

/-- Closure of `ouCore n` under addition. -/
theorem ouCore_add {f g : OUSpace n → ℝ} (hf : f ∈ ouCore n) (hg : g ∈ ouCore n) :
    f + g ∈ ouCore n := by
  refine ⟨hf.1.add hg.1, fun k ↦ ?_⟩
  obtain ⟨Cf, Nf, hCf, hbf⟩ := hf.2 k
  obtain ⟨Cg, Ng, hCg, hbg⟩ := hg.2 k
  refine ⟨Cf + Cg, max Nf Ng, add_nonneg hCf hCg, fun x ↦ ?_⟩
  have hf_le : ‖iteratedFDeriv ℝ k f x‖ ≤ Cf * (1 + ‖x‖) ^ max Nf Ng := by
    refine (hbf x).trans (mul_le_mul_of_nonneg_left ?_ hCf)
    exact pow_le_pow_right₀ (by linarith [norm_nonneg x]) (le_max_left _ _)
  have hg_le : ‖iteratedFDeriv ℝ k g x‖ ≤ Cg * (1 + ‖x‖) ^ max Nf Ng := by
    refine (hbg x).trans (mul_le_mul_of_nonneg_left ?_ hCg)
    exact pow_le_pow_right₀ (by linarith [norm_nonneg x]) (le_max_right _ _)
  have hadd : iteratedFDeriv ℝ k (f + g) x =
      iteratedFDeriv ℝ k f x + iteratedFDeriv ℝ k g x :=
    iteratedFDeriv_add_apply (hf.1.contDiffAt.of_le (mod_cast le_top))
      (hg.1.contDiffAt.of_le (mod_cast le_top))
  rw [hadd]
  calc ‖iteratedFDeriv ℝ k f x + iteratedFDeriv ℝ k g x‖
      ≤ ‖iteratedFDeriv ℝ k f x‖ + ‖iteratedFDeriv ℝ k g x‖ := norm_add_le _ _
    _ ≤ Cf * (1 + ‖x‖) ^ max Nf Ng + Cg * (1 + ‖x‖) ^ max Nf Ng := add_le_add hf_le hg_le
    _ = (Cf + Cg) * (1 + ‖x‖) ^ max Nf Ng := by ring

/-- Closure of `ouCore n` under scalar multiplication. -/
theorem ouCore_smul (c : ℝ) {f : OUSpace n → ℝ} (hf : f ∈ ouCore n) :
    c • f ∈ ouCore n := by
  refine ⟨hf.1.const_smul c, fun k ↦ ?_⟩
  obtain ⟨C, N, hC, hbf⟩ := hf.2 k
  refine ⟨|c| * C, N, mul_nonneg (abs_nonneg c) hC, fun x ↦ ?_⟩
  have hsmul : iteratedFDeriv ℝ k (c • f) x = c • iteratedFDeriv ℝ k f x :=
    iteratedFDeriv_const_smul_apply (hf.1.contDiffAt.of_le (mod_cast le_top))
  rw [hsmul, norm_smul, Real.norm_eq_abs]
  calc |c| * ‖iteratedFDeriv ℝ k f x‖ ≤ |c| * (C * (1 + ‖x‖) ^ N) :=
        mul_le_mul_of_nonneg_left (hbf x) (abs_nonneg c)
    _ = |c| * C * (1 + ‖x‖) ^ N := by ring

/-- Closure of `ouCore n` under pointwise multiplication. -/
theorem ouCore_mul {f g : OUSpace n → ℝ} (hf : f ∈ ouCore n) (hg : g ∈ ouCore n) :
    f * g ∈ ouCore n := by
  classical
  refine ⟨hf.1.mul hg.1, fun k ↦ ?_⟩
  choose Cf Nf hCf hbf using hf.2
  choose Cg Ng hCg hbg using hg.2
  let M : ℕ := ∑ i ∈ Finset.range (k + 1), max (Nf i) (Ng (k - i))
  let C : ℝ :=
    ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * Cf i * Cg (k - i)
  have hC : 0 ≤ C := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hCf i)) (hCg (k - i))
  refine ⟨C, 2 * M, hC, fun x ↦ ?_⟩
  have hleib := norm_iteratedFDeriv_mul_le (hf.1.of_le (mod_cast le_top))
    (hg.1.of_le (mod_cast le_top)) x (le_rfl : (k : ℕ∞ω) ≤ k)
  change ‖iteratedFDeriv ℝ k (f * g) x‖ ≤ C * (1 + ‖x‖) ^ (2 * M)
  refine hleib.trans ?_
  have hx1 : 1 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
  calc ∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (k - i) g x‖
      ≤ ∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℝ) * (Cf i * (1 + ‖x‖) ^ Nf i) * (Cg (k - i) * (1 + ‖x‖) ^ Ng (k - i)) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have h1 : 0 ≤ (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ := by positivity
        have h2 : 0 ≤ Cg (k - i) * (1 + ‖x‖) ^ Ng (k - i) :=
          mul_nonneg (hCg _) (pow_nonneg (by positivity) _)
        calc (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (k - i) g x‖
            ≤ (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ * (Cg (k - i) * (1 + ‖x‖) ^ Ng (k - i)) :=
              mul_le_mul_of_nonneg_left (hbg (k - i) x) h1
          _ ≤ (k.choose i : ℝ) * (Cf i * (1 + ‖x‖) ^ Nf i) *
              (Cg (k - i) * (1 + ‖x‖) ^ Ng (k - i)) := by
              refine mul_le_mul_of_nonneg_right ?_ h2
              exact mul_le_mul_of_nonneg_left (hbf i x) (Nat.cast_nonneg _)
    _ ≤ ∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℝ) * Cf i * Cg (k - i) * (1 + ‖x‖) ^ (2 * M) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hNi : Nf i ≤ M :=
          (le_max_left (Nf i) (Ng (k - i))).trans
            (Finset.single_le_sum (f := fun j ↦ max (Nf j) (Ng (k - j)))
              (fun j _ ↦ Nat.zero_le _) hi)
        have hNj : Ng (k - i) ≤ M :=
          (le_max_right (Nf i) (Ng (k - i))).trans
            (Finset.single_le_sum (f := fun j ↦ max (Nf j) (Ng (k - j)))
              (fun j _ ↦ Nat.zero_le _) hi)
        have hpow : (1 + ‖x‖) ^ Nf i * (1 + ‖x‖) ^ Ng (k - i) ≤ (1 + ‖x‖) ^ (2 * M) := by
          rw [← pow_add]
          exact pow_le_pow_right₀ hx1 (by omega)
        calc (k.choose i : ℝ) * (Cf i * (1 + ‖x‖) ^ Nf i) *
              (Cg (k - i) * (1 + ‖x‖) ^ Ng (k - i))
            = (k.choose i : ℝ) * Cf i * Cg (k - i) *
              ((1 + ‖x‖) ^ Nf i * (1 + ‖x‖) ^ Ng (k - i)) := by ring
          _ ≤ (k.choose i : ℝ) * Cf i * Cg (k - i) * (1 + ‖x‖) ^ (2 * M) :=
              mul_le_mul_of_nonneg_left hpow
                (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hCf i)) (hCg _))
    _ = C * (1 + ‖x‖) ^ (2 * M) := by rw [← Finset.sum_mul]

/-- Uniform approximation of continuous compactly supported functions by `ouCore n`. -/
theorem ouCore_dense_cc {f : OUSpace n → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ ouCore n, Continuous g ∧ HasCompactSupport g ∧ ∀ x, |g x - f x| < ε := by
  obtain ⟨g, hg_diff, hg_approx, hg_supp⟩ :=
    hf.exists_contDiff_approx (⊤ : ℕ∞) continuous_const fun _ ↦ hε
  have hg_cpct : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact hfc.isCompact (hg_supp.trans (subset_tsupport f))
  have hg_core : g ∈ ouCore n := cc_mem_ouCore (contMDiff_iff_contDiff.mpr hg_diff) hg_cpct
  refine ⟨g, hg_core, hg_diff.continuous, hg_cpct, fun x ↦ ?_⟩
  simpa [Real.dist_eq] using hg_approx x

/-- Density of `ouCore n` in `L^2(stdGaussian (OUSpace n))`. -/
theorem ouCore_dense_l2 (n : ℕ) :
    Dense (Set.range fun f : ouCore n ↦ (ouCore_memLp f.2).toLp f.1) := by
  rw [Metric.dense_iff]
  intro u r hr
  have hu : MemLp (u : OUSpace n → ℝ) 2 (ouMeasure n) := Lp.memLp u
  have hr2 : ENNReal.ofReal (r / 2) ≠ 0 := by
    simp [ENNReal.ofReal_eq_zero, half_pos hr]
  obtain ⟨f, hfc, hf_norm, hf_cont, hf_mem⟩ :=
    hu.exists_hasCompactSupport_eLpNorm_sub_le (by simp) hr2
  obtain ⟨g, hg_core, hg_cont, hg_cpct, hg_approx⟩ :=
    ouCore_dense_cc hf_cont hfc (by linarith : 0 < r / 4)
  have hg_mem : MemLp g 2 (ouMeasure n) := ouCore_memLp hg_core
  refine ⟨hg_mem.toLp g, ?_, ⟨⟨g, hg_core⟩, rfl⟩⟩
  rw [mem_ball, dist_comm, dist_eq_norm]
  have huf : ‖u - hf_mem.toLp f‖ ≤ r / 2 := by
    have heq : ‖u - hf_mem.toLp f‖ =
        (eLpNorm ((u : OUSpace n → ℝ) - f) 2 (ouMeasure n)).toReal := by
      rw [Lp.norm_def]
      congr 1
      refine eLpNorm_congr_ae ?_
      filter_upwards [Lp.coeFn_sub u (hf_mem.toLp f), hf_mem.coeFn_toLp] with x h1 h2
      rw [h1]
      simp [h2]
    rw [heq]
    have hne : eLpNorm ((u : OUSpace n → ℝ) - f) 2 (ouMeasure n) ≠ (∞ : ℝ≥0∞) :=
      (hu.sub hf_mem).eLpNorm_ne_top
    exact (ENNReal.toReal_le_toReal hne ENNReal.ofReal_ne_top).mpr hf_norm
      |>.trans_eq (ENNReal.toReal_ofReal (half_pos hr).le)
  have hfg : ‖hf_mem.toLp f - hg_mem.toLp g‖ < r / 2 := by
    have hnorm_le : ‖hf_mem.toLp f - hg_mem.toLp g‖ ≤ r / 4 := by
      have hsq : ‖hf_mem.toLp f - hg_mem.toLp g‖ ^ 2 ≤ (r / 4) ^ 2 := by
        rw [← Lp.integral_norm_sq_eq_norm_sq]
        calc ∫ x, ‖(hf_mem.toLp f - hg_mem.toLp g) x‖ ^ 2 ∂ouMeasure n
            = ∫ x, (f x - g x) ^ 2 ∂ouMeasure n := by
              refine integral_congr_ae ?_
              filter_upwards [Lp.coeFn_sub (hf_mem.toLp f) (hg_mem.toLp g),
                hf_mem.coeFn_toLp, hg_mem.coeFn_toLp] with x h1 h2 h3
              rw [h1, Pi.sub_apply, h2, h3, Real.norm_eq_abs, sq_abs]
          _ ≤ ∫ _x, (r / 4) ^ 2 ∂ouMeasure n := by
              refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
                (integrable_const _) (ae_of_all _ fun x ↦ ?_)
              have hax : |f x - g x| ≤ r / 4 := by
                rw [abs_sub_comm]
                exact (hg_approx x).le
              nlinarith [sq_abs (f x - g x), abs_nonneg (f x - g x)]
          _ = (r / 4) ^ 2 := by simp
      nlinarith [norm_nonneg (hf_mem.toLp f - hg_mem.toLp g)]
    linarith
  calc ‖u - hg_mem.toLp g‖ ≤ ‖u - hf_mem.toLp f‖ + ‖hf_mem.toLp f - hg_mem.toLp g‖ := by
        simpa [sub_add_sub_cancel] using
          norm_add_le (u - hf_mem.toLp f) (hf_mem.toLp f - hg_mem.toLp g)
    _ < r / 2 + r / 2 := add_lt_add_of_le_of_lt huf hfg
    _ = r := add_halves r

end SmoothCore

/-! ### 3. Multidimensional Mehler semigroup and joint Gaussian invariance -/

section MehlerSemigroup

variable {n : ℕ}

private def mehlerCLM (t : ℝ) : OUSpace n × OUSpace n →L[ℝ] OUSpace n :=
  Real.exp (-t) • ContinuousLinearMap.fst ℝ (OUSpace n) (OUSpace n) +
    Real.sqrt (1 - Real.exp (-2 * t)) • ContinuousLinearMap.snd ℝ (OUSpace n) (OUSpace n)

private lemma mehlerCLM_apply (t : ℝ) (p : OUSpace n × OUSpace n) :
    mehlerCLM t p = Real.exp (-t) • p.1 + Real.sqrt (1 - Real.exp (-2 * t)) • p.2 :=
  rfl

private def mehlerPairCLM (t : ℝ) : OUSpace n × OUSpace n →L[ℝ] OUSpace n × OUSpace n :=
  (ContinuousLinearMap.fst ℝ (OUSpace n) (OUSpace n)).prod (mehlerCLM t)

private lemma mehlerPairCLM_apply (t : ℝ) (p : OUSpace n × OUSpace n) :
    mehlerPairCLM t p = (p.1, mehlerCLM t p) :=
  rfl

private lemma one_sub_exp_neg_two_mul_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ 1 - Real.exp (-2 * t) := by
  have h : -2 * t ≤ 0 := by linarith
  linarith [Real.exp_le_one_iff.mpr h]

private lemma exp_sq_add_sqrt_sq {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t) ^ 2 + (Real.sqrt (1 - Real.exp (-2 * t))) ^ 2 = 1 := by
  rw [Real.sq_sqrt (one_sub_exp_neg_two_mul_nonneg ht), sq, ← Real.exp_add]
  have : -t + -t = -2 * t := by ring
  rw [this]
  ring

private lemma map_mehlerCLM_stdGaussian {t : ℝ} (ht : 0 ≤ t) :
    ((ouMeasure n).prod (ouMeasure n)).map (mehlerCLM t) = ouMeasure n := by
  refine Measure.ext_of_charFunDual ?_
  ext L
  rw [charFunDual_map, charFunDual_prod]
  have h1 : (L.comp (mehlerCLM (n := n) t)).comp (.inl ℝ (OUSpace n) (OUSpace n)) =
      Real.exp (-t) • L := by
    ext x
    simp [mehlerCLM]
  have h2 : (L.comp (mehlerCLM (n := n) t)).comp (.inr ℝ (OUSpace n) (OUSpace n)) =
      Real.sqrt (1 - Real.exp (-2 * t)) • L := by
    ext y
    simp [mehlerCLM]
  rw [h1, h2, charFunDual_stdGaussian, charFunDual_stdGaussian, charFunDual_stdGaussian,
    ← Complex.exp_add]
  congr 1
  simp only [norm_smul, Real.norm_eq_abs]
  have hsum : Real.exp (-t) ^ 2 + Real.sqrt (1 - Real.exp (-2 * t)) ^ 2 = 1 :=
    exp_sq_add_sqrt_sq ht
  have hsq1 : (|Real.exp (-t)| * ‖L‖) ^ 2 = Real.exp (-t) ^ 2 * ‖L‖ ^ 2 := by
    rw [mul_pow, sq_abs]
  have hsq2 : (|Real.sqrt (1 - Real.exp (↑(Int.negSucc 1) * t))| * ‖L‖) ^ 2 =
      Real.sqrt (1 - Real.exp (-2 * t)) ^ 2 * ‖L‖ ^ 2 := by
    rw [mul_pow, sq_abs]
    congr 2
    norm_num
  have hreal : -(|Real.exp (-t)| * ‖L‖) ^ 2 / 2 +
      -(|Real.sqrt (1 - Real.exp (↑(Int.negSucc 1) * t))| * ‖L‖) ^ 2 / 2 = -(‖L‖ ^ 2) / 2 := by
    rw [hsq1, hsq2]
    linear_combination (-(‖L‖ ^ 2) / 2) * hsum
  norm_cast

private lemma map_swap_mehlerPairCLM_stdGaussian {t : ℝ} (ht : 0 ≤ t) :
    (((ouMeasure n).prod (ouMeasure n)).map (mehlerPairCLM t)).map Prod.swap =
      ((ouMeasure n).prod (ouMeasure n)).map (mehlerPairCLM t) := by
  refine Measure.ext_of_charFunDual ?_
  ext L
  let swapCLM : OUSpace n × OUSpace n →L[ℝ] OUSpace n × OUSpace n :=
    (ContinuousLinearMap.snd ℝ (OUSpace n) (OUSpace n)).prod
      (ContinuousLinearMap.fst ℝ (OUSpace n) (OUSpace n))
  have hswap : (Prod.swap : OUSpace n × OUSpace n → OUSpace n × OUSpace n) = swapCLM := rfl
  rw [hswap, charFunDual_map, charFunDual_map, charFunDual_map, charFunDual_prod,
    charFunDual_prod]
  let L₁ : StrongDual ℝ (OUSpace n) := L.comp (.inl ℝ (OUSpace n) (OUSpace n))
  let L₂ : StrongDual ℝ (OUSpace n) := L.comp (.inr ℝ (OUSpace n) (OUSpace n))
  have hL : ∀ x y : OUSpace n, L (x, y) = L₁ x + L₂ y := fun x y ↦ by
    have hsplit : (x, y) =
        ContinuousLinearMap.inl ℝ (OUSpace n) (OUSpace n) x +
          ContinuousLinearMap.inr ℝ (OUSpace n) (OUSpace n) y := by simp
    rw [hsplit, map_add]
    rfl
  have hL1 : ((L.comp swapCLM).comp (mehlerPairCLM t)).comp (.inl ℝ (OUSpace n) (OUSpace n)) =
      L₂ + Real.exp (-t) • L₁ := by
    ext x
    simp [swapCLM, mehlerPairCLM, mehlerCLM, hL, add_comm]
  have hL2 : ((L.comp swapCLM).comp (mehlerPairCLM t)).comp (.inr ℝ (OUSpace n) (OUSpace n)) =
      Real.sqrt (1 - Real.exp (-2 * t)) • L₁ := by
    ext y
    simp [swapCLM, mehlerPairCLM, mehlerCLM, hL]
  have hR1 : (L.comp (mehlerPairCLM t)).comp (.inl ℝ (OUSpace n) (OUSpace n)) =
      L₁ + Real.exp (-t) • L₂ := by
    ext x
    simp [mehlerPairCLM, mehlerCLM, hL]
  have hR2 : (L.comp (mehlerPairCLM t)).comp (.inr ℝ (OUSpace n) (OUSpace n)) =
      Real.sqrt (1 - Real.exp (-2 * t)) • L₂ := by
    ext y
    simp [mehlerPairCLM, mehlerCLM, hL]
  rw [hL1, hL2, hR1, hR2, charFunDual_stdGaussian, charFunDual_stdGaussian,
    charFunDual_stdGaussian, charFunDual_stdGaussian, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [norm_smul, Real.norm_eq_abs]
  have hsum : Real.exp (-t) ^ 2 + Real.sqrt (1 - Real.exp (-2 * t)) ^ 2 = 1 :=
    exp_sq_add_sqrt_sq ht
  have h1 : ‖L₂ + Real.exp (-t) • L₁‖ ^ 2 + Real.sqrt (1 - Real.exp (-2 * t)) ^ 2 * ‖L₁‖ ^ 2 =
      ‖L₁‖ ^ 2 + ‖L₂‖ ^ 2 + 2 * Real.exp (-t) * ⟪(InnerProductSpace.toDual ℝ _).symm L₁,
        (InnerProductSpace.toDual ℝ _).symm L₂⟫_ℝ := by
    let v₁ := (InnerProductSpace.toDual ℝ (OUSpace n)).symm L₁
    let v₂ := (InnerProductSpace.toDual ℝ (OUSpace n)).symm L₂
    have hv : ‖L₂ + Real.exp (-t) • L₁‖ = ‖v₂ + Real.exp (-t) • v₁‖ := by
      rw [← (InnerProductSpace.toDual ℝ (OUSpace n)).symm.norm_map, map_add, map_smul]
    have hv1 : ‖L₁‖ = ‖v₁‖ := (InnerProductSpace.toDual ℝ (OUSpace n)).symm.norm_map L₁ |>.symm
    have hv2 : ‖L₂‖ = ‖v₂‖ := (InnerProductSpace.toDual ℝ (OUSpace n)).symm.norm_map L₂ |>.symm
    rw [hv, hv1, hv2, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_right, real_inner_comm]
    linear_combination (‖v₁‖ ^ 2) * hsum
  have h2 : ‖L₁ + Real.exp (-t) • L₂‖ ^ 2 + Real.sqrt (1 - Real.exp (-2 * t)) ^ 2 * ‖L₂‖ ^ 2 =
      ‖L₁‖ ^ 2 + ‖L₂‖ ^ 2 + 2 * Real.exp (-t) * ⟪(InnerProductSpace.toDual ℝ _).symm L₁,
        (InnerProductSpace.toDual ℝ _).symm L₂⟫_ℝ := by
    let v₁ := (InnerProductSpace.toDual ℝ (OUSpace n)).symm L₁
    let v₂ := (InnerProductSpace.toDual ℝ (OUSpace n)).symm L₂
    have hv : ‖L₁ + Real.exp (-t) • L₂‖ = ‖v₁ + Real.exp (-t) • v₂‖ := by
      rw [← (InnerProductSpace.toDual ℝ (OUSpace n)).symm.norm_map, map_add, map_smul]
    have hv1 : ‖L₁‖ = ‖v₁‖ := (InnerProductSpace.toDual ℝ (OUSpace n)).symm.norm_map L₁ |>.symm
    have hv2 : ‖L₂‖ = ‖v₂‖ := (InnerProductSpace.toDual ℝ (OUSpace n)).symm.norm_map L₂ |>.symm
    rw [hv, hv1, hv2, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_right]
    linear_combination (‖v₂‖ ^ 2) * hsum
  have hneg2 : Real.exp (↑(Int.negSucc 1) * t) = Real.exp (-2 * t) := by
    congr 1
    norm_num
  have hreal : -(‖L₂ + Real.exp (-t) • L₁‖ ^ 2) / 2 +
      -(|Real.sqrt (1 - Real.exp (↑(Int.negSucc 1) * t))| * ‖L₁‖) ^ 2 / 2 =
      -(‖L₁ + Real.exp (-t) • L₂‖ ^ 2) / 2 +
      -(|Real.sqrt (1 - Real.exp (↑(Int.negSucc 1) * t))| * ‖L₂‖) ^ 2 / 2 := by
    rw [hneg2, mul_pow, sq_abs, mul_pow, sq_abs]
    linarith [h1, h2]
  norm_cast

private lemma map_mehlerCLM_comp_stdGaussian {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (((ouMeasure n).prod (ouMeasure n)).map
      (fun p : OUSpace n × OUSpace n ↦
        Real.exp (-t) • (Real.sqrt (1 - Real.exp (-2 * s)) • p.1) +
          Real.sqrt (1 - Real.exp (-2 * t)) • p.2)) =
      ((ouMeasure n).map (fun w : OUSpace n ↦ Real.sqrt (1 - Real.exp (-2 * (s + t))) • w)) := by
  refine Measure.ext_of_charFunDual ?_
  ext L
  let a : ℝ := Real.exp (-t) * Real.sqrt (1 - Real.exp (-2 * s))
  let b : ℝ := Real.sqrt (1 - Real.exp (-2 * t))
  let c : ℝ := Real.sqrt (1 - Real.exp (-2 * (s + t)))
  let T : OUSpace n × OUSpace n →L[ℝ] OUSpace n :=
    a • ContinuousLinearMap.fst ℝ (OUSpace n) (OUSpace n) +
      b • ContinuousLinearMap.snd ℝ (OUSpace n) (OUSpace n)
  let S : OUSpace n →L[ℝ] OUSpace n := c • ContinuousLinearMap.id ℝ (OUSpace n)
  have hT : (fun p : OUSpace n × OUSpace n ↦
      Real.exp (-t) • (Real.sqrt (1 - Real.exp (-2 * s)) • p.1) +
        Real.sqrt (1 - Real.exp (-2 * t)) • p.2) = T := by
    ext ⟨p1, p2⟩ i
    simp [T, a, b, mul_smul]
  have hS : (fun w : OUSpace n ↦ Real.sqrt (1 - Real.exp (-2 * (s + t))) • w) = S := rfl
  rw [hT, hS, charFunDual_map, charFunDual_map, charFunDual_prod]
  have h1 : (L.comp T).comp (.inl ℝ (OUSpace n) (OUSpace n)) = a • L := by
    ext x; simp [T]
  have h2 : (L.comp T).comp (.inr ℝ (OUSpace n) (OUSpace n)) = b • L := by
    ext y; simp [T]
  have h3 : L.comp S = c • L := by
    ext w; simp [S]
  rw [h1, h2, h3, charFunDual_stdGaussian, charFunDual_stdGaussian, charFunDual_stdGaussian,
    ← Complex.exp_add]
  congr 1
  simp only [norm_smul, Real.norm_eq_abs]
  have hsq : a ^ 2 + b ^ 2 = c ^ 2 := by
    dsimp only [a, b, c]
    rw [mul_pow, Real.sq_sqrt (one_sub_exp_neg_two_mul_nonneg hs),
      Real.sq_sqrt (one_sub_exp_neg_two_mul_nonneg ht),
      Real.sq_sqrt (one_sub_exp_neg_two_mul_nonneg (add_nonneg hs ht))]
    have hexp : Real.exp (-2 * (s + t)) = Real.exp (-t) ^ 2 * Real.exp (-2 * s) := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    have h2t : Real.exp (-2 * t) = Real.exp (-t) ^ 2 := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    rw [hexp, h2t]
    ring
  have hreal : -((|a| * ‖L‖) ^ 2) / 2 + -((|b| * ‖L‖) ^ 2) / 2 = -((|c| * ‖L‖) ^ 2) / 2 := by
    have h1 : (|a| * ‖L‖) ^ 2 = a ^ 2 * ‖L‖ ^ 2 := by rw [mul_pow, sq_abs]
    have h2 : (|b| * ‖L‖) ^ 2 = b ^ 2 * ‖L‖ ^ 2 := by rw [mul_pow, sq_abs]
    have h3 : (|c| * ‖L‖) ^ 2 = c ^ 2 * ‖L‖ ^ 2 := by rw [mul_pow, sq_abs]
    rw [h1, h2, h3]
    linear_combination (-(‖L‖ ^ 2) / 2) * hsq
  norm_cast

private lemma sq_integral_le_integral_sq {h : OUSpace n → ℝ} (hh : MemLp h 2 (ouMeasure n)) :
    (∫ y, h y ∂(ouMeasure n)) ^ 2 ≤ ∫ y, h y ^ 2 ∂(ouMeasure n) := by
  set u : Lp ℝ 2 (ouMeasure n) := hh.toLp h
  set one : Lp ℝ 2 (ouMeasure n) :=
    (memLp_const (1 : ℝ) (p := 2) (μ := ouMeasure n)).toLp (fun _ ↦ (1 : ℝ))
  have hcs : |⟪u, one⟫_ℝ| ≤ ‖u‖ * ‖one‖ := abs_real_inner_le_norm u one
  have hinner : ⟪u, one⟫_ℝ = ∫ y, h y ∂(ouMeasure n) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hh.coeFn_toLp,
      (memLp_const (1 : ℝ) (p := 2) (μ := ouMeasure n)).coeFn_toLp] with y hy1 hy2
    change (one : OUSpace n → ℝ) y * (u : OUSpace n → ℝ) y = h y
    rw [hy1, hy2, one_mul]
  have hu2 : ‖u‖ ^ 2 = ∫ y, h y ^ 2 ∂(ouMeasure n) := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [hh.coeFn_toLp] with y hy
    change ‖(u : OUSpace n → ℝ) y‖ ^ 2 = h y ^ 2
    rw [hy, Real.norm_eq_abs, sq_abs]
  have hone2 : ‖one‖ ^ 2 = 1 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    have heq :
        ∫ y, ‖(one : OUSpace n → ℝ) y‖ ^ 2 ∂(ouMeasure n) = ∫ _y, (1 : ℝ) ∂(ouMeasure n) := by
      refine integral_congr_ae ?_
      filter_upwards [(memLp_const (1 : ℝ) (p := 2) (μ := ouMeasure n)).coeFn_toLp] with y hy
      rw [hy]
      norm_num
    rw [heq]
    simp
  have hsq : |⟪u, one⟫_ℝ| ^ 2 ≤ ‖u‖ ^ 2 * ‖one‖ ^ 2 := by
    have h0 : (|⟪u, one⟫_ℝ|) ^ 2 ≤ (‖u‖ * ‖one‖) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hcs 2
    nlinarith [h0]
  rw [hinner, sq_abs, hu2, hone2, mul_one] at hsq
  exact hsq

end MehlerSemigroup

/-! ### 4. The Ornstein–Uhlenbeck semigroup `ouSemigroup` and `L^2` contraction semigroup -/

section OUSemigroupDef

variable {n : ℕ}

/-- Pointwise Ornstein–Uhlenbeck (Mehler) semigroup `(P_t f)(x)` on `OUSpace n`:
`P_t f(x) = ∫ y, f (exp(-t) • x + √(1 - exp(-2t)) • y) ∂stdGaussian`. -/
def ouSemigroup (n : ℕ) (t : ℝ) (f : OUSpace n → ℝ) (x : OUSpace n) : ℝ :=
  ∫ y, f (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • y) ∂(ouMeasure n)

/-- Defining formula for `ouSemigroup`. -/
theorem ouSemigroup_def (n : ℕ) (t : ℝ) (f : OUSpace n → ℝ) :
    ouSemigroup n t f = fun x ↦
      ∫ y, f (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • y) ∂(ouMeasure n) := by
  rfl

/-- Pointwise evaluation of `ouSemigroup`. -/
@[simp]
theorem ouSemigroup_apply (n : ℕ) (t : ℝ) (f : OUSpace n → ℝ) (x : OUSpace n) :
    ouSemigroup n t f x =
      ∫ y, f (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • y) ∂(ouMeasure n) := by
  rfl

/-- At `t = 0`, `ouSemigroup n 0` is the identity operator. -/
@[simp]
theorem ouSemigroup_zero (f : OUSpace n → ℝ) : ouSemigroup n 0 f = f := by
  ext x
  simp [ouSemigroup_apply]

/-- Conservativeness: `ouSemigroup n t 1 = 1`. -/
@[simp]
theorem ouSemigroup_conservative (t : ℝ) :
    ouSemigroup n t (fun _ ↦ 1) = fun _ ↦ 1 := by
  ext x
  simp [ouSemigroup_apply]

/-- Markov property `(D1)`: `0 ≤ f ≤ 1 ⟹ 0 ≤ P_t f ≤ 1` for Borel measurable `f`. -/
theorem ouSemigroup_markov (t : ℝ) {f : OUSpace n → ℝ} (hf : Measurable f)
    (hfb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (x : OUSpace n) :
    0 ≤ ouSemigroup n t f x ∧ ouSemigroup n t f x ≤ 1 := by
  rw [ouSemigroup_apply]
  have hint : Integrable
      (fun y ↦ f (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • y)) (ouMeasure n) := by
    refine (integrable_const (1 : ℝ)).mono' (hf.comp (by fun_prop)).aestronglyMeasurable ?_
    filter_upwards with y
    rw [Real.norm_of_nonneg (hfb _).1]
    exact (hfb _).2
  refine ⟨integral_nonneg fun y ↦ (hfb _).1, ?_⟩
  calc ∫ y, f (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • y) ∂(ouMeasure n)
      ≤ ∫ _y, (1 : ℝ) ∂(ouMeasure n) := integral_mono hint (integrable_const 1) fun y ↦ (hfb _).2
    _ = 1 := by simp

/-- Linearity of `ouSemigroup` on integrable sections. -/
theorem ouSemigroup_add_fun {t : ℝ} {f g : OUSpace n → ℝ}
    (hf : ∀ x, Integrable
      (fun y ↦ f (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • y)) (ouMeasure n))
    (hg : ∀ x, Integrable
      (fun y ↦ g (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • y)) (ouMeasure n)) :
    ouSemigroup n t (f + g) = ouSemigroup n t f + ouSemigroup n t g := by
  ext x
  exact integral_add (hf x) (hg x)

/-- Scalar homogeneity of `ouSemigroup`. -/
theorem ouSemigroup_smul_fun (t c : ℝ) (f : OUSpace n → ℝ) :
    ouSemigroup n t (c • f) = c • ouSemigroup n t f := by
  ext x
  exact integral_smul c _

private lemma ouSemigroup_add_of_bounded_continuous {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    {f : OUSpace n → ℝ} (hf : Continuous f) {C : ℝ} (hC : ∀ y, |f y| ≤ C) :
    ∀ x, ouSemigroup n s (ouSemigroup n t f) x = ouSemigroup n (s + t) f x := by
  let T : OUSpace n × OUSpace n →L[ℝ] OUSpace n :=
    (Real.exp (-t) * Real.sqrt (1 - Real.exp (-2 * s))) •
        ContinuousLinearMap.fst ℝ (OUSpace n) (OUSpace n) +
      Real.sqrt (1 - Real.exp (-2 * t)) •
        ContinuousLinearMap.snd ℝ (OUSpace n) (OUSpace n)
  let S : OUSpace n →L[ℝ] OUSpace n :=
    Real.sqrt (1 - Real.exp (-2 * (s + t))) • ContinuousLinearMap.id ℝ (OUSpace n)
  have hT_eq : (fun p : OUSpace n × OUSpace n ↦
      Real.exp (-t) • (Real.sqrt (1 - Real.exp (-2 * s)) • p.1) +
        Real.sqrt (1 - Real.exp (-2 * t)) • p.2) = T := by
    ext ⟨p1, p2⟩ i
    simp [T, mul_smul]
  have hS_eq : (fun w : OUSpace n ↦ Real.sqrt (1 - Real.exp (-2 * (s + t))) • w) = S := rfl
  have hmap : ((ouMeasure n).prod (ouMeasure n)).map T = (ouMeasure n).map S := by
    rw [← hT_eq, ← hS_eq]
    exact map_mehlerCLM_comp_stdGaussian hs ht
  intro x
  let g : OUSpace n → ℝ := fun z ↦ f (Real.exp (-(s + t)) • x + z)
  have hg_cont : Continuous g := hf.comp (continuous_const.add continuous_id)
  have hsplit : (fun p : OUSpace n × OUSpace n ↦
      f (Real.exp (-t) • (Real.exp (-s) • x + Real.sqrt (1 - Real.exp (-2 * s)) • p.1) +
        Real.sqrt (1 - Real.exp (-2 * t)) • p.2)) = g ∘ T := by
    ext ⟨u, v⟩
    dsimp only [Function.comp_apply, g]
    congr 1
    have hT_uv : T (u, v) =
        Real.exp (-t) • (Real.sqrt (1 - Real.exp (-2 * s)) • u) +
          Real.sqrt (1 - Real.exp (-2 * t)) • v :=
      (congrFun hT_eq (u, v)).symm
    rw [hT_uv, smul_add, smul_smul, ← Real.exp_add, add_assoc]
    have hst_exp : -t + -s = -(s + t) := by ring
    rw [hst_exp]
  have hint_prod : Integrable (fun p : OUSpace n × OUSpace n ↦ g (T p))
      ((ouMeasure n).prod (ouMeasure n)) := by
    refine (integrable_const C).mono' (hg_cont.comp T.continuous).aestronglyMeasurable ?_
    filter_upwards with p
    exact hC _
  have hint_prod' : Integrable (fun p : OUSpace n × OUSpace n ↦
      f (Real.exp (-t) • (Real.exp (-s) • x + Real.sqrt (1 - Real.exp (-2 * s)) • p.1) +
        Real.sqrt (1 - Real.exp (-2 * t)) • p.2)) ((ouMeasure n).prod (ouMeasure n)) := by
    rw [hsplit]
    exact hint_prod
  calc ouSemigroup n s (ouSemigroup n t f) x
      = ∫ u, ∫ v, f (Real.exp (-t) • (Real.exp (-s) • x + Real.sqrt (1 - Real.exp (-2 * s)) • u) +
          Real.sqrt (1 - Real.exp (-2 * t)) • v) ∂(ouMeasure n) ∂(ouMeasure n) := rfl
    _ = ∫ p : OUSpace n × OUSpace n, g (T p) ∂((ouMeasure n).prod (ouMeasure n)) := by
        rw [← integral_prod (fun p ↦ f (Real.exp (-t) • (Real.exp (-s) • x +
            Real.sqrt (1 - Real.exp (-2 * s)) • p.1) + Real.sqrt (1 - Real.exp (-2 * t)) • p.2))
          hint_prod', hsplit]
        rfl
    _ = ∫ z, g z ∂(((ouMeasure n).prod (ouMeasure n)).map T) := by
        rw [integral_map T.continuous.measurable.aemeasurable hg_cont.aestronglyMeasurable]
    _ = ∫ z, g z ∂((ouMeasure n).map S) := by rw [hmap]
    _ = ∫ w, g (S w) ∂(ouMeasure n) :=
        integral_map S.continuous.measurable.aemeasurable hg_cont.aestronglyMeasurable
    _ = ouSemigroup n (s + t) f x := rfl

private lemma integral_sq_ouSemigroup_le {t : ℝ} (ht : 0 ≤ t) {f : OUSpace n → ℝ}
    (hf : MemLp f 2 (ouMeasure n)) :
    MemLp (ouSemigroup n t f) 2 (ouMeasure n) ∧
      ∫ x, (ouSemigroup n t f x) ^ 2 ∂(ouMeasure n) ≤ ∫ x, (f x) ^ 2 ∂(ouMeasure n) := by
  have hmeas_clm : Measurable (mehlerCLM (n := n) t) := (mehlerCLM t).continuous.measurable
  have hmp : MeasurePreserving (mehlerCLM (n := n) t) ((ouMeasure n).prod (ouMeasure n))
      (ouMeasure n) :=
    ⟨hmeas_clm, map_mehlerCLM_stdGaussian ht⟩
  have hcomp_mem : MemLp (f ∘ mehlerCLM (n := n) t) 2 ((ouMeasure n).prod (ouMeasure n)) :=
    hf.comp_measurePreserving hmp
  have hcomp_int : Integrable (f ∘ mehlerCLM (n := n) t) ((ouMeasure n).prod (ouMeasure n)) :=
    hcomp_mem.integrable (by norm_num)
  have hcomp_sq : Integrable (fun p : OUSpace n × OUSpace n ↦ (f (mehlerCLM t p)) ^ 2)
      ((ouMeasure n).prod (ouMeasure n)) := by
    simpa [Function.comp_apply] using hcomp_mem.integrable_sq
  have hleft_int : Integrable (ouSemigroup n t f) (ouMeasure n) := by
    simpa [ouSemigroup_def, mehlerCLM_apply] using hcomp_int.integral_prod_left
  have hsq_left_int := hcomp_sq.integral_prod_left
  have hsec_ae : ∀ᵐ x ∂ouMeasure n,
      Integrable (fun y ↦ f (mehlerCLM t (x, y))) (ouMeasure n) ∧
        Integrable (fun y ↦ (f (mehlerCLM t (x, y))) ^ 2) (ouMeasure n) :=
    (hcomp_int.prod_right_ae).and (hcomp_sq.prod_right_ae)
  have hpt_le : ∀ᵐ x ∂ouMeasure n,
      (ouSemigroup n t f x) ^ 2 ≤ ∫ y, (f (mehlerCLM t (x, y))) ^ 2 ∂(ouMeasure n) := by
    filter_upwards [hsec_ae] with x ⟨hx1, hx2⟩
    have hmem_x : MemLp (fun y ↦ f (mehlerCLM t (x, y))) 2 (ouMeasure n) :=
      (memLp_two_iff_integrable_sq hx1.aestronglyMeasurable).mpr hx2
    simpa [ouSemigroup_apply, mehlerCLM_apply] using sq_integral_le_integral_sq hmem_x
  have hmem : MemLp (ouSemigroup n t f) 2 (ouMeasure n) := by
    rw [memLp_two_iff_integrable_sq hleft_int.aestronglyMeasurable]
    refine hsq_left_int.mono' (hleft_int.aestronglyMeasurable.pow 2) ?_
    filter_upwards [hpt_le] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hx
  refine ⟨hmem, ?_⟩
  calc ∫ x, (ouSemigroup n t f x) ^ 2 ∂(ouMeasure n)
      ≤ ∫ x, ∫ y, (f (mehlerCLM t (x, y))) ^ 2 ∂(ouMeasure n) ∂(ouMeasure n) :=
        integral_mono_ae hmem.integrable_sq hsq_left_int hpt_le
    _ = ∫ p, (f (mehlerCLM t p)) ^ 2 ∂((ouMeasure n).prod (ouMeasure n)) :=
        (integral_prod _ hcomp_sq).symm
    _ = ∫ x, (f x) ^ 2 ∂(ouMeasure n) := by
        have h_ae : AEStronglyMeasurable (fun x : OUSpace n ↦ f x ^ 2)
            (((ouMeasure n).prod (ouMeasure n)).map (mehlerCLM t)) := by
          rw [hmp.map_eq]
          exact hf.integrable_sq.aestronglyMeasurable
        calc ∫ p, f (mehlerCLM t p) ^ 2 ∂((ouMeasure n).prod (ouMeasure n))
            = ∫ x, f x ^ 2 ∂(((ouMeasure n).prod (ouMeasure n)).map (mehlerCLM t)) :=
              (integral_map hmeas_clm.aemeasurable h_ae).symm
          _ = ∫ x, f x ^ 2 ∂(ouMeasure n) := by rw [hmp.map_eq]

private lemma ouSemigroup_memLp {t : ℝ} (ht : 0 ≤ t) {f : OUSpace n → ℝ}
    (hf : MemLp f 2 (ouMeasure n)) : MemLp (ouSemigroup n t f) 2 (ouMeasure n) :=
  (integral_sq_ouSemigroup_le ht hf).1

private lemma norm_toLp_ouSemigroup_le {t : ℝ} (ht : 0 ≤ t) {f : OUSpace n → ℝ}
    (hf : MemLp f 2 (ouMeasure n)) :
    ‖(ouSemigroup_memLp ht hf).toLp (ouSemigroup n t f)‖ ≤ ‖hf.toLp f‖ := by
  have hsq : ‖(ouSemigroup_memLp ht hf).toLp (ouSemigroup n t f)‖ ^ 2 ≤ ‖hf.toLp f‖ ^ 2 := by
    rw [MemLp.norm_toLp_sq, MemLp.norm_toLp_sq]
    simpa only [Real.norm_eq_abs, sq_abs] using (integral_sq_ouSemigroup_le ht hf).2
  nlinarith [norm_nonneg ((ouSemigroup_memLp ht hf).toLp (ouSemigroup n t f)),
    norm_nonneg (hf.toLp f)]

private lemma ouSemigroup_ae_eq_of_ae_eq {t : ℝ} (ht : 0 ≤ t) {f g : OUSpace n → ℝ}
    (hfg : f =ᵐ[ouMeasure n] g) :
    ouSemigroup n t f =ᵐ[ouMeasure n] ouSemigroup n t g := by
  have hmeas_clm : Measurable (mehlerCLM (n := n) t) := (mehlerCLM t).continuous.measurable
  have hmp : MeasurePreserving (mehlerCLM (n := n) t) ((ouMeasure n).prod (ouMeasure n))
      (ouMeasure n) :=
    ⟨hmeas_clm, map_mehlerCLM_stdGaussian ht⟩
  have hcomp_ae : (f ∘ mehlerCLM (n := n) t) =ᵐ[(ouMeasure n).prod (ouMeasure n)]
      (g ∘ mehlerCLM (n := n) t) := hmp.quasiMeasurePreserving.ae_eq_comp hfg
  filter_upwards [Measure.ae_ae_of_ae_prod hcomp_ae] with x hx
  exact integral_congr_ae hx

/-- The Ornstein–Uhlenbeck contraction semigroup on `L^2(stdGaussian (OUSpace n))`.
For `t < 0`, it defaults to the identity map. -/
def ouL2Semigroup (n : ℕ) (t : ℝ) :
    Lp ℝ 2 (ouMeasure n) →L[ℝ] Lp ℝ 2 (ouMeasure n) :=
  if ht : 0 ≤ t then
    LinearMap.mkContinuous
      { toFun := fun u ↦ (ouSemigroup_memLp ht (Lp.memLp u)).toLp (ouSemigroup n t u)
        map_add' := fun u v ↦ by
          apply Lp.ext
          have hu_mem : MemLp (u : OUSpace n → ℝ) 2 (ouMeasure n) := Lp.memLp u
          have hv_mem : MemLp (v : OUSpace n → ℝ) 2 (ouMeasure n) := Lp.memLp v
          have huv_mem : MemLp ((u + v : Lp ℝ 2 (ouMeasure n)) : OUSpace n → ℝ) 2
              (ouMeasure n) := Lp.memLp _
          have hmp : MeasurePreserving (mehlerCLM (n := n) t) ((ouMeasure n).prod (ouMeasure n))
              (ouMeasure n) :=
            ⟨(mehlerCLM t).continuous.measurable, map_mehlerCLM_stdGaussian ht⟩
          have hiu := (hu_mem.comp_measurePreserving hmp).integrable (by norm_num)
          have hiv := (hv_mem.comp_measurePreserving hmp).integrable (by norm_num)
          have hadd_ae : (u + v : Lp ℝ 2 (ouMeasure n)) =ᵐ[ouMeasure n] (u : OUSpace n → ℝ) + v :=
            Lp.coeFn_add u v
          have hp_ae := ouSemigroup_ae_eq_of_ae_eq ht hadd_ae
          filter_upwards [(ouSemigroup_memLp ht huv_mem).coeFn_toLp,
            Lp.coeFn_add ((ouSemigroup_memLp ht hu_mem).toLp (ouSemigroup n t u))
              ((ouSemigroup_memLp ht hv_mem).toLp (ouSemigroup n t v)),
            (ouSemigroup_memLp ht hu_mem).coeFn_toLp,
            (ouSemigroup_memLp ht hv_mem).coeFn_toLp,
            hp_ae, hiu.prod_right_ae, hiv.prod_right_ae] with x h1 h2 h3 h4 h5 h6 h7
          rw [h1, h2, Pi.add_apply, h3, h4, h5]
          exact integral_add h6 h7
        map_smul' := fun c u ↦ by
          apply Lp.ext
          have hu_mem : MemLp (u : OUSpace n → ℝ) 2 (ouMeasure n) := Lp.memLp u
          have hcu_mem : MemLp ((c • u : Lp ℝ 2 (ouMeasure n)) : OUSpace n → ℝ) 2
              (ouMeasure n) := Lp.memLp _
          have hsmul_ae : (c • u : Lp ℝ 2 (ouMeasure n)) =ᵐ[ouMeasure n]
              c • (u : OUSpace n → ℝ) := Lp.coeFn_smul c u
          have hp_ae := ouSemigroup_ae_eq_of_ae_eq ht hsmul_ae
          filter_upwards [(ouSemigroup_memLp ht hcu_mem).coeFn_toLp,
            Lp.coeFn_smul c ((ouSemigroup_memLp ht hu_mem).toLp (ouSemigroup n t u)),
            (ouSemigroup_memLp ht hu_mem).coeFn_toLp, hp_ae] with x h1 h2 h3 h4
          simp only [RingHom.id_apply]
          rw [h1, h2, Pi.smul_apply, h3, h4, ouSemigroup_smul_fun]
          rfl }
      1 (fun u ↦ by
        rw [one_mul]
        exact (norm_toLp_ouSemigroup_le ht (Lp.memLp u)).trans (by simp [Lp.norm_def]))
  else ContinuousLinearMap.id ℝ (Lp ℝ 2 (ouMeasure n))

private lemma ouL2Semigroup_apply_of_nonneg {t : ℝ} (ht : 0 ≤ t) (u : Lp ℝ 2 (ouMeasure n)) :
    ouL2Semigroup n t u = (ouSemigroup_memLp ht (Lp.memLp u)).toLp (ouSemigroup n t u) := by
  dsimp only [ouL2Semigroup]
  split_ifs
  rfl

private lemma ouL2Semigroup_norm_le {t : ℝ} (ht : 0 ≤ t) (u : Lp ℝ 2 (ouMeasure n)) :
    ‖ouL2Semigroup n t u‖ ≤ ‖u‖ := by
  rw [ouL2Semigroup_apply_of_nonneg ht]
  exact (norm_toLp_ouSemigroup_le ht (Lp.memLp u)).trans (by simp [Lp.norm_def])

/-- Almost-everywhere agreement between `ouL2Semigroup` and `ouSemigroup` on `L^2(ouMeasure n)`. -/
theorem ouL2Semigroup_ae_eq {t : ℝ} (ht : 0 ≤ t) {f : OUSpace n → ℝ}
    (hf : MemLp f 2 (ouMeasure n)) :
    (ouL2Semigroup n t (hf.toLp f) : OUSpace n → ℝ) =ᵐ[ouMeasure n] ouSemigroup n t f := by
  rw [ouL2Semigroup_apply_of_nonneg ht]
  have h1 := (ouSemigroup_memLp ht (Lp.memLp (hf.toLp f))).coeFn_toLp
  have h2 := ouSemigroup_ae_eq_of_ae_eq ht hf.coeFn_toLp
  exact h1.trans h2

/-- `ouL2Semigroup` at `t = 0` is the identity operator on `L^2`. -/
theorem ouL2Semigroup_zero (n : ℕ) :
    ouL2Semigroup n 0 = ContinuousLinearMap.id ℝ (Lp ℝ 2 (ouMeasure n)) := by
  ext1 u
  apply Lp.ext
  have h1 := (ouL2Semigroup_ae_eq (n := n) le_rfl (Lp.memLp u)).symm
  have h2 : (ouL2Semigroup n 0 ((Lp.memLp u).toLp (u : OUSpace n → ℝ)) : OUSpace n → ℝ) =
      (ouL2Semigroup n 0 u : OUSpace n → ℝ) := by simp
  rw [h2] at h1
  filter_upwards [h1] with x hx
  simpa [ouSemigroup_zero] using hx.symm

/-- `L^2`-symmetry of `ouL2Semigroup` for `t ≥ 0`. -/
theorem ouL2Semigroup_symm {t : ℝ} (ht : 0 ≤ t) (u v : Lp ℝ 2 (ouMeasure n)) :
    ⟪ouL2Semigroup n t u, v⟫_ℝ = ⟪u, ouL2Semigroup n t v⟫_ℝ := by
  have hmeas_pair : Measurable (mehlerPairCLM (n := n) t) := (mehlerPairCLM t).continuous.measurable
  have hmeas_clm : Measurable (mehlerCLM (n := n) t) := (mehlerCLM t).continuous.measurable
  have hmp : MeasurePreserving (mehlerCLM (n := n) t) ((ouMeasure n).prod (ouMeasure n))
      (ouMeasure n) :=
    ⟨hmeas_clm, map_mehlerCLM_stdGaussian ht⟩
  have hu_mem : MemLp (fun p : OUSpace n × OUSpace n ↦ (u p.1 : ℝ)) 2
      ((ouMeasure n).prod (ouMeasure n)) :=
    (Lp.memLp u).comp_measurePreserving MeasureTheory.measurePreserving_fst
  have hv_mem : MemLp (fun p : OUSpace n × OUSpace n ↦ (v (mehlerCLM t p) : ℝ)) 2
      ((ouMeasure n).prod (ouMeasure n)) :=
    (Lp.memLp v).comp_measurePreserving hmp
  have hprod_int : Integrable (fun p : OUSpace n × OUSpace n ↦ (u p.1 : ℝ) * v (mehlerCLM t p))
      ((ouMeasure n).prod (ouMeasure n)) := by
    simpa [mul_comm] using hu_mem.integrable_inner (E := ℝ) (𝕜 := ℝ) hv_mem
  have hu_mem' : MemLp (fun p : OUSpace n × OUSpace n ↦ (u (mehlerCLM t p) : ℝ)) 2
      ((ouMeasure n).prod (ouMeasure n)) :=
    (Lp.memLp u).comp_measurePreserving hmp
  have hv_mem' : MemLp (fun p : OUSpace n × OUSpace n ↦ (v p.1 : ℝ)) 2
      ((ouMeasure n).prod (ouMeasure n)) :=
    (Lp.memLp v).comp_measurePreserving MeasureTheory.measurePreserving_fst
  have hprod_int' : Integrable (fun p : OUSpace n × OUSpace n ↦ (u (mehlerCLM t p) : ℝ) * v p.1)
      ((ouMeasure n).prod (ouMeasure n)) := by
    simpa [mul_comm] using hu_mem'.integrable_inner (E := ℝ) (𝕜 := ℝ) hv_mem'
  let joint := ((ouMeasure n).prod (ouMeasure n)).map (mehlerPairCLM (n := n) t)
  have hj_sym : joint.map Prod.swap = joint := map_swap_mehlerPairCLM_stdGaussian ht
  have hL : ⟪ouL2Semigroup n t u, v⟫_ℝ =
      ∫ p : OUSpace n × OUSpace n, (u (mehlerCLM t p) : ℝ) * v p.1 ∂
        ((ouMeasure n).prod (ouMeasure n)) := by
    rw [L2.inner_def]
    calc ∫ x, ⟪(ouL2Semigroup n t u x : ℝ), v x⟫_ℝ ∂(ouMeasure n)
        = ∫ x, ouSemigroup n t (u : OUSpace n → ℝ) x * v x ∂(ouMeasure n) := by
          refine integral_congr_ae ?_
          have h_ae : (ouL2Semigroup n t u : OUSpace n → ℝ) =ᵐ[ouMeasure n]
              ouSemigroup n t (u : OUSpace n → ℝ) := by
            simpa using ouL2Semigroup_ae_eq ht (Lp.memLp u)
          filter_upwards [h_ae] with x hx
          simp [hx, mul_comm]
      _ = ∫ x, ∫ y, (u (mehlerCLM t (x, y)) : ℝ) * v x ∂(ouMeasure n) ∂(ouMeasure n) := by
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          simp_rw [ouSemigroup_apply, mehlerCLM_apply, ← integral_mul_const]
      _ = ∫ p : OUSpace n × OUSpace n, (u (mehlerCLM t p) : ℝ) * v p.1 ∂
            ((ouMeasure n).prod (ouMeasure n)) := (integral_prod _ hprod_int').symm
  have hR : ⟪u, ouL2Semigroup n t v⟫_ℝ =
      ∫ p : OUSpace n × OUSpace n, (u p.1 : ℝ) * v (mehlerCLM t p) ∂
        ((ouMeasure n).prod (ouMeasure n)) := by
    rw [L2.inner_def]
    calc ∫ x, ⟪(u x : ℝ), ouL2Semigroup n t v x⟫_ℝ ∂(ouMeasure n)
        = ∫ x, (u x : ℝ) * ouSemigroup n t (v : OUSpace n → ℝ) x ∂(ouMeasure n) := by
          refine integral_congr_ae ?_
          have h_ae : (ouL2Semigroup n t v : OUSpace n → ℝ) =ᵐ[ouMeasure n]
              ouSemigroup n t (v : OUSpace n → ℝ) := by
            simpa using ouL2Semigroup_ae_eq ht (Lp.memLp v)
          filter_upwards [h_ae] with x hx
          simp [hx, mul_comm]
      _ = ∫ x, ∫ y, (u x : ℝ) * v (mehlerCLM t (x, y)) ∂(ouMeasure n) ∂(ouMeasure n) := by
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          simp_rw [ouSemigroup_apply, mehlerCLM_apply, ← integral_const_mul]
      _ = ∫ p : OUSpace n × OUSpace n, (u p.1 : ℝ) * v (mehlerCLM t p) ∂
            ((ouMeasure n).prod (ouMeasure n)) := (integral_prod _ hprod_int).symm
  have hu_m : Measurable (u : OUSpace n → ℝ) := (Lp.stronglyMeasurable u).measurable
  have hv_m : Measurable (v : OUSpace n → ℝ) := (Lp.stronglyMeasurable v).measurable
  have hmeas_uv : AEStronglyMeasurable
      (fun q : OUSpace n × OUSpace n ↦ (u q.1 : ℝ) * v q.2) joint :=
    ((hu_m.comp measurable_fst).mul (hv_m.comp measurable_snd)).aestronglyMeasurable
  have hmeas_vu : AEStronglyMeasurable
      (fun q : OUSpace n × OUSpace n ↦ (u q.2 : ℝ) * v q.1) joint :=
    ((hu_m.comp measurable_snd).mul (hv_m.comp measurable_fst)).aestronglyMeasurable
  have hmeas_uv_swap : AEStronglyMeasurable
      (fun q : OUSpace n × OUSpace n ↦ (u q.1 : ℝ) * v q.2) (joint.map Prod.swap) := by
    rw [hj_sym]
    exact hmeas_uv
  have hswap_eq :
      ∫ p : OUSpace n × OUSpace n, (u (mehlerCLM t p) : ℝ) * v p.1 ∂
          ((ouMeasure n).prod (ouMeasure n)) =
        ∫ q : OUSpace n × OUSpace n, (u q.1 : ℝ) * v q.2 ∂joint := by
    calc ∫ p : OUSpace n × OUSpace n, (u (mehlerCLM t p) : ℝ) * v p.1 ∂
            ((ouMeasure n).prod (ouMeasure n))
        = ∫ q : OUSpace n × OUSpace n, (u q.2 : ℝ) * v q.1 ∂joint :=
          (integral_map hmeas_pair.aemeasurable hmeas_vu).symm
      _ = ∫ q : OUSpace n × OUSpace n, (u q.1 : ℝ) * v q.2 ∂(joint.map Prod.swap) :=
          (integral_map measurable_swap.aemeasurable hmeas_uv_swap).symm
      _ = ∫ q : OUSpace n × OUSpace n, (u q.1 : ℝ) * v q.2 ∂joint := by rw [hj_sym]
  have hR_eq :
      ∫ p : OUSpace n × OUSpace n, (u p.1 : ℝ) * v (mehlerCLM t p) ∂
          ((ouMeasure n).prod (ouMeasure n)) =
        ∫ q : OUSpace n × OUSpace n, (u q.1 : ℝ) * v q.2 ∂joint :=
    (integral_map hmeas_pair.aemeasurable hmeas_uv).symm
  rw [hL, hR, hswap_eq, hR_eq]

/-- Strong right-continuity (`C_0`-semigroup property) of `ouL2Semigroup` on `L^2`. -/
theorem ouL2Semigroup_tendsto_zero (u : Lp ℝ 2 (ouMeasure n)) :
    Tendsto (fun t : ℝ ↦ ouL2Semigroup n t u) (𝓝[≥] 0) (𝓝 u) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hdense := ouCore_dense_l2 n
  rw [Metric.dense_iff] at hdense
  obtain ⟨v, hv_ball, ⟨⟨g, hg_core⟩, rfl⟩⟩ := hdense u (ε / 3) (by linarith)
  rw [mem_ball, dist_comm, dist_eq_norm] at hv_ball
  obtain ⟨C, N, hC, hg_bd⟩ := hg_core.2 0
  have hgp : ∀ x : OUSpace n, |g x| ≤ C * (1 + ‖x‖) ^ N := fun x ↦ by
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hg_bd x
  let bound : OUSpace n × OUSpace n → ℝ := fun p ↦ (2 * C * (1 + ‖p.1‖ + ‖p.2‖) ^ N) ^ 2
  have hbound_int : Integrable bound ((ouMeasure n).prod (ouMeasure n)) := by
    have h1 : MemLp (fun p : OUSpace n × OUSpace n ↦ ‖p.1‖) ((2 * N : ℕ) : ℝ≥0∞)
        ((ouMeasure n).prod (ouMeasure n)) :=
      (IsGaussian.memLp_id (μ := ouMeasure n) (p := ((2 * N : ℕ) : ℝ≥0∞))
        (ENNReal.natCast_ne_top (2 * N))).norm.comp_measurePreserving
        MeasureTheory.measurePreserving_fst
    have h2 : MemLp (fun p : OUSpace n × OUSpace n ↦ ‖p.2‖) ((2 * N : ℕ) : ℝ≥0∞)
        ((ouMeasure n).prod (ouMeasure n)) :=
      (IsGaussian.memLp_id (μ := ouMeasure n) (p := ((2 * N : ℕ) : ℝ≥0∞))
        (ENNReal.natCast_ne_top (2 * N))).norm.comp_measurePreserving
        MeasureTheory.measurePreserving_snd
    have hsum : MemLp (fun p : OUSpace n × OUSpace n ↦ 1 + ‖p.1‖ + ‖p.2‖)
        ((2 * N : ℕ) : ℝ≥0∞) ((ouMeasure n).prod (ouMeasure n)) :=
      ((memLp_const 1).add h1).add h2
    rcases eq_or_ne N 0 with rfl | hN
    · simp only [pow_zero, mul_one, bound]
      exact integrable_const _
    · have hpow : Integrable (fun p : OUSpace n × OUSpace n ↦ (1 + ‖p.1‖ + ‖p.2‖) ^ (2 * N))
          ((ouMeasure n).prod (ouMeasure n)) := by
        have h2N0 : ((2 * N : ℕ) : ℝ≥0∞) ≠ 0 := by simp [hN]
        have hi := hsum.integrable_norm_rpow (p := ((2 * N : ℕ) : ℝ≥0∞)) h2N0
          (ENNReal.natCast_ne_top (2 * N))
        refine hi.congr (ae_of_all _ fun p ↦ ?_)
        have hp : 0 ≤ 1 + ‖p.1‖ + ‖p.2‖ := by positivity
        dsimp only
        rw [Real.norm_of_nonneg hp, ENNReal.toReal_natCast, Real.rpow_natCast]
      have heq : bound = fun p : OUSpace n × OUSpace n ↦
          (2 * C) ^ 2 * (1 + ‖p.1‖ + ‖p.2‖) ^ (2 * N) := by
        ext p
        dsimp only [bound]
        ring
      rw [heq]
      exact hpow.const_mul _
  let F : ℝ → OUSpace n × OUSpace n → ℝ := fun t p ↦
    (g (Real.exp (-t) • p.1 + Real.sqrt (1 - Real.exp (-2 * t)) • p.2) - g p.1) ^ 2
  have hF_bd : ∀ {t : ℝ}, 0 ≤ t → ∀ p : OUSpace n × OUSpace n, ‖F t p‖ ≤ bound p := by
    intro t ht p
    dsimp only [F, bound]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have harg : ‖Real.exp (-t) • p.1 + Real.sqrt (1 - Real.exp (-2 * t)) • p.2‖ ≤
        ‖p.1‖ + ‖p.2‖ := by
      have h1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have h2 : Real.sqrt (1 - Real.exp (-2 * t)) ≤ 1 := by
        rw [Real.sqrt_le_one]
        linarith [Real.exp_pos (-2 * t)]
      calc ‖Real.exp (-t) • p.1 + Real.sqrt (1 - Real.exp (-2 * t)) • p.2‖
          ≤ ‖Real.exp (-t) • p.1‖ + ‖Real.sqrt (1 - Real.exp (-2 * t)) • p.2‖ := norm_add_le _ _
        _ = |Real.exp (-t)| * ‖p.1‖ + |Real.sqrt (1 - Real.exp (-2 * t))| * ‖p.2‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ 1 * ‖p.1‖ + 1 * ‖p.2‖ := by
            gcongr
            · rwa [abs_of_pos (Real.exp_pos _)]
            · rwa [abs_of_nonneg (Real.sqrt_nonneg _)]
        _ = ‖p.1‖ + ‖p.2‖ := by ring
    have hg1 : |g (Real.exp (-t) • p.1 + Real.sqrt (1 - Real.exp (-2 * t)) • p.2)| ≤
        C * (1 + ‖p.1‖ + ‖p.2‖) ^ N :=
      (hgp _).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by linarith [harg]) N) hC)
    have hg2 : |g p.1| ≤ C * (1 + ‖p.1‖ + ‖p.2‖) ^ N :=
      (hgp _).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by linarith [norm_nonneg p.2]) N) hC)
    have hdiff : |g (Real.exp (-t) • p.1 + Real.sqrt (1 - Real.exp (-2 * t)) • p.2) - g p.1| ≤
        2 * C * (1 + ‖p.1‖ + ‖p.2‖) ^ N := by
      calc |g _ - g p.1| ≤ |g _| + |g p.1| := abs_sub _ _
        _ ≤ _ := add_le_add hg1 hg2
        _ = _ := by ring
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hdiff 2
  have hF_tendsto_prod : Tendsto
      (fun t : ℝ ↦ ∫ p : OUSpace n × OUSpace n, F t p ∂((ouMeasure n).prod (ouMeasure n)))
      (𝓝[≥] 0) (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _p : OUSpace n × OUSpace n, (0 : ℝ) ∂((ouMeasure n).prod (ouMeasure n)) :=
      by simp
    conv_rhs => rw [h0]
    refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
    · filter_upwards with t
      exact (hg_core.1.continuous.comp (by fun_prop) |>.sub
        (hg_core.1.continuous.comp continuous_fst)).pow 2 |>.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : 0 ≤ t := ht
      filter_upwards with p
      exact hF_bd ht' p
    · filter_upwards with p
      have hlim_arg : Tendsto
          (fun t : ℝ ↦ Real.exp (-t) • p.1 + Real.sqrt (1 - Real.exp (-2 * t)) • p.2)
          (𝓝[≥] (0 : ℝ)) (𝓝 p.1) := by
        have hcont : Continuous
            (fun t : ℝ ↦ Real.exp (-t) • p.1 + Real.sqrt (1 - Real.exp (-2 * t)) • p.2) := by
          fun_prop
        have h0' : Real.exp (-(0 : ℝ)) • p.1 + Real.sqrt (1 - Real.exp (-2 * 0)) • p.2 = p.1 := by
          simp
        have hlim0 : Tendsto
            (fun t : ℝ ↦ Real.exp (-t) • p.1 + Real.sqrt (1 - Real.exp (-2 * t)) • p.2)
            (𝓝[≥] (0 : ℝ))
            (𝓝 (Real.exp (-(0 : ℝ)) • p.1 + Real.sqrt (1 - Real.exp (-2 * 0)) • p.2)) :=
          (hcont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
        rwa [h0'] at hlim0
      have hlim_g : Tendsto
          (fun t : ℝ ↦ g (Real.exp (-t) • p.1 + Real.sqrt (1 - Real.exp (-2 * t)) • p.2) - g p.1)
          (𝓝[≥] (0 : ℝ)) (𝓝 0) := by
        simpa using (hg_core.1.continuous.continuousAt.tendsto.comp hlim_arg).sub_const (g p.1)
      have hlim_sq := hlim_g.pow 2
      simpa only [F, zero_pow (two_ne_zero)] using hlim_sq
  have hnorm_tendsto :
      Tendsto (fun t : ℝ ↦ ‖ouL2Semigroup n t ((ouCore_memLp hg_core).toLp g) -
        (ouCore_memLp hg_core).toLp g‖) (𝓝[≥] 0) (𝓝 0) := by
    have hsq_le : ∀ᶠ t in 𝓝[≥] (0 : ℝ),
        ‖ouL2Semigroup n t ((ouCore_memLp hg_core).toLp g) -
          (ouCore_memLp hg_core).toLp g‖ ^ 2 ≤
          ∫ p : OUSpace n × OUSpace n, F t p ∂((ouMeasure n).prod (ouMeasure n)) := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 ≤ t)
      have hg_lp_mem : MemLp g 2 (ouMeasure n) := ouCore_memLp hg_core
      have hsq_int_p : Integrable (fun p : OUSpace n × OUSpace n ↦ F t p)
          ((ouMeasure n).prod (ouMeasure n)) := by
        refine hbound_int.mono' ((hg_core.1.continuous.comp (by fun_prop) |>.sub
          (hg_core.1.continuous.comp continuous_fst)).pow 2).aestronglyMeasurable ?_
        filter_upwards with p
        exact hF_bd ht p
      have hsub_mem : MemLp (fun x ↦ ouSemigroup n t g x - g x) 2 (ouMeasure n) :=
        (ouSemigroup_memLp ht hg_lp_mem).sub hg_lp_mem
      have hpt : ∀ᵐ x ∂ouMeasure n,
          (ouSemigroup n t g x - g x) ^ 2 ≤ ∫ y, F t (x, y) ∂(ouMeasure n) := by
        filter_upwards [hsq_int_p.prod_right_ae] with x hx_int
        have hsec_mem : MemLp (fun y ↦ g (mehlerCLM t (x, y)) - g x) 2 (ouMeasure n) := by
          rw [memLp_two_iff_integrable_sq]
          · simpa [F, mehlerCLM_apply] using hx_int
          · exact (hg_core.1.continuous.comp (by fun_prop) |>.sub
              continuous_const).aestronglyMeasurable
        have hsec_eq : ∫ y, (g (mehlerCLM t (x, y)) - g x) ∂(ouMeasure n) =
            ouSemigroup n t g x - g x := by
          have hg1 : Integrable (fun y ↦ g (mehlerCLM t (x, y))) (ouMeasure n) := by
            have hadd := (hsec_mem.integrable (by norm_num)).add (integrable_const (g x))
            exact hadd.congr (ae_of_all _ fun y ↦ sub_add_cancel _ _)
          rw [integral_sub hg1 (integrable_const (g x)), integral_const, smul_eq_mul,
            Measure.real_def, measure_univ]
          simp [ouSemigroup_apply, mehlerCLM_apply]
        have hsq_j := sq_integral_le_integral_sq hsec_mem
        rw [hsec_eq] at hsq_j
        exact hsq_j
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      calc ∫ x, ‖(ouL2Semigroup n t (hg_lp_mem.toLp g) - hg_lp_mem.toLp g) x‖ ^ 2 ∂(ouMeasure n)
          = ∫ x, (ouSemigroup n t g x - g x) ^ 2 ∂(ouMeasure n) := by
            refine integral_congr_ae ?_
            filter_upwards [Lp.coeFn_sub (ouL2Semigroup n t (hg_lp_mem.toLp g)) (hg_lp_mem.toLp g),
              ouL2Semigroup_ae_eq ht hg_lp_mem, hg_lp_mem.coeFn_toLp] with x h1 h2 h3
            rw [h1, Pi.sub_apply, h2, h3, Real.norm_eq_abs, sq_abs]
        _ ≤ ∫ x, ∫ y, F t (x, y) ∂(ouMeasure n) ∂(ouMeasure n) :=
            integral_mono_ae hsub_mem.integrable_sq hsq_int_p.integral_prod_left hpt
        _ = ∫ p : OUSpace n × OUSpace n, F t p ∂((ouMeasure n).prod (ouMeasure n)) :=
            (integral_prod _ hsq_int_p).symm
    have hsq_tendsto : Tendsto (fun t : ℝ ↦
        ‖ouL2Semigroup n t ((ouCore_memLp hg_core).toLp g) -
          (ouCore_memLp hg_core).toLp g‖ ^ 2) (𝓝[≥] 0) (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _) hsq_le hF_tendsto_prod
    have hsqrt := hsq_tendsto.sqrt
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt
  have hnorm_ev := (Metric.tendsto_nhds.mp hnorm_tendsto) (ε / 3) (by linarith)
  obtain ⟨U, hU_nhds, hU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hnorm_ev
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp hU_nhds
  refine ⟨δ, hδ_pos, fun {t} ht_mem ht_dist ↦ ?_⟩
  have ht0 : 0 ≤ t := ht_mem
  have ht_u : t ∈ U ∩ Ici 0 := ⟨hδ (by simpa [Real.dist_eq] using ht_dist), ht0⟩
  have h_mid : ‖ouL2Semigroup n t ((ouCore_memLp hg_core).toLp g) -
      (ouCore_memLp hg_core).toLp g‖ < ε / 3 := by
    simpa [Real.dist_eq] using hU ht_u
  have h_left : ‖ouL2Semigroup n t u - ouL2Semigroup n t ((ouCore_memLp hg_core).toLp g)‖ <
      ε / 3 := by
    rw [← map_sub]
    exact (ouL2Semigroup_norm_le ht0 _).trans_lt hv_ball
  rw [dist_eq_norm]
  calc ‖ouL2Semigroup n t u - u‖
      = ‖(ouL2Semigroup n t u - ouL2Semigroup n t ((ouCore_memLp hg_core).toLp g)) +
          (ouL2Semigroup n t ((ouCore_memLp hg_core).toLp g) - (ouCore_memLp hg_core).toLp g) +
          ((ouCore_memLp hg_core).toLp g - u)‖ := by abel_nf
    _ ≤ ‖ouL2Semigroup n t u - ouL2Semigroup n t ((ouCore_memLp hg_core).toLp g)‖ +
          ‖ouL2Semigroup n t ((ouCore_memLp hg_core).toLp g) - (ouCore_memLp hg_core).toLp g‖ +
          ‖(ouCore_memLp hg_core).toLp g - u‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith [norm_sub_rev ((ouCore_memLp hg_core).toLp g) u]
    _ = ε := by ring

private lemma ouL2Semigroup_add_cc {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    {f : OUSpace n → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) :
    ouL2Semigroup n (s + t) ((hf.memLp_of_hasCompactSupport hfc).toLp f) =
      ouL2Semigroup n s (ouL2Semigroup n t ((hf.memLp_of_hasCompactSupport hfc).toLp f)) := by
  obtain ⟨C, hC⟩ := hf.bounded_above_of_compact_support hfc
  have hbd : ∀ y, |f y| ≤ max C 0 := fun y ↦ by
    have hy := hC y
    rw [Real.norm_eq_abs] at hy
    exact hy.trans (le_max_left _ _)
  have hf_mem := hf.memLp_of_hasCompactSupport hfc (p := (2 : ℝ≥0∞)) (μ := ouMeasure n)
  have htf_mem := ouSemigroup_memLp ht hf_mem
  have hstf_ae := ouL2Semigroup_ae_eq (add_nonneg hs ht) hf_mem
  have htf_ae := ouL2Semigroup_ae_eq ht hf_mem
  have h_ae1 :
      (ouL2Semigroup n s (ouL2Semigroup n t (hf_mem.toLp f)) : OUSpace n → ℝ) =ᵐ[ouMeasure n]
        ouSemigroup n s (ouL2Semigroup n t (hf_mem.toLp f) : OUSpace n → ℝ) := by
    have h_l2 := ouL2Semigroup_ae_eq hs (Lp.memLp (ouL2Semigroup n t (hf_mem.toLp f)))
    simpa using h_l2
  have h_ae2 : ouSemigroup n s (ouL2Semigroup n t (hf_mem.toLp f) : OUSpace n → ℝ) =ᵐ[ouMeasure n]
      ouSemigroup n s (ouSemigroup n t f) :=
    ouSemigroup_ae_eq_of_ae_eq hs htf_ae
  apply Lp.ext
  filter_upwards [hstf_ae, h_ae1, h_ae2] with x hx1 hx2 hx3
  rw [hx1, hx2, hx3, ouSemigroup_add_of_bounded_continuous hs ht hf hbd x]

/-- Semigroup composition law `P_{s + t} = P_s ∘ P_t` on `L^2(stdGaussian (OUSpace n))`. -/
theorem ouL2Semigroup_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ouL2Semigroup n (s + t) = (ouL2Semigroup n s).comp (ouL2Semigroup n t) := by
  ext1 u
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  have hu : MemLp (u : OUSpace n → ℝ) 2 (ouMeasure n) := Lp.memLp u
  have hr : ENNReal.ofReal (ε / 3) ≠ 0 := by simp [ENNReal.ofReal_eq_zero, hε]
  obtain ⟨f, hfc, hf_norm, hf_cont, hf_mem⟩ :=
    hu.exists_hasCompactSupport_eLpNorm_sub_le (by simp) hr
  have huf : ‖u - hf_mem.toLp f‖ ≤ ε / 3 := by
    have heq : ‖u - hf_mem.toLp f‖ =
        (eLpNorm ((u : OUSpace n → ℝ) - f) 2 (ouMeasure n)).toReal := by
      rw [Lp.norm_def]
      congr 1
      refine eLpNorm_congr_ae ?_
      filter_upwards [Lp.coeFn_sub u (hf_mem.toLp f), hf_mem.coeFn_toLp] with x h1 h2
      rw [h1]
      simp [h2]
    rw [heq]
    have hne : eLpNorm ((u : OUSpace n → ℝ) - f) 2 (ouMeasure n) ≠ (∞ : ℝ≥0∞) :=
      (hu.sub hf_mem).eLpNorm_ne_top
    exact (ENNReal.toReal_le_toReal hne ENNReal.ofReal_ne_top).mpr hf_norm
      |>.trans_eq (ENNReal.toReal_ofReal (by positivity))
  have h1 : ‖ouL2Semigroup n (s + t) u - ouL2Semigroup n (s + t) (hf_mem.toLp f)‖ ≤ ε / 3 := by
    rw [← map_sub]
    exact (ouL2Semigroup_norm_le (add_nonneg hs ht) _).trans huf
  have h2 : ‖ouL2Semigroup n s (ouL2Semigroup n t (hf_mem.toLp f)) -
      ouL2Semigroup n s (ouL2Semigroup n t u)‖ ≤ ε / 3 := by
    rw [← map_sub, ← map_sub]
    exact (ouL2Semigroup_norm_le hs _).trans
      ((ouL2Semigroup_norm_le ht _).trans (by simpa [norm_sub_rev] using huf))
  have hcc : ouL2Semigroup n (s + t) (hf_mem.toLp f) =
      ouL2Semigroup n s (ouL2Semigroup n t (hf_mem.toLp f)) :=
    ouL2Semigroup_add_cc hs ht hf_cont hfc
  rw [dist_eq_norm, ContinuousLinearMap.comp_apply]
  calc ‖ouL2Semigroup n (s + t) u - ouL2Semigroup n s (ouL2Semigroup n t u)‖
      = ‖(ouL2Semigroup n (s + t) u - ouL2Semigroup n (s + t) (hf_mem.toLp f)) +
          (ouL2Semigroup n s (ouL2Semigroup n t (hf_mem.toLp f)) -
            ouL2Semigroup n s (ouL2Semigroup n t u))‖ := by rw [hcc]; abel_nf
    _ ≤ ‖ouL2Semigroup n (s + t) u - ouL2Semigroup n (s + t) (hf_mem.toLp f)‖ +
          ‖ouL2Semigroup n s (ouL2Semigroup n t (hf_mem.toLp f)) -
            ouL2Semigroup n s (ouL2Semigroup n t u)‖ := norm_add_le _ _
    _ ≤ ε / 3 + ε / 3 := add_le_add h1 h2
    _ ≤ ε := by linarith

end OUSemigroupDef

end Papers.arxiv_2601_17166

end
