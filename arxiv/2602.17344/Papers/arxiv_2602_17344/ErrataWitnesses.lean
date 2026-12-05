module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Elbau, Noemi Naujoks, "Invertibility
   of the Fourier diffraction relation in raster scan diffraction tomography", arXiv:2602.17344,
   https://arxiv.org/abs/2602.17344, DOI: https://doi.org/10.1088/1361-6420/aea594. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2602_17344.Defs
public import Papers.arxiv_2602_17344.ThreeDimImplicit
public import Papers.arxiv_2602_17344.TwoDimGraph

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Papers.arxiv_2602_17344.CouplingSegments
import Papers.arxiv_2602_17344.CouplingSets
import Papers.arxiv_2602_17344.ThreeDimUniqueness
import Papers.arxiv_2602_17344.TwoDimUniqueness
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Errata Witnesses for the Fourier Diffraction Relation

Compiling concrete counterexamples and witness verifications for the source statement
discrepancies in `arXiv:2602.17344`. Every counterexample satisfies all
standing and local assumptions of the corresponding source statement.

## Main declarations

* `erratum_problem_sphere_radius`: refutes the sphere-radius typo `\nu \in \mathbb{S}_{k_0}^{d-1}`
  at `k₀ = 2` (`problem.tex:138`).
* `erratum_openBy_counterexample`: refutes `\label{lem:openBy}` without the exclusion
  `y ∉ ℝν \ {0}` (`coupling.tex:255-261`).
* `witnessTwoOmega`, `witnessTwoNu`, `bConstTwo`: rational 2D geometric setup (`‖ω‖ = ‖ν‖ = 1`) and
  smooth, radially constant, everywhere nonvanishing coefficient `b ≡ 2` failing only
  `IsReciprocalOnSigmaTwo`.
* `erratum_circle_system_without_reciprocity`, `erratum_uq1_ii_without_reciprocity`: refutations of
  `\label{thm:circle_system}` and `\label{thm:uq1}` (ii) when `IsReciprocalOnSigmaTwo` is omitted.
* `erratum_problem_omits_regionYOne`: positive-measure open ball inside
  `(regionYOne ∩ regionYTwo) \ tildeY ⊆ regionYTwo \ tildeY` where every homogeneous solution
  vanishes, documenting the omission of `𝒴₁` at `problem.tex:171`.
* `bExpFirst`, `cFirst`: smooth radial nonvanishing 3D coefficient and its logarithm branch solving
  the vanishing-determinant condition `eqB`.
* `erratum_thSigmaSimple_minus_sign`, `erratum_thB_minus_sign`: strict non-equality and
  nonvanishing witnesses for the printed minus-sign variants of `\label{thSigmaSimple}`
  (`appendix.tex:168`) and `\label{thB}` (`uniqueness.tex:227`).

## Source correspondence

`problem.tex`, `coupling.tex`, `uniqueness.tex`, `appendix.tex`:
* `problem.tex` (`\label{pr:main}`, line 138): `erratum_problem_sphere_radius`,
  `erratum_circle_system_without_reciprocity`, `erratum_uq1_ii_without_reciprocity`.
* `problem.tex` (line 171): `erratum_problem_omits_regionYOne`.
* `coupling.tex` (`\label{lem:openBy}`, lines 255-261): `erratum_openBy_counterexample`.
* `uniqueness.tex` (`\label{thm:circle_system}`, line 488; `\label{thm:uq1}`, line 523):
  `erratum_circle_system_without_reciprocity`, `erratum_uq1_ii_without_reciprocity`.
* `appendix.tex` (`\label{thSigmaSimple}`, line 168): `erratum_thSigmaSimple_minus_sign`.
* `uniqueness.tex` (`\label{thB}`, line 227): `erratum_thB_minus_sign`.

-/

@[expose] public section

open scoped EuclideanSpace InnerProductSpace RealInnerProductSpace Topology Pointwise

namespace Papers.arxiv_2602_17344

/-! ### Low-dimensional coordinate helpers -/

private lemma inner_two_eq (x y : Euc 2) : ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma inner_three_eq (x y : Euc 3) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma norm_eq_of_sq_two {x : Euc 2} {r : ℝ} (hr : 0 ≤ r)
    (h : x 0 ^ 2 + x 1 ^ 2 = r ^ 2) : ‖x‖ = r := by
  have hsq : ‖x‖ ^ 2 = r ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_two_eq]
    linarith [sq (x 0), sq (x 1)]
  exact (sq_eq_sq₀ (norm_nonneg x) hr).1 hsq

private lemma norm_eq_of_sq_three {x : Euc 3} {r : ℝ} (hr : 0 ≤ r)
    (h : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = r ^ 2) : ‖x‖ = r := by
  have hsq : ‖x‖ ^ 2 = r ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_three_eq]
    linarith [sq (x 0), sq (x 1), sq (x 2)]
  exact (sq_eq_sq₀ (norm_nonneg x) hr).1 hsq

/-! ### Item 1: Sphere-radius typo in `problem.tex` (`\label{pr:main}`, line 138) -/

/-- Counterexample for the sphere-radius typo `\nu \in \mathbb{S}_{k_0}^{d-1}` in `problem.tex`
line 138 (`\label{pr:main}`): at `d = 2`, `k₀ = 2`, `ν = (2, 0)` and `σ = (1, √3)` both lie on
the sphere of radius `2`, yet `householderReflect ν σ` does not have norm `2` and lies outside
`hemisphere 2 ω` for every `ω`. -/
theorem erratum_problem_sphere_radius :
    let ν : Euc 2 := WithLp.toLp 2 ![2, 0]
    let σ : Euc 2 := WithLp.toLp 2 ![1, Real.sqrt 3]
    ‖ν‖ = 2 ∧ ‖σ‖ = 2 ∧ ‖householderReflect ν σ‖ ≠ 2 ∧
      ∀ ω : Euc 2, householderReflect ν σ ∉ hemisphere 2 ω := by
  intro ν σ
  have hν : ‖ν‖ = 2 := by
    apply norm_eq_of_sq_two (by norm_num)
    simp [ν]
  have hσ : ‖σ‖ = 2 := by
    apply norm_eq_of_sq_two (by norm_num)
    simp [σ]
    norm_num
  have hH_sq : ‖householderReflect ν σ‖ ^ 2 = 52 := by
    rw [← real_inner_self_eq_norm_sq, householderReflect_def, inner_two_eq, inner_two_eq]
    simp [ν, σ]
    norm_num
  have hH_ne : ‖householderReflect ν σ‖ ≠ 2 := by
    intro h2
    rw [h2] at hH_sq
    norm_num at hH_sq
  refine ⟨hν, hσ, hH_ne, fun ω hmem ↦ hH_ne (norm_eq_of_mem_hemisphere hmem)⟩

/-! ### Item 2: Omitted `y ∉ ℝν \ {0}` exclusion in `coupling.tex` (`\label{lem:openBy}`) -/

/-- Counterexample for the omitted exclusion `y ∉ ℝν \ {0}` in `coupling.tex` lines 255-261
(`\label{lem:openBy}`): for `d = 3`, `k₀ = 1`, `ω = e₃`, `ν = e₁`, and `y = ν`, `F_y` is nonempty
yet equals `{0}`, so `F_y ∩ F_{ỹ}` cannot contain any nonempty open line segment. -/
theorem erratum_openBy_counterexample :
    let ω : Euc 3 := stdLastBasis 3
    let ν : Euc 3 := EuclideanSpace.single 0 (1 : ℝ)
    let y : Euc 3 := ν
    ‖ω‖ = 1 ∧ ‖ν‖ = 1 ∧ y ∈ Metric.ball (0 : Euc 3) (2 * 1) ∧
      (couplingSet 1 ω ν y).Nonempty ∧ couplingSet 1 ω ν y = {0} ∧
      ∀ ytilde : Euc 3, ∀ a b : ℝ, a < b →
        ¬ ({y + (2 * lam) • ν | lam ∈ Set.Ioo a b} ⊆
          couplingSet 1 ω ν y ∩ couplingSet 1 ω ν ytilde) := by
  intro ω ν y
  have hω : ‖ω‖ = 1 := norm_stdLastBasis (by norm_num)
  have hν : ‖ν‖ = 1 := by simp [ν, PiLp.norm_single]
  have hy_ball : y ∈ Metric.ball (0 : Euc 3) (2 * 1) := by
    rw [Metric.mem_ball, dist_zero_right]
    change ‖ν‖ < 2 * 1
    linarith
  let σ : Euc 3 := WithLp.toLp 2 ![-(1 / 2 : ℝ), 0, Real.sqrt 3 / 2]
  let η : Euc 3 := WithLp.toLp 2 ![(1 / 2 : ℝ), 0, Real.sqrt 3 / 2]
  have hσ_norm : ‖σ‖ = 1 := norm_eq_of_sq_three (by norm_num) (by
    rw [show σ 0 = -(1 / 2 : ℝ) from rfl, show σ 1 = 0 from rfl,
      show σ 2 = Real.sqrt 3 / 2 from rfl]
    simp only [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num)
  have hη_norm : ‖η‖ = 1 := norm_eq_of_sq_three (by norm_num) (by
    rw [show η 0 = 1 / 2 from rfl, show η 1 = 0 from rfl,
      show η 2 = Real.sqrt 3 / 2 from rfl]
    simp only [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num)
  have hσ_pos : 0 < ⟪σ, ω⟫_ℝ := by
    rw [inner_stdLastBasis_right (by norm_num)]
    simp [σ]
  have hη_pos : 0 < ⟪η, ω⟫_ℝ := by
    rw [inner_stdLastBasis_right (by norm_num)]
    simp [η]
  have hH_eq : householderReflect ν σ = η := by
    rw [householderReflect_def, inner_three_eq]
    ext i
    fin_cases i <;> simp [ν, σ, η]; norm_num
  have hσ_sig : σ ∈ sigmaTwo 1 ω ν :=
    mem_sigmaTwo.2 ⟨mem_hemisphere.2 ⟨hσ_norm, hσ_pos⟩,
      hH_eq.symm ▸ mem_hemisphere.2 ⟨hη_norm, hη_pos⟩⟩
  have hη_hem : η ∈ hemisphere 1 (stdLastBasis 3) := mem_hemisphere.2 ⟨hη_norm, hη_pos⟩
  have hy_eq : y = η - σ := by
    ext i
    fin_cases i <;> simp [y, ν, η, σ]; norm_num
  have h0_mem : (0 : Euc 3) ∈ couplingSet 1 ω ν y :=
    mem_couplingSet.2 ⟨η, hη_hem, σ, hσ_sig, hy_eq, by rw [hH_eq, sub_self]⟩
  have hne : (couplingSet 1 ω ν y).Nonempty := ⟨0, h0_mem⟩
  have hy_span : y ∈ (ℝ ∙ ν : Set (Euc 3)) \ {0} := by
    refine ⟨Submodule.mem_span_singleton_self ν, fun h0 ↦ ?_⟩
    rw [Set.mem_singleton_iff] at h0
    have h1 := hν
    change ‖y‖ = 1 at h1
    rw [h0, norm_zero] at h1
    norm_num at h1
  have hsub0 : couplingSet 1 ω ν y ⊆ {0} :=
    couplingSet_subset_singleton_zero_of_mem_span_sdiff_zero hν hy_span
  have heq0 : couplingSet 1 ω ν y = {0} :=
    Set.Subset.antisymm hsub0 (Set.singleton_subset_iff.2 h0_mem)
  refine ⟨hω, hν, hy_ball, hne, heq0, fun ytilde a b hab hsub ↦ ?_⟩
  let lam₁ : ℝ := (2 * a + b) / 3
  let lam₂ : ℝ := (a + 2 * b) / 3
  have h1 : lam₁ ∈ Set.Ioo a b := ⟨by dsimp only [lam₁]; linarith, by dsimp only [lam₁]; linarith⟩
  have h2 : lam₂ ∈ Set.Ioo a b := ⟨by dsimp only [lam₂]; linarith, by dsimp only [lam₂]; linarith⟩
  have hz1 : y + (2 * lam₁) • ν ∈ couplingSet 1 ω ν y := (hsub ⟨lam₁, h1, rfl⟩).1
  have hz2 : y + (2 * lam₂) • ν ∈ couplingSet 1 ω ν y := (hsub ⟨lam₂, h2, rfl⟩).1
  rw [heq0, Set.mem_singleton_iff] at hz1 hz2
  have hdiff : ((2 * (lam₁ - lam₂)) • ν : Euc 3) = 0 := by
    calc
      (2 * (lam₁ - lam₂)) • ν = (y + (2 * lam₁) • ν) - (y + (2 * lam₂) • ν) := by module
      _ = 0 - 0 := by rw [hz1, hz2]
      _ = 0 := sub_zero 0
  rcases smul_eq_zero.1 hdiff with hcoef | hν0
  · have : lam₁ = lam₂ := by linarith
    dsimp only [lam₁, lam₂] at this
    linarith
  · rw [hν0, norm_zero] at hν
    norm_num at hν

/-! ### Items 3 & 4: Rational 2D setup (`witnessTwoOmega`, `witnessTwoNu`, `bConstTwo`) -/

/-- Unit illumination direction `ω = (4/5, -3/5)` in `Euc 2`. -/
noncomputable def witnessTwoOmega : Euc 2 :=
  WithLp.toLp 2 ![4 / 5, -(3 / 5)]

theorem witnessTwoOmega_def :
    witnessTwoOmega = WithLp.toLp 2 ![4 / 5, -(3 / 5)] :=
  rfl

@[simp, grind =]
theorem witnessTwoOmega_apply_zero : witnessTwoOmega 0 = 4 / 5 := rfl

@[simp, grind =]
theorem witnessTwoOmega_apply_one : witnessTwoOmega 1 = -(3 / 5) := rfl

/-- Unit scan normal `ν = (7/25, 24/25)` in `Euc 2`. -/
noncomputable def witnessTwoNu : Euc 2 :=
  WithLp.toLp 2 ![7 / 25, 24 / 25]

theorem witnessTwoNu_def :
    witnessTwoNu = WithLp.toLp 2 ![7 / 25, 24 / 25] :=
  rfl

@[simp, grind =]
theorem witnessTwoNu_apply_zero : witnessTwoNu 0 = 7 / 25 := rfl

@[simp, grind =]
theorem witnessTwoNu_apply_one : witnessTwoNu 1 = 24 / 25 := rfl

/-- Constant coefficient function `b ≡ 2`, satisfying smoothness, radial constancy, and
nonvanishing everywhere, while failing reciprocity `IsReciprocalOnSigmaTwo`. -/
def bConstTwo : Euc 2 → ℂ := fun _ ↦ (2 : ℂ)

theorem bConstTwo_def : bConstTwo = fun _ : Euc 2 ↦ (2 : ℂ) := rfl

@[simp, grind =]
theorem bConstTwo_apply (x : Euc 2) : bConstTwo x = 2 := rfl

/-- Unit norm of `witnessTwoOmega`. -/
theorem norm_witnessTwoOmega : ‖witnessTwoOmega‖ = 1 := by
  apply norm_eq_of_sq_two (by norm_num)
  norm_num

/-- Unit norm of `witnessTwoNu`. -/
theorem norm_witnessTwoNu : ‖witnessTwoNu‖ = 1 := by
  apply norm_eq_of_sq_two (by norm_num)
  norm_num

private lemma householderReflect_witnessTwoNu_omega_coords :
    householderReflect witnessTwoNu witnessTwoOmega 0 = 3116 / 3125 ∧
      householderReflect witnessTwoNu witnessTwoOmega 1 = 237 / 3125 := by
  rw [householderReflect_def, inner_two_eq]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, witnessTwoOmega_apply_zero,
    witnessTwoOmega_apply_one, witnessTwoNu_apply_zero, witnessTwoNu_apply_one]
  constructor <;> norm_num

private lemma witness_sigmaTwo_mem {x : Euc 2} (hx_norm : ‖x‖ = 1)
    (hx_ω : 0 < ⟪x, witnessTwoOmega⟫_ℝ)
    (hx_Hω : 0 < ⟪x, householderReflect witnessTwoNu witnessTwoOmega⟫_ℝ) :
    x ∈ sigmaTwo 1 witnessTwoOmega witnessTwoNu := by
  rw [sigmaTwo_eq_inter_openHalfSpace norm_witnessTwoNu]
  exact ⟨⟨by rw [Metric.mem_sphere, dist_zero_right]; exact hx_norm,
    mem_openHalfSpace.2 hx_ω⟩, mem_openHalfSpace.2 hx_Hω⟩

private lemma witness_sigmaPrime_props :
    let σ' : Euc 2 := WithLp.toLp 2 ![15 / 17, -(8 / 17 : ℝ)]
    ‖σ'‖ = 1 ∧ σ' ∈ sigmaTwo 1 witnessTwoOmega witnessTwoNu ∧
      σ' ∈ hemisphere 1 (-stdLastBasis 2) ∧
      householderReflect witnessTwoNu σ' ∈ hemisphere 1 (-stdLastBasis 2) := by
  intro σ'
  have hnorm : ‖σ'‖ = 1 := norm_eq_of_sq_two (by norm_num) (by simp [σ']; norm_num)
  have hω : 0 < ⟪σ', witnessTwoOmega⟫_ℝ := by rw [inner_two_eq]; simp [σ']; norm_num
  have hHω : 0 < ⟪σ', householderReflect witnessTwoNu witnessTwoOmega⟫_ℝ := by
    rw [inner_two_eq, householderReflect_witnessTwoNu_omega_coords.1,
      householderReflect_witnessTwoNu_omega_coords.2]
    simp [σ']; norm_num
  have hsig : σ' ∈ sigmaTwo 1 witnessTwoOmega witnessTwoNu := witness_sigmaTwo_mem hnorm hω hHω
  have hneg_hem : σ' ∈ hemisphere 1 (-stdLastBasis 2) := mem_hemisphere.2
    ⟨hnorm, by rw [inner_neg_right, inner_stdLastBasis_right (by norm_num)]; simp [σ']⟩
  have hHneg_hem : householderReflect witnessTwoNu σ' ∈ hemisphere 1 (-stdLastBasis 2) := by
    refine mem_hemisphere.2 ⟨by rw [norm_householderReflect norm_witnessTwoNu, hnorm], ?_⟩
    rw [inner_neg_right, inner_stdLastBasis_right (by norm_num), householderReflect_def,
      inner_two_eq]
    simp [σ']; norm_num
  exact ⟨hnorm, hsig, hneg_hem, hHneg_hem⟩

private lemma witness_etaPrime_props :
    let η' : Euc 2 := WithLp.toLp 2 ![-(12 / 13 : ℝ), 5 / 13]
    ‖η'‖ = 1 ∧ η' ∈ hemisphere 1 (stdLastBasis 2) ∧
      η' ∈ -sigmaTwo 1 witnessTwoOmega witnessTwoNu ∧
      householderReflect witnessTwoNu η' ∈ hemisphere 1 (stdLastBasis 2) := by
  intro η'
  have hnorm : ‖η'‖ = 1 := norm_eq_of_sq_two (by norm_num) (by simp [η']; norm_num)
  have hhem : η' ∈ hemisphere 1 (stdLastBasis 2) :=
    mem_hemisphere.2 ⟨hnorm, by rw [inner_stdLastBasis_right (by norm_num)]; simp [η']⟩
  have hneg_sig : -η' ∈ sigmaTwo 1 witnessTwoOmega witnessTwoNu := by
    refine witness_sigmaTwo_mem (by rw [norm_neg, hnorm])
      (by rw [inner_two_eq]; simp [η']; norm_num) ?_
    rw [inner_two_eq, householderReflect_witnessTwoNu_omega_coords.1,
      householderReflect_witnessTwoNu_omega_coords.2]
    simp [η']; norm_num
  have hHhem : householderReflect witnessTwoNu η' ∈ hemisphere 1 (stdLastBasis 2) := by
    refine mem_hemisphere.2 ⟨by rw [norm_householderReflect norm_witnessTwoNu, hnorm], ?_⟩
    rw [inner_stdLastBasis_right (by norm_num), householderReflect_def, inner_two_eq]
    simp [η']; norm_num
  exact ⟨hnorm, hhem, Set.mem_neg.2 (by simpa using hneg_sig), hHhem⟩

private lemma witness_diff_mem_nondegYTwo :
    let η' : Euc 2 := WithLp.toLp 2 ![-(12 / 13 : ℝ), 5 / 13]
    let σ' : Euc 2 := WithLp.toLp 2 ![15 / 17, -(8 / 17 : ℝ)]
    η' - σ' ∈ nondegYTwo 1 witnessTwoOmega witnessTwoNu := by
  intro η' σ'
  obtain ⟨hσn, hσ_sig, _, _⟩ := witness_sigmaPrime_props
  obtain ⟨hηn, hη_hem, _, _⟩ := witness_etaPrime_props
  have hY2 : η' - σ' ∈ regionYTwo 1 witnessTwoOmega witnessTwoNu :=
    mem_regionYTwo.2 ⟨η', hη_hem, σ', hσ_sig, rfl⟩
  have hball_sq : ‖η' - σ'‖ ^ 2 < (2 * 1 : ℝ) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_two_eq]; simp [η', σ']; norm_num
  have hball : ‖η' - σ'‖ < 2 * 1 := by nlinarith [norm_nonneg (η' - σ')]
  have hnz : η' - σ' ≠ 0 := fun h0 ↦ by
    have hsq0 : ‖η' - σ'‖ ^ 2 = 0 := by simp [h0]
    rw [← real_inner_self_eq_norm_sq, inner_two_eq] at hsq0; simp [η', σ'] at hsq0; norm_num at hsq0
  have hnot_bad : η' - σ' ∉ badSetS 1 witnessTwoOmega witnessTwoNu := by
    intro hbad
    rcases mem_badSetS.1 hbad with ⟨η₀, hη₀, σ₀, hσ₀, hdiff, h0 | h0⟩
    · have hη₀n := norm_eq_of_mem_hemisphere hη₀
      have hσ₀n := norm_eq_of_mem_hemisphere (sigmaTwo_subset_hemisphere _ _ _ hσ₀)
      rcases two_dim_sphere_diff_eq_cases hnz hηn hσn hη₀n hσ₀n rfl hdiff.symm with
        ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (rw [inner_two_eq] at h0; norm_num at h0)
    · have hη₀n := norm_eq_of_mem_hemisphere hη₀
      have hσ₀n := norm_eq_of_mem_hemisphere (sigmaTwo_subset_hemisphere _ _ _ hσ₀)
      rcases two_dim_sphere_diff_eq_cases hnz hηn hσn hη₀n hσ₀n rfl hdiff.symm with
        ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> (rw [inner_two_eq] at h0; norm_num at h0)
  have hinner_ne : ⟪η' - σ', witnessTwoNu⟫_ℝ ≠ 0 := by
    rw [inner_two_eq]; simp [η', σ']; norm_num
  have hnot_span : η' - σ' ∉ (ℝ ∙ witnessTwoNu : Set (Euc 2)) := by
    intro hmem
    rcases Submodule.mem_span_singleton.1 hmem with ⟨c, hc⟩
    have hc0 := congrArg (fun v : Euc 2 ↦ v 0) hc
    have hc1 := congrArg (fun v : Euc 2 ↦ v 1) hc
    simp only [PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, witnessTwoNu_apply_zero,
      witnessTwoNu_apply_one, η', σ', Matrix.cons_val_zero, Matrix.cons_val_one] at hc0 hc1
    linarith
  exact mem_nondegYTwo.2 ⟨hY2, hball, hnot_bad, hinner_ne, hnot_span⟩

/-- `bConstTwo` satisfies smoothness, radial constancy for every `χ`, and nonvanishing
everywhere, while failing `IsReciprocalOnSigmaTwo`. -/
theorem bConstTwo_valid :
    ContDiff ℝ ⊤ bConstTwo ∧
      (∀ χ : ℝ, IsRadialOnSigmaTwo 1 witnessTwoOmega witnessTwoNu χ bConstTwo) ∧
      (∀ χ : ℝ, NonvanishingOnSigmaTwoNbhd 1 witnessTwoOmega witnessTwoNu χ bConstTwo) ∧
      (∀ x : Euc 2, bConstTwo x ≠ 0) ∧
      ¬ IsReciprocalOnSigmaTwo 1 witnessTwoOmega witnessTwoNu bConstTwo := by
  refine ⟨contDiff_const, fun _ _ _ _ _ ↦ rfl, fun _ _ _ ↦ by norm_num,
    fun _ ↦ by norm_num, fun hrec ↦ ?_⟩
  obtain ⟨_, hσ_sig, _, _⟩ := witness_sigmaPrime_props
  have h1 := (isReciprocalOnSigmaTwo_def 1 witnessTwoOmega witnessTwoNu bConstTwo).1 hrec _ hσ_sig
  norm_num at h1

private lemma eq_zero_on_regionYTwo_of_isHomSolution_bConstTwo {g : Euc 2 → ℂ}
    (hg : IsHomSolution 1 witnessTwoOmega witnessTwoNu bConstTwo g) :
    ∀ y ∈ regionYTwo 1 witnessTwoOmega witnessTwoNu, g y = 0 := by
  intro y hy
  rcases mem_regionYTwo.1 hy with ⟨η, hη, σ, hσ, rfl⟩
  have hHσ : householderReflect witnessTwoNu σ ∈ sigmaTwo 1 witnessTwoOmega witnessTwoNu :=
    (householderReflect_mem_sigmaTwo_iff norm_witnessTwoNu).2 hσ
  have h1 := ((isHomSolution_def 1 witnessTwoOmega witnessTwoNu bConstTwo g).1 hg).2 η hη σ hσ
  have h2 := ((isHomSolution_def 1 witnessTwoOmega witnessTwoNu bConstTwo g).1 hg).2 η hη
    (householderReflect witnessTwoNu σ) hHσ
  rw [householderReflect_householderReflect norm_witnessTwoNu] at h2
  rw [bConstTwo_apply] at h1 h2
  have h3 : (3 : ℂ) * g (η - σ) = 0 := by linear_combination 2 * h1 - h2
  exact (mul_eq_zero.1 h3).resolve_left (by norm_num)

/-- Refutation of `\label{thm:circle_system}` (`uniqueness.tex:488`) when `IsReciprocalOnSigmaTwo`
is omitted from `\label{pr:main}` (`problem.tex:138`): there exists a four-edge connected
component `C` and a vertex `y ∈ Subtype.val '' C.supp` such that every homogeneous solution for
`bConstTwo` vanishes at `y`. -/
theorem erratum_circle_system_without_reciprocity :
    ∃ (C : (couplingGraph 1 witnessTwoOmega witnessTwoNu).ConnectedComponent),
      IsFourEdgeComponent 1 witnessTwoOmega witnessTwoNu C ∧
      ∃ y ∈ Subtype.val '' C.supp,
        ∀ g : Euc 2 → ℂ, IsHomSolution 1 witnessTwoOmega witnessTwoNu bConstTwo g → g y = 0 := by
  let η' : Euc 2 := WithLp.toLp 2 ![-(12 / 13 : ℝ), 5 / 13]
  let σ' : Euc 2 := WithLp.toLp 2 ![15 / 17, -(8 / 17 : ℝ)]
  obtain ⟨_, hσ_sig, hσ_neghem, hHσ_neghem⟩ := witness_sigmaPrime_props
  obtain ⟨_, hη_hem, hη_negsig, hHη_hem⟩ := witness_etaPrime_props
  have hnd : η' - σ' ∈ nondegYTwo 1 witnessTwoOmega witnessTwoNu := witness_diff_mem_nondegYTwo
  have hne := nondegYTwo_quadruple_pairwise_ne norm_witnessTwoNu hnd hη_hem hσ_sig
  have hHσ_sig : householderReflect witnessTwoNu σ' ∈ sigmaTwo 1 witnessTwoOmega witnessTwoNu :=
    (householderReflect_mem_sigmaTwo_iff norm_witnessTwoNu).2 hσ_sig
  have hneg_η_sig : -η' ∈ sigmaTwo 1 witnessTwoOmega witnessTwoNu := Set.mem_neg.1 hη_negsig
  have hneg_Hη_sig : -householderReflect witnessTwoNu η' ∈
      sigmaTwo 1 witnessTwoOmega witnessTwoNu := by
    rw [← householderReflect_neg]
    exact (householderReflect_mem_sigmaTwo_iff norm_witnessTwoNu).2 hneg_η_sig
  let u₀ : regionYTwo 1 witnessTwoOmega witnessTwoNu :=
    ⟨η' - σ', mem_regionYTwo.2 ⟨η', hη_hem, σ', hσ_sig, rfl⟩⟩
  let u₁ : regionYTwo 1 witnessTwoOmega witnessTwoNu :=
    ⟨η' - householderReflect witnessTwoNu σ', mem_regionYTwo.2 ⟨η', hη_hem, _, hHσ_sig, rfl⟩⟩
  let u₂ : regionYTwo 1 witnessTwoOmega witnessTwoNu :=
    ⟨householderReflect witnessTwoNu η' - σ',
      mem_regionYTwo.2 ⟨-σ', neg_mem_hemisphere_iff.2 hσ_neghem, _, hneg_Hη_sig, by abel⟩⟩
  let u₃ : regionYTwo 1 witnessTwoOmega witnessTwoNu :=
    ⟨householderReflect witnessTwoNu η' - householderReflect witnessTwoNu σ',
      mem_regionYTwo.2 ⟨-householderReflect witnessTwoNu σ',
        neg_mem_hemisphere_iff.2 hHσ_neghem, _, hneg_Hη_sig, by abel⟩⟩
  let C := (couplingGraph 1 witnessTwoOmega witnessTwoNu).connectedComponentMk u₀
  have hu₀C : u₀ ∈ C := SimpleGraph.ConnectedComponent.connectedComponentMk_mem
  have hadj01 : (couplingGraph 1 witnessTwoOmega witnessTwoNu).Adj u₀ u₁ := by
    rw [couplingGraph_adj_iff norm_witnessTwoNu]
    exact ⟨hne.1, mem_couplingSet.2 ⟨η', hη_hem, σ', hσ_sig, rfl, rfl⟩⟩
  have hadj02 : (couplingGraph 1 witnessTwoOmega witnessTwoNu).Adj u₀ u₂ := by
    rw [couplingGraph_adj_iff norm_witnessTwoNu]
    refine ⟨hne.2.1, mem_couplingSet.2
      ⟨-σ', neg_mem_hemisphere_iff.2 hσ_neghem, -η', hneg_η_sig, by dsimp [u₀]; abel, ?_⟩⟩
    dsimp [u₂]
    rw [householderReflect_neg]
    abel
  have hadj13 : (couplingGraph 1 witnessTwoOmega witnessTwoNu).Adj u₁ u₃ := by
    rw [couplingGraph_adj_iff norm_witnessTwoNu]
    refine ⟨hne.2.2.2.2.1, mem_couplingSet.2
      ⟨-householderReflect witnessTwoNu σ', neg_mem_hemisphere_iff.2 hHσ_neghem,
        -η', hneg_η_sig, by dsimp [u₁]; abel, ?_⟩⟩
    dsimp [u₃]
    rw [householderReflect_neg]
    abel
  have hadj23 : (couplingGraph 1 witnessTwoOmega witnessTwoNu).Adj u₂ u₃ := by
    rw [couplingGraph_adj_iff norm_witnessTwoNu]
    exact ⟨hne.2.2.2.2.2, mem_couplingSet.2
      ⟨householderReflect witnessTwoNu η', hHη_hem, σ', hσ_sig, rfl, rfl⟩⟩
  have hu₁C : u₁ ∈ C := (C.mem_supp_congr_adj hadj01).1 hu₀C
  have hu₂C : u₂ ∈ C := (C.mem_supp_congr_adj hadj02).1 hu₀C
  have hu₃C : u₃ ∈ C := (C.mem_supp_congr_adj hadj13).1 hu₁C
  have hfour : IsFourEdgeComponent 1 witnessTwoOmega witnessTwoNu C := by
    have mem_supp : ∀ x : regionYTwo 1 witnessTwoOmega witnessTwoNu,
        x ∈ C → x.1 ∈ Subtype.val '' C.supp := fun x hx ↦ ⟨x, hx, rfl⟩
    rcases connectedComponent_classification_of_mem_nondegYTwo norm_witnessTwoNu
        ⟨u₀, hu₀C, hnd⟩ with h1 | h2 | h3 | h4
    · rcases (isOneEdgeComponent_def 1 witnessTwoOmega witnessTwoNu C).1 h1 with
        ⟨_, _, _, _, _, _, hsupp1, _⟩
      have m0 := mem_supp u₀ hu₀C; have m1 := mem_supp u₁ hu₁C; have m2 := mem_supp u₂ hu₂C
      rw [hsupp1] at m0 m1 m2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at m0 m1 m2
      rcases m0 with e0 | e0 <;> rcases m1 with e1 | e1 <;> rcases m2 with e2 | e2 <;>
        first | exact absurd (e0.trans e1.symm) hne.1 | exact absurd (e0.trans e2.symm) hne.2.1 |
          exact absurd (e1.trans e2.symm) hne.2.2.2.1
    · rcases (isTwoEdgeComponent_def 1 witnessTwoOmega witnessTwoNu C).1 h2 with
        ⟨_, _, _, _, _, _, _, hsupp2, _⟩
      have m0 := mem_supp u₀ hu₀C; have m1 := mem_supp u₁ hu₁C
      have m2 := mem_supp u₂ hu₂C; have m3 := mem_supp u₃ hu₃C
      rw [hsupp2] at m0 m1 m2 m3
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at m0 m1 m2 m3
      rcases m0 with e0 | e0 | e0 <;> rcases m1 with e1 | e1 | e1 <;>
          rcases m2 with e2 | e2 | e2 <;> rcases m3 with e3 | e3 | e3 <;>
        first | exact absurd (e0.trans e1.symm) hne.1 | exact absurd (e0.trans e2.symm) hne.2.1 |
          exact absurd (e0.trans e3.symm) hne.2.2.1 | exact absurd (e1.trans e2.symm) hne.2.2.2.1 |
          exact absurd (e1.trans e3.symm) hne.2.2.2.2.1 |
          exact absurd (e2.trans e3.symm) hne.2.2.2.2.2
    · rcases (isThreeEdgeComponent_def 1 witnessTwoOmega witnessTwoNu C).1 h3 with
        ⟨η₃, hη₃, σ₃, hσ₃, _, _, hnd3, hsupp3, hedge3⟩
      have hne3 := nondegYTwo_quadruple_pairwise_ne norm_witnessTwoNu hnd3 hη₃.2 hσ₃.1
      obtain ⟨a, haC, ha_eq⟩ :
          ∃ a ∈ C, a.1 = householderReflect witnessTwoNu η₃ - σ₃ := by
        change householderReflect witnessTwoNu η₃ - σ₃ ∈ Subtype.val '' C.supp
        rw [hsupp3]; simp
      have ha_quad := mem_quadruple_of_reachable norm_witnessTwoNu hη_hem hσ_sig hnd rfl
        (C.reachable_of_mem_supp hu₀C haC)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha_quad
      have two_nbrs : ∃ b₁ ∈ C, ∃ b₂ ∈ C, b₁.1 ≠ b₂.1 ∧
          (couplingGraph 1 witnessTwoOmega witnessTwoNu).Adj a b₁ ∧
          (couplingGraph 1 witnessTwoOmega witnessTwoNu).Adj a b₂ := by
        rcases ha_quad with h0 | h1 | h2 | h3'
        · exact ⟨u₁, hu₁C, u₂, hu₂C, hne.2.2.2.1, (Subtype.ext h0 : a = u₀) ▸ hadj01,
            (Subtype.ext h0 : a = u₀) ▸ hadj02⟩
        · exact ⟨u₀, hu₀C, u₃, hu₃C, hne.2.2.1, (Subtype.ext h1 : a = u₁) ▸ hadj01.symm,
            (Subtype.ext h1 : a = u₁) ▸ hadj13⟩
        · exact ⟨u₀, hu₀C, u₃, hu₃C, hne.2.2.1, (Subtype.ext h2 : a = u₂) ▸ hadj02.symm,
            (Subtype.ext h2 : a = u₂) ▸ hadj23⟩
        · exact ⟨u₁, hu₁C, u₂, hu₂C, hne.2.2.2.1, (Subtype.ext h3' : a = u₃) ▸ hadj13.symm,
            (Subtype.ext h3' : a = u₃) ▸ hadj23.symm⟩
      rcases two_nbrs with ⟨b₁, hb₁C, b₂, hb₂C, hne_b, hadj_a1, hadj_a2⟩
      have hb₁_eq : b₁.1 = η₃ - σ₃ := by
        rw [hedge3 a b₁ haC hb₁C, ha_eq] at hadj_a1
        simpa [hne3.2.1.symm, hne3.2.2.2.1.symm, hne3.2.2.2.2.symm] using hadj_a1
      have hb₂_eq : b₂.1 = η₃ - σ₃ := by
        rw [hedge3 a b₂ haC hb₂C, ha_eq] at hadj_a2
        simpa [hne3.2.1.symm, hne3.2.2.2.1.symm, hne3.2.2.2.2.symm] using hadj_a2
      exact absurd (hb₁_eq.trans hb₂_eq.symm) hne_b
    · exact h4
  refine ⟨C, hfour, η' - σ', ⟨u₀, hu₀C, rfl⟩, fun g hg ↦ ?_⟩
  exact eq_zero_on_regionYTwo_of_isHomSolution_bConstTwo hg _ u₀.2

/-- Refutation of `\label{thm:uq1}` (ii) (`uniqueness.tex:523`) when `IsReciprocalOnSigmaTwo` is
omitted: there is a positive-radius open ball inside `𝒴₂ \ (𝒴₁ ∪ tildeY)` (hence positive
Lebesgue measure) on which every homogeneous solution for `bConstTwo` vanishes identically. -/
theorem erratum_uq1_ii_without_reciprocity :
    let η' : Euc 2 := WithLp.toLp 2 ![-(12 / 13 : ℝ), 5 / 13]
    let σ' : Euc 2 := WithLp.toLp 2 ![15 / 17, -(8 / 17 : ℝ)]
    ∃ r > 0,
      Metric.ball (η' - σ') r ⊆
        regionYTwo 1 witnessTwoOmega witnessTwoNu \
          (regionYOne 1 witnessTwoOmega witnessTwoNu ∪ tildeY 1 witnessTwoOmega witnessTwoNu) ∧
      0 < MeasureTheory.volume (Metric.ball (η' - σ') r) ∧
      0 < MeasureTheory.volume
        {y ∈ regionYTwo 1 witnessTwoOmega witnessTwoNu \
            (regionYOne 1 witnessTwoOmega witnessTwoNu ∪
              tildeY 1 witnessTwoOmega witnessTwoNu) |
          ¬ ∃ g : Euc 2 → ℂ, IsHomSolution 1 witnessTwoOmega witnessTwoNu bConstTwo g ∧ g y ≠ 0} ∧
      ∀ g : Euc 2 → ℂ, IsHomSolution 1 witnessTwoOmega witnessTwoNu bConstTwo g →
        ∀ y ∈ Metric.ball (η' - σ') r, g y = 0 := by
  intro η' σ'
  obtain ⟨hσn, _, _, _⟩ := witness_sigmaPrime_props
  obtain ⟨hηn, _, _, _⟩ := witness_etaPrime_props
  have hnd : η' - σ' ∈ nondegYTwo 1 witnessTwoOmega witnessTwoNu := witness_diff_mem_nondegYTwo
  have hnd_m := mem_nondegYTwo.1 hnd
  have hnz : η' - σ' ≠ 0 := fun h0 ↦ by
    have hi := hnd_m.2.2.2.1; rw [h0, inner_zero_left] at hi; exact hi rfl
  let S₁ : Set (Euc 2 × Euc 2) :=
    Metric.sphere (0 : Euc 2) 1 ×ˢ Metric.sphere (0 : Euc 2) 1
  have hS₁ : IsCompact S₁ :=
    (isCompact_sphere (0 : Euc 2) 1).prod (isCompact_sphere (0 : Euc 2) 1)
  let K₁ : Set (Euc 2 × Euc 2) :=
    S₁ ∩ {p | ⟪p.2, householderReflect witnessTwoNu witnessTwoOmega⟫_ℝ ≤ 0}
  let K₂ : Set (Euc 2 × Euc 2) :=
    S₁ ∩ {p | ⟪-p.1, householderReflect witnessTwoNu witnessTwoOmega⟫_ℝ ≤ 0 ∧
      0 ≤ ⟪p.2, stdLastBasis 2⟫_ℝ}
  let subMap : Euc 2 × Euc 2 → Euc 2 := fun p ↦ p.1 - p.2
  have hI_closed : IsClosed (subMap '' K₁ ∪ subMap '' K₂) := by
    have hK₁ : IsCompact K₁ :=
      hS₁.inter_right (isClosed_le (continuous_snd.inner continuous_const) continuous_const)
    have hK₂ : IsCompact K₂ :=
      hS₁.inter_right
        ((isClosed_le (continuous_fst.neg.inner continuous_const) continuous_const).and
          (isClosed_le continuous_const (continuous_snd.inner continuous_const)))
    exact ((hK₁.image (continuous_fst.sub continuous_snd)).union
      (hK₂.image (continuous_fst.sub continuous_snd))).isClosed
  have hY1_sub : regionYOne 1 witnessTwoOmega witnessTwoNu ⊆ subMap '' K₁ := by
    rintro y hy
    rcases mem_regionYOne.1 hy with ⟨η₀, hη₀, σ₀, hσ₀, rfl⟩
    refine ⟨(η₀, σ₀), ⟨⟨?_, ?_⟩, ?_⟩, rfl⟩
    · simpa [Metric.mem_sphere, dist_zero_right] using norm_eq_of_mem_hemisphere hη₀
    · simpa [Metric.mem_sphere, dist_zero_right] using
        norm_eq_of_mem_hemisphere (sigmaOne_subset_hemisphere _ _ _ hσ₀)
    · have hnot := hσ₀.2
      have hHn : ‖householderReflect witnessTwoNu σ₀‖ = 1 := by
        rw [norm_householderReflect norm_witnessTwoNu]
        exact norm_eq_of_mem_hemisphere (sigmaOne_subset_hemisphere _ _ _ hσ₀)
      rw [mem_hemisphere, not_and, not_lt] at hnot
      change ⟪σ₀, householderReflect witnessTwoNu witnessTwoOmega⟫_ℝ ≤ 0
      rw [← inner_householderReflect_left]; exact hnot hHn
  have htilde_sub : tildeY 1 witnessTwoOmega witnessTwoNu ⊆ subMap '' K₂ := by
    rintro y hy
    rcases mem_tildeY.1 hy with ⟨η₀, hη₀, σ₀, hσ₀, hH_not, rfl⟩
    have hHσn : ‖householderReflect witnessTwoNu σ₀‖ = 1 := by
      rw [norm_householderReflect norm_witnessTwoNu]
      exact norm_eq_of_mem_hemisphere (sigmaTwo_subset_hemisphere _ _ _ hσ₀.1)
    refine ⟨(η₀, householderReflect witnessTwoNu σ₀), ⟨⟨?_, ?_⟩, ?_, ?_⟩, rfl⟩
    · simpa [Metric.mem_sphere, dist_zero_right] using norm_eq_of_mem_hemisphere hη₀.2
    · simpa [Metric.mem_sphere, dist_zero_right] using hHσn
    · have hnot := (Set.mem_neg.1 hη₀.1).2
      have hHn : ‖householderReflect witnessTwoNu (-η₀)‖ = 1 := by
        rw [norm_householderReflect norm_witnessTwoNu, norm_neg]
        exact norm_eq_of_mem_hemisphere hη₀.2
      rw [mem_hemisphere, not_and, not_lt] at hnot
      rw [← inner_householderReflect_left]; exact hnot hHn
    · rw [mem_hemisphere, not_and, not_lt, inner_neg_right] at hH_not
      linarith [hH_not hHσn]
  have hnot_mem : η' - σ' ∉ subMap '' K₁ ∪ subMap '' K₂ := by
    rintro (⟨⟨η₀, σ₀⟩, ⟨⟨h1, h2⟩, hle⟩, heq⟩ | ⟨⟨η₀, τ₀⟩, ⟨⟨h1, h2⟩, _, hle2⟩, heq⟩)
    · have hη₀n : ‖η₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using h1
      have hσ₀n : ‖σ₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using h2
      change ⟪σ₀, householderReflect witnessTwoNu witnessTwoOmega⟫_ℝ ≤ 0 at hle
      rcases two_dim_sphere_diff_eq_cases hnz hηn hσn hη₀n hσ₀n rfl heq with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · rw [inner_two_eq, householderReflect_witnessTwoNu_omega_coords.1,
          householderReflect_witnessTwoNu_omega_coords.2] at hle
        dsimp only [σ'] at hle; norm_num at hle
      · rw [inner_two_eq, householderReflect_witnessTwoNu_omega_coords.1,
          householderReflect_witnessTwoNu_omega_coords.2] at hle
        dsimp only [η'] at hle; norm_num at hle
    · have hη₀n : ‖η₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using h1
      have hτ₀n : ‖τ₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using h2
      change 0 ≤ ⟪τ₀, stdLastBasis 2⟫_ℝ at hle2
      rcases two_dim_sphere_diff_eq_cases hnz hηn hσn hη₀n hτ₀n rfl heq with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · rw [inner_stdLastBasis_right (by norm_num)] at hle2; norm_num at hle2
      · rw [inner_stdLastBasis_right (by norm_num)] at hle2; norm_num at hle2
  let U := ((regionYTwo 1 witnessTwoOmega witnessTwoNu ∩ Metric.ball 0 (2 * 1)) \ {0}) ∩
    (subMap '' K₁ ∪ subMap '' K₂)ᶜ
  have hU_open : IsOpen U :=
    (isOpen_regionYTwo_inter_ball_sdiff_zero (by norm_num) norm_witnessTwoNu).inter
      hI_closed.isOpen_compl
  have hU_mem : η' - σ' ∈ U :=
    ⟨⟨⟨hnd_m.1, by simpa [Metric.mem_ball, dist_zero_right] using hnd_m.2.1⟩,
      Set.mem_singleton_iff.not.2 hnz⟩, hnot_mem⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.1 hU_open (η' - σ') hU_mem
  have hball_sub : Metric.ball (η' - σ') r ⊆
      regionYTwo 1 witnessTwoOmega witnessTwoNu \
        (regionYOne 1 witnessTwoOmega witnessTwoNu ∪ tildeY 1 witnessTwoOmega witnessTwoNu) := by
    intro y hy
    obtain ⟨⟨⟨hy_Y2, _⟩, _⟩, hy_not⟩ := hr_sub hy
    exact ⟨hy_Y2, fun hbad ↦ hy_not (hbad.elim (fun h1 ↦ Or.inl (hY1_sub h1))
      fun h2 ↦ Or.inr (htilde_sub h2))⟩
  have hvol_ball : 0 < MeasureTheory.volume (Metric.ball (η' - σ') r) :=
    Metric.measure_ball_pos MeasureTheory.volume (η' - σ') hr_pos
  have hzero_ball : ∀ g : Euc 2 → ℂ,
      IsHomSolution 1 witnessTwoOmega witnessTwoNu bConstTwo g →
      ∀ y ∈ Metric.ball (η' - σ') r, g y = 0 := fun g hg y hy ↦
    eq_zero_on_regionYTwo_of_isHomSolution_bConstTwo hg y (hball_sub hy).1
  have hball_sub_bad : Metric.ball (η' - σ') r ⊆
      {y ∈ regionYTwo 1 witnessTwoOmega witnessTwoNu \
          (regionYOne 1 witnessTwoOmega witnessTwoNu ∪ tildeY 1 witnessTwoOmega witnessTwoNu) |
        ¬ ∃ g : Euc 2 → ℂ,
          IsHomSolution 1 witnessTwoOmega witnessTwoNu bConstTwo g ∧ g y ≠ 0} :=
    fun y hy ↦ ⟨hball_sub hy, fun ⟨g, hg, hne⟩ ↦ hne (hzero_ball g hg y hy)⟩
  exact ⟨r, hr_pos, hball_sub, hvol_ball,
    hvol_ball.trans_le (MeasureTheory.measure_mono hball_sub_bad), hzero_ball⟩

/-! ### Item 4: Omission of `𝒴₁` in `problem.tex` line 171 -/

private noncomputable def rot90 (y : Euc 2) : Euc 2 :=
  WithLp.toLp 2 ![-y 1, y 0]

private lemma continuous_rot90 : Continuous rot90 := by
  change Continuous fun y : Euc 2 ↦ WithLp.toLp 2 ![-y 1, y 0]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).neg
  · exact PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0

private lemma norm_sq_rot90 (y : Euc 2) : ‖rot90 y‖ ^ 2 = ‖y‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_two_eq, inner_two_eq]
  simp [rot90]
  ring

private lemma inner_rot90_self (y : Euc 2) : ⟪rot90 y, y⟫_ℝ = 0 := by
  rw [inner_two_eq]
  simp [rot90]
  ring

private lemma norm_smul_add_rot90_eq_one {y : Euc 2} {a b : ℝ} (hy_ne : y ≠ 0)
    (ha : a ^ 2 = 1 / 4) (hb : b ^ 2 = (1 - ‖y‖ ^ 2 / 4) / ‖y‖ ^ 2) :
    ‖a • y + b • rot90 y‖ = 1 := by
  have hortho : ⟪y, b • rot90 y⟫_ℝ = 0 := by
    rw [real_inner_smul_right, real_inner_comm, inner_rot90_self, mul_zero]
  have hy_n : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy_ne
  have hsq : ‖a • y + b • rot90 y‖ ^ 2 = 1 ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, hortho, Real.norm_eq_abs,
      Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, norm_sq_rot90, ha, hb]
    field_simp [hy_n]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 hsq

/-- Open-ball witness showing that `problem.tex` line 171's `𝒴₂ \ tildeY` omits `𝒴₁`:
`-σ₁ - σ₂` is an interior point of `(regionYOne ∩ regionYTwo) \ tildeY`, so a positive-measure
open ball inside `regionYTwo \ tildeY` forces `g = 0` identically for every homogeneous solution
and every coefficient function `b`. -/
theorem erratum_problem_omits_regionYOne :
    let σ₁ : Euc 2 := WithLp.toLp 2 ![-(5 / 13 : ℝ), -(12 / 13 : ℝ)]
    let σ₂ : Euc 2 := WithLp.toLp 2 ![15 / 17, -(8 / 17 : ℝ)]
    σ₁ ∈ sigmaOne 1 witnessTwoOmega witnessTwoNu ∩ hemisphere 1 (-stdLastBasis 2) ∧
    σ₂ ∈ sigmaTwo 1 witnessTwoOmega witnessTwoNu ∩ hemisphere 1 (-stdLastBasis 2) ∧
    ∃ r > 0,
      Metric.ball (-σ₁ - σ₂) r ⊆
        (regionYOne 1 witnessTwoOmega witnessTwoNu ∩ regionYTwo 1 witnessTwoOmega witnessTwoNu) \
          tildeY 1 witnessTwoOmega witnessTwoNu ∧
      0 < MeasureTheory.volume (Metric.ball (-σ₁ - σ₂) r) ∧
      0 < MeasureTheory.volume
        ((regionYOne 1 witnessTwoOmega witnessTwoNu ∩ regionYTwo 1 witnessTwoOmega witnessTwoNu) \
          tildeY 1 witnessTwoOmega witnessTwoNu) ∧
      ∀ (b g : Euc 2 → ℂ),
        IsHomSolution 1 witnessTwoOmega witnessTwoNu b g →
        ∀ y ∈ Metric.ball (-σ₁ - σ₂) r, g y = 0 := by
  intro σ₁ σ₂
  obtain ⟨_, hσ₂_sig, hσ₂_neghem, _⟩ := witness_sigmaPrime_props
  change σ₂ ∈ sigmaTwo 1 witnessTwoOmega witnessTwoNu at hσ₂_sig
  change σ₂ ∈ hemisphere 1 (-stdLastBasis 2) at hσ₂_neghem
  have hσ₁_norm : ‖σ₁‖ = 1 := norm_eq_of_sq_two (by norm_num) (by simp [σ₁]; norm_num)
  have hσ₁_ω : 0 < ⟪σ₁, witnessTwoOmega⟫_ℝ := by rw [inner_two_eq]; simp [σ₁]; norm_num
  have hσ₁_Hω : ⟪σ₁, householderReflect witnessTwoNu witnessTwoOmega⟫_ℝ < 0 := by
    rw [inner_two_eq, householderReflect_witnessTwoNu_omega_coords.1,
      householderReflect_witnessTwoNu_omega_coords.2]
    simp [σ₁]; norm_num
  have hσ₁_S1 : σ₁ ∈ sigmaOne 1 witnessTwoOmega witnessTwoNu := by
    refine mem_sigmaOne.2 ⟨mem_hemisphere.2 ⟨hσ₁_norm, hσ₁_ω⟩, ?_⟩
    rw [mem_hemisphere, not_and, not_lt, inner_householderReflect_left]
    exact fun _ ↦ hσ₁_Hω.le
  have hσ₁_neghem : σ₁ ∈ hemisphere 1 (-stdLastBasis 2) := by
    refine mem_hemisphere.2 ⟨hσ₁_norm, ?_⟩
    rw [inner_neg_right, inner_stdLastBasis_right (by norm_num)]
    simp [σ₁]
  have hnegσ₁_hem : -σ₁ ∈ hemisphere 1 (stdLastBasis 2) := neg_mem_hemisphere_iff.2 hσ₁_neghem
  have hnegσ₂_hem : -σ₂ ∈ hemisphere 1 (stdLastBasis 2) := neg_mem_hemisphere_iff.2 hσ₂_neghem
  let y₀ : Euc 2 := -σ₁ - σ₂
  have hy₀_Y2 : y₀ ∈ regionYTwo 1 witnessTwoOmega witnessTwoNu :=
    mem_regionYTwo.2 ⟨-σ₁, hnegσ₁_hem, σ₂, hσ₂_sig, by dsimp [y₀]⟩
  have hy₀_sq : ‖y₀‖ ^ 2 = 484 / 221 := by
    rw [← real_inner_self_eq_norm_sq, inner_two_eq]
    simp [y₀, σ₁, σ₂]
    norm_num
  have hy₀_ne : y₀ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hy₀_sq
    norm_num at hy₀_sq
  have hy₀_ball : y₀ ∈ Metric.ball (0 : Euc 2) (2 * 1) := by
    rw [Metric.mem_ball, dist_zero_right]
    nlinarith [norm_nonneg y₀]
  obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.isOpen_iff.1
    (isOpen_regionYTwo_inter_ball_sdiff_zero (by norm_num) norm_witnessTwoNu)
    y₀ ⟨⟨hy₀_Y2, hy₀_ball⟩, Set.mem_singleton_iff.not.2 hy₀_ne⟩
  let σPert : Euc 2 → Euc 2 := fun y ↦
    -(1 / 2 : ℝ) • y + (Real.sqrt (1 - ‖y‖ ^ 2 / 4) / ‖y‖) • rot90 y
  have hrad_at : Real.sqrt (1 - ‖y₀‖ ^ 2 / 4) / ‖y₀‖ = 5 / 11 := by
    have hq_sq : (Real.sqrt (1 - ‖y₀‖ ^ 2 / 4) / ‖y₀‖) ^ 2 = (5 / 11 : ℝ) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by rw [hy₀_sq]; norm_num), hy₀_sq]
      norm_num
    exact (sq_eq_sq₀ (div_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (by norm_num)).1 hq_sq
  have hσPert_at : σPert y₀ = σ₁ := by
    dsimp only [σPert]
    rw [hrad_at]
    ext i
    fin_cases i <;> simp [y₀, rot90, σ₁, σ₂] <;> norm_num
  have hcont_σPert : ContinuousAt σPert y₀ := by
    have hnorm_ne : ‖y₀‖ ≠ 0 := norm_ne_zero_iff.2 hy₀_ne
    have hcoeff : ContinuousAt (fun y : Euc 2 ↦ Real.sqrt (1 - ‖y‖ ^ 2 / 4) / ‖y‖) y₀ :=
      ((continuous_const.sub ((continuous_norm.pow 2).div_const 4)).sqrt.continuousAt).div
        continuous_norm.continuousAt hnorm_ne
    exact (continuousAt_const.fun_smul continuousAt_id).fun_add
      (hcoeff.fun_smul continuous_rot90.continuousAt)
  have hev : ∀ᶠ y in 𝓝 y₀,
      y ≠ 0 ∧ ‖y‖ < 2 ∧ 0 < ⟪σPert y, witnessTwoOmega⟫_ℝ ∧
      ⟪σPert y, householderReflect witnessTwoNu witnessTwoOmega⟫_ℝ < 0 ∧
      0 < ⟪σPert y + y, stdLastBasis 2⟫_ℝ := by
    refine ((continuousAt_id.eventually_ne hy₀_ne).and
      ((continuous_norm.continuousAt.eventually
        (isOpen_Iio.mem_nhds (by simpa [Metric.mem_ball, dist_zero_right] using hy₀_ball))).and
      (((hcont_σPert.inner continuousAt_const).eventually
        ((isOpen_lt continuous_const continuous_id).mem_nhds
          (by simpa [hσPert_at] using hσ₁_ω))).and
      (((hcont_σPert.inner continuousAt_const).eventually
        ((isOpen_lt continuous_id continuous_const).mem_nhds
          (by simpa [hσPert_at] using hσ₁_Hω))).and
      (((hcont_σPert.fun_add continuousAt_id).inner continuousAt_const).eventually
        ((isOpen_lt continuous_const continuous_id).mem_nhds (by
          dsimp only [id_eq]
          rw [hσPert_at]
          have : σ₁ + y₀ = -σ₂ := by dsimp [y₀]; abel
          rw [this]
          exact inner_pos_of_mem_hemisphere hnegσ₂_hem)))))))
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhds_iff.1 hev
  let r : ℝ := min r₁ r₂
  have hr_pos : 0 < r := lt_min hr₁_pos hr₂_pos
  have hball_sub : Metric.ball y₀ r ⊆
      (regionYOne 1 witnessTwoOmega witnessTwoNu ∩ regionYTwo 1 witnessTwoOmega witnessTwoNu) \
        tildeY 1 witnessTwoOmega witnessTwoNu := by
    intro y hy
    have hy2 : y ∈ regionYTwo 1 witnessTwoOmega witnessTwoNu :=
      (hr₂_sub (Metric.ball_subset_ball (min_le_right _ _) hy)).1.1
    obtain ⟨hy_ne, hy_lt, hy_ω, hy_Hω, hy_ed⟩ :=
      hr₁_sub (Metric.ball_subset_ball (min_le_left _ _) hy)
    have hrad_nonneg : 0 ≤ 1 - ‖y‖ ^ 2 / 4 := by
      have : ‖y‖ ^ 2 < 4 := by nlinarith [norm_nonneg y]
      linarith
    have hnorm_y_ne : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy_ne
    have hb_sq : (Real.sqrt (1 - ‖y‖ ^ 2 / 4) / ‖y‖) ^ 2 = (1 - ‖y‖ ^ 2 / 4) / ‖y‖ ^ 2 := by
      rw [div_pow, Real.sq_sqrt hrad_nonneg]
    have hσP_norm : ‖σPert y‖ = 1 :=
      norm_smul_add_rot90_eq_one hy_ne (by norm_num) hb_sq
    have hηP_norm : ‖σPert y + y‖ = 1 := by
      have hsum_eq : σPert y + y =
          (1 / 2 : ℝ) • y + (Real.sqrt (1 - ‖y‖ ^ 2 / 4) / ‖y‖) • rot90 y := by
        dsimp only [σPert]; module
      rw [hsum_eq]
      exact norm_smul_add_rot90_eq_one hy_ne (by norm_num) hb_sq
    have hσP_S1 : σPert y ∈ sigmaOne 1 witnessTwoOmega witnessTwoNu := by
      refine mem_sigmaOne.2 ⟨mem_hemisphere.2 ⟨hσP_norm, hy_ω⟩, ?_⟩
      rw [mem_hemisphere, not_and, not_lt, inner_householderReflect_left]
      exact fun _ ↦ hy_Hω.le
    have hy1 : y ∈ regionYOne 1 witnessTwoOmega witnessTwoNu :=
      mem_regionYOne.2 ⟨σPert y + y, mem_hemisphere.2 ⟨hηP_norm, hy_ed⟩, σPert y, hσP_S1,
        by abel⟩
    have hnot_tilde : y ∉ tildeY 1 witnessTwoOmega witnessTwoNu := fun ht ↦
      (tildeY_subset_regionYTwo_sdiff_regionYOne 1 witnessTwoOmega norm_witnessTwoNu ht).2 hy1
    exact ⟨⟨hy1, hy2⟩, hnot_tilde⟩
  have hvol : 0 < MeasureTheory.volume (Metric.ball y₀ r) :=
    Metric.measure_ball_pos MeasureTheory.volume y₀ hr_pos
  exact ⟨⟨hσ₁_S1, hσ₁_neghem⟩, ⟨hσ₂_sig, hσ₂_neghem⟩, r, hr_pos, hball_sub, hvol,
    hvol.trans_le (MeasureTheory.measure_mono hball_sub),
    fun b g hg y hy ↦ eq_zero_on_regionYOne_of_isHomSolution hg y (hball_sub hy).1.1⟩

/-! ### Item 5: Minus-sign errata in `appendix.tex:168` and `uniqueness.tex:227` -/

/-- Smooth radially constant coefficient `b(x) = exp(x₀ / ‖x‖)` on `Euc 3 \ {0}`. -/
noncomputable def bExpFirst (x : Euc 3) : ℂ :=
  Complex.exp ((x 0 / ‖x‖ : ℝ) : ℂ)

theorem bExpFirst_def (x : Euc 3) :
    bExpFirst x = Complex.exp ((x 0 / ‖x‖ : ℝ) : ℂ) :=
  rfl

@[simp, grind =]
theorem bExpFirst_apply (x : Euc 3) :
    bExpFirst x = Complex.exp ((x 0 / ‖x‖ : ℝ) : ℂ) :=
  rfl

/-- Real-valued smooth logarithm branch `c(x) = x₀ / ‖x‖` of `bExpFirst` on `Euc 3 \ {0}`. -/
noncomputable def cFirst (x : Euc 3) : ℂ :=
  ((x 0 / ‖x‖ : ℝ) : ℂ)

theorem cFirst_def (x : Euc 3) :
    cFirst x = ((x 0 / ‖x‖ : ℝ) : ℂ) :=
  rfl

@[simp, grind =]
theorem cFirst_apply (x : Euc 3) :
    cFirst x = ((x 0 / ‖x‖ : ℝ) : ℂ) :=
  rfl

private lemma witness_threeDim_setup :
    let ω : Euc 3 := stdLastBasis 3
    let ν : Euc 3 := EuclideanSpace.single 0 (1 : ℝ)
    let σ : Euc 3 := WithLp.toLp 2 ![1 / 3, 2 / 3, 2 / 3]
    let η : Euc 3 := WithLp.toLp 2 ![1 / 3, -(2 / 3 : ℝ), 2 / 3]
    ‖ω‖ = 1 ∧ ‖ν‖ = 1 ∧ η ∈ hemisphere 1 (stdLastBasis 3) ∧ σ ∈ sigmaTwo 1 ω ν ∧
      LinearIndependent ℝ ![η, σ, ν] := by
  intro ω ν σ η
  have hω : ‖ω‖ = 1 := norm_stdLastBasis (by norm_num)
  have hν : ‖ν‖ = 1 := by simp [ν, PiLp.norm_single]
  have hσ_norm : ‖σ‖ = 1 := norm_eq_of_sq_three (by norm_num) (by simp [σ]; norm_num)
  have hη_norm : ‖η‖ = 1 := norm_eq_of_sq_three (by norm_num) (by simp [η]; norm_num)
  have hη_hem : η ∈ hemisphere 1 (stdLastBasis 3) :=
    mem_hemisphere.2 ⟨hη_norm, by rw [inner_stdLastBasis_right (by norm_num)]; simp [η]⟩
  have hσ_sig : σ ∈ sigmaTwo 1 ω ν := by
    refine mem_sigmaTwo.2 ⟨mem_hemisphere.2
        ⟨hσ_norm, by rw [inner_stdLastBasis_right (by norm_num)]; simp [σ]⟩,
      (mem_hemisphere_householderReflect_iff hν).2 ⟨hσ_norm, by
        rw [householderReflect_def, inner_three_eq, inner_three_eq]
        simp [ω, ν, σ, stdLastBasis_succ]⟩⟩
  have hlin : LinearIndependent ℝ ![η, σ, ν] := by
    rw [← triple_product_ne_zero_iff_linearIndependent, inner_three_eq]; simp [η, σ, ν]
  exact ⟨hω, hν, hη_hem, hσ_sig, hlin⟩

private lemma hasFDerivAt_norm_of_ne_zero {x : Euc 3} (hx : x ≠ 0) :
    HasFDerivAt (norm : Euc 3 → ℝ) ((1 / ‖x‖) • innerSL ℝ x) x := by
  have hsq : HasFDerivAt (fun y : Euc 3 ↦ ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
    refine (hasStrictFDerivAt_norm_sq x).hasFDerivAt.congr_fderiv ?_
    ext v
    simp [two_smul]
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * ‖x‖)) (‖x‖ ^ 2) := by
    have h := Real.hasDerivAt_sqrt (pow_ne_zero 2 (norm_ne_zero_iff.2 hx))
    simpa [Real.sqrt_sq (norm_nonneg x), div_eq_mul_inv] using h
  have hcomp := (hsqrt.comp_hasFDerivAt x hsq).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ (Real.sqrt_sq (norm_nonneg y)).symm)
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
  have hx_ne : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  field_simp [hx_ne]

private lemma contDiffAt_norm_of_ne_zero {x : Euc 3} (hx : x ≠ 0) :
    ContDiffAt ℝ ⊤ (norm : Euc 3 → ℝ) x := by
  have hsq : ContDiff ℝ ⊤ (fun y : Euc 3 ↦ ‖y‖ ^ 2) := contDiff_id.norm_sq ℝ
  have hpos : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hx)
  have hsqrt : ContDiffAt ℝ ⊤ Real.sqrt (‖x‖ ^ 2) := Real.contDiffAt_sqrt hpos
  have hcomp := hsqrt.comp x hsq.contDiffAt
  refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
  exact (Real.sqrt_sq (norm_nonneg y)).symm

private lemma contDiffOn_cFirst_ne_zero :
    ContDiffOn ℝ ⊤ cFirst {x : Euc 3 | x ≠ 0} := by
  intro x hx
  have hnum : ContDiffAt ℝ ⊤ (fun y : Euc 3 ↦ y 0) x :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 0).contDiff.contDiffAt
  have hden : ContDiffAt ℝ ⊤ (norm : Euc 3 → ℝ) x := contDiffAt_norm_of_ne_zero hx
  have hdiv : ContDiffAt ℝ ⊤ (fun y : Euc 3 ↦ y 0 / ‖y‖) x :=
    hnum.div hden (norm_ne_zero_iff.2 hx)
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp x hdiv).contDiffWithinAt

private lemma bExpFirst_properties :
    let ω : Euc 3 := stdLastBasis 3
    let ν : Euc 3 := EuclideanSpace.single 0 (1 : ℝ)
    let σ : Euc 3 := WithLp.toLp 2 ![1 / 3, 2 / 3, 2 / 3]
    let η : Euc 3 := WithLp.toLp 2 ![1 / 3, -(2 / 3 : ℝ), 2 / 3]
    IsRadialOnSigmaTwo 1 ω ν (1 / 2) bExpFirst ∧
      NonvanishingOnSigmaTwoNbhd 1 ω ν (1 / 2) bExpFirst ∧
      ContDiffOn ℝ ⊤ bExpFirst (sigmaTwoNbhd 1 ω ν (1 / 2)) ∧
      ContDiffOn ℝ ⊤ cFirst (sigmaTwoNbhd 1 ω ν (1 / 2)) ∧
      (∀ x ∈ sigmaTwoNbhd 1 ω ν (1 / 2), Complex.exp (cFirst x) = bExpFirst x) ∧
      (∀ w ∈ threeDimNbhdU 1 ω ν η σ,
        ∀ δ ∈ threeDimNbhdJ 1 ω ν η σ,
        ∀ ε ∈ threeDimNbhdJ 1 ω ν η σ,
          bExpFirst (threeDimSigmaHat 1 ω ν η σ (w, δ, ε)) /
              bExpFirst (threeDimSigmaHat 1 ω ν η σ (w, 0, ε)) =
            bExpFirst (threeDimSigmaHat 1 ω ν η σ (w, δ, 0)) /
              bExpFirst (threeDimSigmaHat 1 ω ν η σ (w, 0, 0))) := by
  intro ω ν σ η
  obtain ⟨_, hν, hη_hem, hσ_sig, hlin⟩ := witness_threeDim_setup
  change η ∈ hemisphere 1 (stdLastBasis 3) at hη_hem
  change σ ∈ sigmaTwo 1 ω ν at hσ_sig
  change LinearIndependent ℝ ![η, σ, ν] at hlin
  have hrad : IsRadialOnSigmaTwo 1 ω ν (1 / 2) bExpFirst := by
    intro τ hτ c hc
    have hτn : ‖τ‖ = 1 := norm_eq_of_mem_hemisphere (sigmaTwo_subset_hemisphere _ _ _ hτ)
    have hc0 : 0 < c := by linarith [hc.1]
    simp only [bExpFirst_apply, PiLp.smul_apply, smul_eq_mul, norm_smul,
      Real.norm_of_nonneg hc0.le, hτn, mul_one, div_one]
    have hdiv : c * τ 0 / c = τ 0 := by field_simp [hc0.ne']
    rw [hdiv]
  have hnv : NonvanishingOnSigmaTwoNbhd 1 ω ν (1 / 2) bExpFirst := fun _ _ ↦ by
    rw [bExpFirst_apply]
    exact Complex.exp_ne_zero _
  have hsub_ne : sigmaTwoNbhd 1 ω ν (1 / 2) ⊆ {x : Euc 3 | x ≠ 0} := by
    rintro x ⟨τ, hτ, c, hc, rfl⟩
    have hτn : ‖τ‖ = 1 := norm_eq_of_mem_hemisphere (sigmaTwo_subset_hemisphere _ _ _ hτ)
    have hc0 : 0 < c := by linarith [hc.1]
    intro h0
    have hnorm0 : ‖c • τ‖ = 0 := by rw [h0, norm_zero]
    rw [norm_smul, Real.norm_of_nonneg hc0.le, hτn, mul_one] at hnorm0
    linarith
  have hc_cd : ContDiffOn ℝ ⊤ cFirst (sigmaTwoNbhd 1 ω ν (1 / 2)) :=
    contDiffOn_cFirst_ne_zero.mono hsub_ne
  have hb_cd : ContDiffOn ℝ ⊤ bExpFirst (sigmaTwoNbhd 1 ω ν (1 / 2)) := by
    have heq : bExpFirst = fun x ↦ Complex.exp (cFirst x) := by
      ext x; simp [bExpFirst_apply, cFirst_apply]
    rw [heq]
    exact hc_cd.cexp
  have hexp : ∀ x ∈ sigmaTwoNbhd 1 ω ν (1 / 2), Complex.exp (cFirst x) = bExpFirst x :=
    fun _ _ ↦ rfl
  have heqB : ∀ w ∈ threeDimNbhdU 1 ω ν η σ,
      ∀ δ ∈ threeDimNbhdJ 1 ω ν η σ,
      ∀ ε ∈ threeDimNbhdJ 1 ω ν η σ,
        bExpFirst (threeDimSigmaHat 1 ω ν η σ (w, δ, ε)) /
            bExpFirst (threeDimSigmaHat 1 ω ν η σ (w, 0, ε)) =
          bExpFirst (threeDimSigmaHat 1 ω ν η σ (w, δ, 0)) /
            bExpFirst (threeDimSigmaHat 1 ω ν η σ (w, 0, 0)) := by
    intro w hw δ hδ ε hε
    have h0J : (0 : ℝ) ∈ threeDimNbhdJ 1 ω ν η σ := zero_mem_threeDimNbhdJ 1 ω ν η σ
    have hcoord_nu : ∀ δ' ∈ threeDimNbhdJ 1 ω ν η σ, ∀ ε' ∈ threeDimNbhdJ 1 ω ν η σ,
        threeDimSigmaHat 1 ω ν η σ (w, δ', ε') 0 = ⟪σ, ν⟫_ℝ + (ε' - δ') / 2 ∧
        ‖threeDimSigmaHat 1 ω ν η σ (w, δ', ε')‖ = 1 := by
      intro δ' hδ' ε' hε'
      have hq : (w, δ', ε') ∈ threeDimNbhdU 1 ω ν η σ ×ˢ
          (threeDimNbhdJ 1 ω ν η σ ×ˢ threeDimNbhdJ 1 ω ν η σ) := ⟨hw, hδ', hε'⟩
      have hσq_sig := threeDimSigmaHat_mem_sigmaTwo one_pos hν hη_hem hσ_sig hlin hq
      have hσq_norm : ‖threeDimSigmaHat 1 ω ν η σ (w, δ', ε')‖ = 1 :=
        norm_eq_of_mem_hemisphere (sigmaTwo_subset_hemisphere _ _ _ hσq_sig)
      have h1 := threeDimEtaHat_sub_threeDimSigmaHat one_pos hν hη_hem hσ_sig hlin hq
      have h2 := threeDimEtaHat_sub_householderReflect_threeDimSigmaHat
        one_pos hν hη_hem hσ_sig hlin hq
      have hsub : householderReflect ν (threeDimSigmaHat 1 ω ν η σ (w, δ', ε')) -
          threeDimSigmaHat 1 ω ν η σ (w, δ', ε') =
          householderReflect ν σ - σ + (δ' - ε') • ν := by
        have ha : (threeDimEtaHat 1 ω ν η σ (w, δ', ε') -
            threeDimSigmaHat 1 ω ν η σ (w, δ', ε')) -
            (threeDimEtaHat 1 ω ν η σ (w, δ', ε') -
              householderReflect ν (threeDimSigmaHat 1 ω ν η σ (w, δ', ε'))) =
            ((η - σ) + w + δ' • ν) - ((η - householderReflect ν σ) + w + ε' • ν) := by
          rw [h1, h2]
        linear_combination (norm := module) ha
      rw [householderReflect_def, householderReflect_def] at hsub
      have hvec : (-2 * ⟪threeDimSigmaHat 1 ω ν η σ (w, δ', ε'), ν⟫_ℝ) • ν =
          (-2 * ⟪σ, ν⟫_ℝ + δ' - ε') • ν := by
        linear_combination (norm := module) hsub
      have hin := congrArg (fun v : Euc 3 ↦ ⟪v, ν⟫_ℝ) hvec
      have hν_sq : ‖ν‖ ^ 2 = 1 := by rw [hν, one_pow]
      simp only [real_inner_smul_left, real_inner_self_eq_norm_sq, hν_sq, mul_one] at hin
      have hinner_q : threeDimSigmaHat 1 ω ν η σ (w, δ', ε') 0 =
          ⟪threeDimSigmaHat 1 ω ν η σ (w, δ', ε'), ν⟫_ℝ := by
        rw [inner_three_eq]
        simp [ν]
      exact ⟨by linarith, hσq_norm⟩
    obtain ⟨hc_de, hn_de⟩ := hcoord_nu δ hδ ε hε
    obtain ⟨hc_0e, hn_0e⟩ := hcoord_nu 0 h0J ε hε
    obtain ⟨hc_d0, hn_d0⟩ := hcoord_nu δ hδ 0 h0J
    obtain ⟨hc_00, hn_00⟩ := hcoord_nu 0 h0J 0 h0J
    simp only [bExpFirst_apply, hc_de, hn_de, hc_0e, hn_0e, hc_d0, hn_d0, hc_00, hn_00, div_one,
      ← Complex.exp_sub]
    congr 1
    push_cast
    ring
  exact ⟨hrad, hnv, hb_cd, hc_cd, hexp, heqB⟩

private lemma fderiv_cFirst_eq {x : Euc 3} (hx : x ≠ 0) (v : Euc 3) :
    fderiv ℝ cFirst x v = (((v 0 / ‖x‖ - x 0 * ⟪x, v⟫_ℝ / ‖x‖ ^ 3 : ℝ) : ℂ)) := by
  have hnum : HasFDerivAt (fun y : Euc 3 ↦ y 0)
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 0) x :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 0).hasFDerivAt
  have hden : HasFDerivAt (norm : Euc 3 → ℝ) ((1 / ‖x‖) • innerSL ℝ x) x :=
    hasFDerivAt_norm_of_ne_zero hx
  have hinv : HasFDerivAt (fun y : Euc 3 ↦ ‖y‖⁻¹)
      (-(‖x‖ ^ 2)⁻¹ • ((1 / ‖x‖) • innerSL ℝ x)) x :=
    (hasDerivAt_inv (norm_ne_zero_iff.2 hx)).comp_hasFDerivAt x hden
  have hdiv : HasFDerivAt (fun y : Euc 3 ↦ y 0 / ‖y‖)
      (x 0 • (-(‖x‖ ^ 2)⁻¹ • ((1 / ‖x‖) • innerSL ℝ x)) +
        ‖x‖⁻¹ • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 0) x :=
    (hnum.fun_mul hinv).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ (div_eq_mul_inv (y 0) ‖y‖).symm)
  have hc : HasFDerivAt cFirst
      (Complex.ofRealCLM ∘L
        (x 0 • (-(‖x‖ ^ 2)⁻¹ • ((1 / ‖x‖) • innerSL ℝ x)) +
          ‖x‖⁻¹ • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 0)) x :=
    (Complex.ofRealCLM.hasFDerivAt.comp x hdiv).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  rw [hc.fderiv]
  simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    add_apply, smul_apply, smul_eq_mul, PiLp.proj_apply, innerSL_apply_apply]
  have hx_ne : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  congr 1
  field_simp [hx_ne]
  ring

private lemma snd_fderiv_cFirst_at_unit_ortho {σ u v : Euc 3} (hσ : ‖σ‖ = 1)
    (hu : ⟪σ, u⟫_ℝ = 0) (hv : ⟪σ, v⟫_ℝ = 0) :
    fderiv ℝ (fderiv ℝ cFirst) σ u v = ((-(σ 0 * ⟪u, v⟫_ℝ) : ℝ) : ℂ) := by
  have hσ_ne : σ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hσ; norm_num at hσ
  have hcd : ContDiffAt ℝ 2 cFirst σ :=
    (contDiffOn_cFirst_ne_zero.contDiffAt (isOpen_ne.mem_nhds hσ_ne)).of_le (by simp)
  have hcurve : HasDerivAt (fun t : ℝ ↦ σ + t • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add σ
  have hfc : HasFDerivAt (fun y : Euc 3 ↦ fderiv ℝ cFirst y v)
      ((fderiv ℝ (fderiv ℝ cFirst) σ).flip v) (σ + (0 : ℝ) • u) := by
    simpa using hcd.hasFDerivAt_fderiv_apply le_rfl v
  have hderiv_lhs : HasDerivAt (fun t : ℝ ↦ fderiv ℝ cFirst (σ + t • u) v)
      (fderiv ℝ (fderiv ℝ cFirst) σ u v) 0 := by
    have hcomp := hfc.comp_hasDerivAt 0 hcurve
    exact hcomp.congr_deriv (ContinuousLinearMap.flip_apply _ _ _)
  let r : ℝ → ℝ := fun t ↦ 1 + t ^ 2 * ‖u‖ ^ 2
  have hr_pos (t : ℝ) : 0 < r t := by dsimp only [r]; positivity
  have hnorm_curve (t : ℝ) : ‖σ + t • u‖ = Real.sqrt (r t) := by
    have hsq : ‖σ + t • u‖ ^ 2 = r t := by
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, real_inner_smul_right, hu, hσ]
      simp only [mul_zero, mul_pow, sq_abs, r]; ring
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hcurve_ne (t : ℝ) : σ + t • u ≠ 0 := fun h0 ↦ by
    have h := hnorm_curve t; rw [h0, norm_zero] at h
    exact (Real.sqrt_pos.2 (hr_pos t)).ne' h.symm
  have hr_deriv : HasDerivAt r 0 0 := by
    simpa [r] using (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (‖u‖ ^ 2)).const_add (1 : ℝ)
  have hsqrt_deriv : HasDerivAt (fun t ↦ Real.sqrt (r t)) 0 0 :=
    ((Real.hasDerivAt_sqrt (hr_pos 0).ne').comp 0 hr_deriv).congr_deriv (by simp)
  have hsqrt3_deriv : HasDerivAt (fun t ↦ (Real.sqrt (r t)) ^ 3) 0 0 :=
    (hsqrt_deriv.pow 3).congr_deriv (by simp)
  have hterm1 : HasDerivAt (fun t ↦ v 0 / Real.sqrt (r t)) 0 0 :=
    ((hasDerivAt_const 0 (v 0)).div hsqrt_deriv
      (Real.sqrt_pos.2 (hr_pos 0)).ne').congr_deriv (by simp)
  have hnum2 : HasDerivAt (fun t : ℝ ↦ (σ + t • u) 0 * ⟪σ + t • u, v⟫_ℝ) (σ 0 * ⟪u, v⟫_ℝ) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ σ 0 + t * u 0) (u 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (u 0)).const_add (σ 0)
    have h2 : HasDerivAt (fun t : ℝ ↦ t * ⟪u, v⟫_ℝ) ⟪u, v⟫_ℝ 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const ⟪u, v⟫_ℝ
    refine ((h1.fun_mul h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
      simp [inner_add_left, real_inner_smul_left, hv])).congr_deriv (by ring)
  have hterm2 : HasDerivAt
      (fun t : ℝ ↦ (σ + t • u) 0 * ⟪σ + t • u, v⟫_ℝ / (Real.sqrt (r t)) ^ 3)
      (σ 0 * ⟪u, v⟫_ℝ) 0 :=
    (hnum2.div hsqrt3_deriv
      (pow_ne_zero 3 (Real.sqrt_pos.2 (hr_pos 0)).ne')).congr_deriv (by simp [r])
  have hdiff : HasDerivAt
      (fun t : ℝ ↦ ((v 0 / Real.sqrt (r t) -
        (σ + t • u) 0 * ⟪σ + t • u, v⟫_ℝ / (Real.sqrt (r t)) ^ 3 : ℝ) : ℂ))
      ((-(σ 0 * ⟪u, v⟫_ℝ) : ℝ) : ℂ) 0 :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (hterm1.fun_sub hterm2)).congr_deriv
      (by simp only [Complex.ofRealCLM_apply, zero_sub, Complex.ofReal_neg])
  have heq : (fun t : ℝ ↦ fderiv ℝ cFirst (σ + t • u) v) =
      fun t : ℝ ↦ ((v 0 / Real.sqrt (r t) -
        (σ + t • u) 0 * ⟪σ + t • u, v⟫_ℝ / (Real.sqrt (r t)) ^ 3 : ℝ) : ℂ) := by
    ext t; rw [fderiv_cFirst_eq (hcurve_ne t) v, hnorm_curve t]
  rw [heq] at hderiv_lhs
  exact hderiv_lhs.unique hdiff

/-- Counterexample showing that the printed minus-sign formula in `appendix.tex` line 168
(`\label{thSigmaSimple}`) is strictly unequal to
`partialDelta (threeDimSigmaHat 1 ω ν η σ) (0, 0, 0)`. -/
theorem erratum_thSigmaSimple_minus_sign :
    let ω : Euc 3 := stdLastBasis 3
    let ν : Euc 3 := EuclideanSpace.single 0 (1 : ℝ)
    let σ : Euc 3 := WithLp.toLp 2 ![1 / 3, 2 / 3, 2 / 3]
    let η : Euc 3 := WithLp.toLp 2 ![1 / 3, -(2 / 3 : ℝ), 2 / 3]
    ‖ω‖ = 1 ∧ ‖ν‖ = 1 ∧ η ∈ hemisphere 1 (stdLastBasis 3) ∧ σ ∈ sigmaTwo 1 ω ν ∧
      LinearIndependent ℝ ![η, σ, ν] ∧
      (-(1 / 2 : ℝ) * coeffMu ν σ η) • cross3 η σ -
          (coeffMu ν σ η * ⟪η, ν⟫_ℝ) • cross3 ν σ ≠
        partialDelta (threeDimSigmaHat 1 ω ν η σ) (0, 0, 0) := by
  intro ω ν σ η
  obtain ⟨hω, hν, hη_hem, hσ_sig, hlin⟩ := witness_threeDim_setup
  change ‖ω‖ = 1 at hω; change ‖ν‖ = 1 at hν
  change η ∈ hemisphere 1 (stdLastBasis 3) at hη_hem
  change σ ∈ sigmaTwo 1 ω ν at hσ_sig
  change LinearIndependent ℝ ![η, σ, ν] at hlin
  refine ⟨hω, hν, hη_hem, hσ_sig, hlin, ?_⟩
  have htrue := partialDelta_threeDimSigmaHat_eq one_pos hν hη_hem hσ_sig hlin hη_hem
    (by simpa using zero_mem_threeDimNbhdU 1 ω ν η σ)
  rw [neg_add_cancel] at htrue
  rw [htrue]
  intro heq
  have hdiff : ((2 * (coeffMu ν σ η * ⟪η, ν⟫_ℝ)) • cross3 ν σ : Euc 3) = 0 := by
    have h1 := sub_eq_zero.2 heq; linear_combination (norm := module) -h1
  have h1 := congrArg (fun v : Euc 3 ↦ v 1) hdiff
  have hmu : coeffMu ν σ η = -(9 / 8 : ℝ) := by
    rw [coeffMu_def, inner_three_eq]; simp [ν, η, σ]; norm_num
  have hη_ν : ⟪η, ν⟫_ℝ = 1 / 3 := by rw [inner_three_eq]; simp [η, ν]
  have hcross1 : cross3 ν σ 1 = -(2 / 3 : ℝ) := by simp [ν, σ]
  simp only [PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, hmu, hη_ν, hcross1] at h1
  norm_num at h1

/-- Counterexample showing that the printed minus-sign expression in `uniqueness.tex` line 227
(`\label{thB}`) is strictly nonzero on a valid `(ω, ν, η, σ, bExpFirst, cFirst)` configuration
satisfying every hypothesis of `thB` (including `eqB`). -/
theorem erratum_thB_minus_sign :
    let ω : Euc 3 := stdLastBasis 3
    let ν : Euc 3 := EuclideanSpace.single 0 (1 : ℝ)
    let σ : Euc 3 := WithLp.toLp 2 ![1 / 3, 2 / 3, 2 / 3]
    let η : Euc 3 := WithLp.toLp 2 ![1 / 3, -(2 / 3 : ℝ), 2 / 3]
    let printedLhs : ℂ :=
      (-((1 / (2 * coeffMu ν σ η) : ℝ) : ℂ)) *
          fderiv ℝ (fderiv ℝ cFirst) σ (cross3 η σ) (cross3 η σ) -
        ((⟪η, ν⟫_ℝ / coeffMu ν σ η : ℝ) : ℂ) *
          fderiv ℝ (fderiv ℝ cFirst) σ (cross3 η σ) (cross3 ν σ) +
        (coeffAlpha ν σ η : ℂ) * fderiv ℝ cFirst σ (cross3 η σ) +
        (coeffBeta 1 ν σ η : ℂ) * fderiv ℝ cFirst σ (cross3 ν σ)
    IsRadialOnSigmaTwo 1 ω ν (1 / 2) bExpFirst ∧
      NonvanishingOnSigmaTwoNbhd 1 ω ν (1 / 2) bExpFirst ∧
      ContDiffOn ℝ ⊤ bExpFirst (sigmaTwoNbhd 1 ω ν (1 / 2)) ∧
      ContDiffOn ℝ ⊤ cFirst (sigmaTwoNbhd 1 ω ν (1 / 2)) ∧
      (∀ x ∈ sigmaTwoNbhd 1 ω ν (1 / 2), Complex.exp (cFirst x) = bExpFirst x) ∧
      ‖ω‖ = 1 ∧ ‖ν‖ = 1 ∧ η ∈ hemisphere 1 (stdLastBasis 3) ∧ σ ∈ sigmaTwo 1 ω ν ∧
      LinearIndependent ℝ ![η, σ, ν] ∧
      (∀ w ∈ threeDimNbhdU 1 ω ν η σ,
        ∀ δ ∈ threeDimNbhdJ 1 ω ν η σ,
        ∀ ε ∈ threeDimNbhdJ 1 ω ν η σ,
          bExpFirst (threeDimSigmaHat 1 ω ν η σ (w, δ, ε)) /
              bExpFirst (threeDimSigmaHat 1 ω ν η σ (w, 0, ε)) =
            bExpFirst (threeDimSigmaHat 1 ω ν η σ (w, δ, 0)) /
              bExpFirst (threeDimSigmaHat 1 ω ν η σ (w, 0, 0))) ∧
      printedLhs = -2 * ((⟪η, ν⟫_ℝ / coeffMu ν σ η : ℝ) : ℂ) *
          fderiv ℝ (fderiv ℝ cFirst) σ (cross3 η σ) (cross3 ν σ) ∧
      printedLhs ≠ 0 := by
  intro ω ν σ η printedLhs
  obtain ⟨hω, hν, hη_hem, hσ_sig, hlin⟩ := witness_threeDim_setup
  change ‖ω‖ = 1 at hω
  change ‖ν‖ = 1 at hν
  change η ∈ hemisphere 1 (stdLastBasis 3) at hη_hem
  change σ ∈ sigmaTwo 1 ω ν at hσ_sig
  change LinearIndependent ℝ ![η, σ, ν] at hlin
  obtain ⟨hrad, hnv, hb_cd, hc_cd, hexp, heqB⟩ := bExpFirst_properties
  have hS_open : IsOpen (sigmaTwoNbhd 1 ω ν (1 / 2)) :=
    isOpen_sigmaTwoNbhd one_pos hν (by norm_num)
  have hσ_mem : σ ∈ sigmaTwoNbhd 1 ω ν (1 / 2) := subset_sigmaTwoNbhd (by norm_num) hσ_sig
  have hthB := thB one_pos hν (by norm_num) (by norm_num) hrad hnv
    (hb_cd.of_le (by simp)) hη_hem hσ_sig hlin Set.Subset.rfl (isOpen_threeDimNbhdJ 1 ω ν η σ)
    (zero_mem_threeDimNbhdJ 1 ω ν η σ) Set.Subset.rfl heqB hS_open hσ_mem
    (hc_cd.of_le (by simp)) hexp hη_hem
    (by rw [neg_add_cancel]; exact zero_mem_threeDimNbhdU 1 ω ν η σ)
  have hprinted_eq : printedLhs = -2 * ((⟪η, ν⟫_ℝ / coeffMu ν σ η : ℝ) : ℂ) *
      fderiv ℝ (fderiv ℝ cFirst) σ (cross3 η σ) (cross3 ν σ) := by
    dsimp only [printedLhs]
    linear_combination hthB
  have hσ_norm : ‖σ‖ = 1 := norm_eq_of_mem_hemisphere (sigmaTwo_subset_hemisphere _ _ _ hσ_sig)
  have hsnd :
      fderiv ℝ (fderiv ℝ cFirst) σ (cross3 η σ) (cross3 ν σ) = ((-(8 / 81 : ℝ) : ℝ) : ℂ) := by
    rw [snd_fderiv_cFirst_at_unit_ortho hσ_norm (inner_cross3_right η σ) (inner_cross3_right ν σ)]
    have hinner : ⟪cross3 η σ, cross3 ν σ⟫_ℝ = 8 / 27 := by
      rw [inner_three_eq]; simp [η, σ, ν]; norm_num
    rw [hinner, show σ 0 = 1 / 3 from rfl]
    norm_num
  have hmu : coeffMu ν σ η = -(9 / 8 : ℝ) := by
    rw [coeffMu_def, inner_three_eq]; simp [ν, η, σ]; norm_num
  have hη_ν : ⟪η, ν⟫_ℝ = 1 / 3 := by rw [inner_three_eq]; simp [η, ν]
  refine ⟨hrad, hnv, hb_cd, hc_cd, hexp, hω, hν, hη_hem, hσ_sig, hlin, heqB, hprinted_eq, ?_⟩
  rw [hprinted_eq, hsnd, hmu, hη_ν]
  intro h0
  have hre := congrArg Complex.re h0
  norm_num at hre

end Papers.arxiv_2602_17344

end
