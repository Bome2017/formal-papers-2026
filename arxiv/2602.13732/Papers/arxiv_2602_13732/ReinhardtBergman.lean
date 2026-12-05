module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chika Hayashida, Joe Kamimoto, "Unbounded
   Reinhardt domains with finite-dimensional Bergman spaces in $\C^n$", arXiv:2602.13732,
   https://arxiv.org/abs/2602.13732, DOI: https://doi.org/10.1007/s12220-025-02297-6. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeveralComplexVariables.MonomialSeries.Abel
public import PaperLib.Analysis.SeveralComplexVariables.MonomialSeries.CauchyTaylor
public import PaperLib.Analysis.SeveralComplexVariables.Reinhardt
public import PaperLib.Geometry.BoundedSymmetricDomain.BergmanKernel
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.SeveralComplexVariables.HolomorphicIntegral
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.WithLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.LinearAlgebra.Complex.Determinant
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Reinhardt Bergman Monomials, Polytorus Projections, and Finite-Dimensional Spanning

This module develops under standard Lean axioms the general monomial and polytorus theory for
Bergman spaces `Complex.bergmanSpace` and Bergman reproducing kernels `Complex.bergmanKernel` on
open connected Reinhardt domains `Ω ⊆ EuclideanSpace ℂ (Fin n)` containing the origin, equipped
with the product Lebesgue measure `Complex.piLpMeasure (fun _ : Fin n ↦ (volume : Measure ℂ))`.

## Main declarations

* `Papers.arxiv_2602_13732.multiIndexNorm`, `Papers.arxiv_2602_13732.monomialFn`,
  `Papers.arxiv_2602_13732.polytorusRot`,
  `Papers.arxiv_2602_13732.measurePreserving_polytorusRot`,
  `Papers.arxiv_2602_13732.measurePreserving_polytorusRot_restrict`:
  multi-index length `|p|`, holomorphic monomials `z^p` on `EuclideanSpace ℂ (Fin n)`, and
  Lebesgue-measure-preserving polytorus rotations.
* `Papers.arxiv_2602_13732.integral_conj_monomialFn_mul_eq_zero`,
  `Papers.arxiv_2602_13732.integral_norm_monomialFn_sq_pos`,
  `Papers.arxiv_2602_13732.norm_monomialFn_Lp_pos`:
  pairwise `L²` orthogonality of distinct monomials on measurable Reinhardt sets and strict `L²`
  positivity on nonempty open sets.
* `Papers.arxiv_2602_13732.ν_torus`, `Papers.arxiv_2602_13732.ν_torus_def`,
  `Papers.arxiv_2602_13732.polytorusProj`,
  `Papers.arxiv_2602_13732.differentiableOn_polytorusProj`,
  `Papers.arxiv_2602_13732.polytorusProj_eq_taylorCoeff_mul_monomialFn`,
  `Papers.arxiv_2602_13732.memLp_taylorCoeff_mul_monomialFn`,
  `Papers.arxiv_2602_13732.memLp_monomialFn_of_taylorCoeff_ne_zero`:
  normalized polytorus Fourier projection, holomorphicity on Reinhardt domains, global identity
  with the origin Taylor monomial on connected open Reinhardt domains containing `0`, and `L²`
  inheritance of nonzero Taylor monomials.
* `Papers.arxiv_2602_13732.reinhardt_integral_eq_measureReal_mul_eval_zero`,
  `Papers.arxiv_2602_13732.reinhardt_bergmanKernel_zero_right`,
  `Papers.arxiv_2602_13732.reinhardt_integral_conj_coord_mul_eq`:
  origin reproducing integral identities on finite-measure and coordinate-square-integrable
  connected open Reinhardt domains containing `0` (not assumed bounded).
* `Papers.arxiv_2602_13732.representative_eq_sum_monomialFn_of_memLp_iff`,
  `Papers.arxiv_2602_13732.bergmanSpace_eq_span_of_memLp_iff`,
  `Papers.arxiv_2602_13732.bergmanSpace_eq_bot_of_not_memLp`,
  `Papers.arxiv_2602_13732.finiteDimensional_bergmanSpace_of_memLp_iff`,
  `Papers.arxiv_2602_13732.finrank_bergmanSpace_of_memLp_iff`,
  `Papers.arxiv_2602_13732.bergmanKernel_eq_sum_monomialFn_of_memLp_iff`,
  `Papers.arxiv_2602_13732.multiIndicesLe`,
  `Papers.arxiv_2602_13732.card_multiIndices_le`,
  `Papers.arxiv_2602_13732.bergmanKernel_of_memLp_iff_le_one`:
  finite-monomial Bergman space spanning, dimension formula, finite-sum Bergman kernel formula,
  multi-index stars-and-bars count `Nat.choose (n + k) k`, and degree `≤ 1` kernel specialization.

## Source correspondence

* Section 1 (*Notation and symbols*): `multiIndexNorm`, `monomialFn`.
* Section 2 (*Dimensions of the Bergman spaces*): polytorus Fourier projection, Wiegerinck's
  monomial spanning argument on Reinhardt domains containing `0`, and the multi-index cardinality
  formula `Nat.choose (n + k) k`.
* Section 3 (*Holomorphic sectional curvatures of the Bergman metrics*): explicit orthogonal
  monomial expansion of `Complex.bergmanKernel`, including degree `≤ 1` specialization.
* Section 4 (*Holomorphic automorphism groups*): origin reproducing identities for `1` and `z_j`
  on general Reinhardt domains containing `0`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped ComplexConjugate ENNReal NNReal Topology

namespace Papers.arxiv_2602_13732

/-! ### Part 1: Multi-index Monomials and Polytorus Rotations -/

/-- Total degree `|p| = ∑ i, p i` of a multi-index `p : Fin n → ℕ`. -/
def multiIndexNorm {n : ℕ} (p : Fin n → ℕ) : ℕ := ∑ i : Fin n, p i

/-- Definitional unfolding of `multiIndexNorm`. -/
theorem multiIndexNorm_def {n : ℕ} (p : Fin n → ℕ) : multiIndexNorm p = ∑ i : Fin n, p i := by rfl

/-- The zero multi-index has total degree `0`. -/
@[simp, grind =] theorem multiIndexNorm_zero {n : ℕ} : multiIndexNorm (0 : Fin n → ℕ) = 0 := by
  simp [multiIndexNorm_def]

/-- A single-coordinate multi-index `Pi.single j m` has total degree `m`. -/
@[simp, grind =] theorem multiIndexNorm_single {n : ℕ} (j : Fin n) (m : ℕ) :
    multiIndexNorm (Pi.single j m) = m := by simp [multiIndexNorm_def]

/-- Multivariate monomial `z^p = ∏ i, z i ^ p i` on `EuclideanSpace ℂ (Fin n)`. -/
def monomialFn {n : ℕ} (p : Fin n → ℕ) (z : EuclideanSpace ℂ (Fin n)) : ℂ := ∏ i : Fin n, z i ^ p i

/-- Definitional unfolding of `monomialFn`. -/
theorem monomialFn_def {n : ℕ} (p : Fin n → ℕ) (z : EuclideanSpace ℂ (Fin n)) :
    monomialFn p z = ∏ i : Fin n, z i ^ p i := by rfl

/-- At multi-index `0`, `monomialFn 0` evaluates to `1`. -/
@[simp, grind =] theorem monomialFn_zero {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) :
    monomialFn 0 z = 1 := by simp [monomialFn_def]

/-- At a single-coordinate multi-index `Pi.single j m`, `monomialFn (Pi.single j m) z = z j ^ m`. -/
@[simp, grind =] theorem monomialFn_single {n : ℕ} (j : Fin n) (m : ℕ)
    (z : EuclideanSpace ℂ (Fin n)) : monomialFn (Pi.single j m) z = z j ^ m := by
  rw [monomialFn_def, Finset.prod_eq_single j]
  · simp
  · intro i _ hij; simp [Pi.single_eq_of_ne hij]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

/-- Evaluation of `monomialFn p` at the origin `0`. -/
theorem monomialFn_eval_zero {n : ℕ} (p : Fin n → ℕ) :
    monomialFn p 0 = if p = 0 then 1 else 0 := by
  split_ifs with hp
  · subst hp; simp
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp hp
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [zero_pow hj])

/-- Every monomial `monomialFn p` is complex-analytic on any set `s`. -/
theorem analyticOnNhd_monomialFn {n : ℕ} (p : Fin n → ℕ) {s : Set (EuclideanSpace ℂ (Fin n))} :
    AnalyticOnNhd ℂ (monomialFn p) s := fun z _ ↦ by
  let pr (i : Fin n) : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ := PiLp.proj (𝕜 := ℂ) 2 (fun _ ↦ ℂ) i
  change AnalyticAt ℂ (fun w ↦ ∏ i : Fin n, pr i w ^ p i) z
  refine Finset.univ.analyticAt_fun_prod fun i _ ↦ ?_
  change AnalyticAt ℂ (⇑(pr i) ^ p i) z; exact ((pr i).analyticAt z).pow (p i)

/-- Every monomial `monomialFn p` is entire (`Differentiable ℂ`) on `EuclideanSpace ℂ (Fin n)`. -/
theorem differentiable_monomialFn {n : ℕ} (p : Fin n → ℕ) : Differentiable ℂ (monomialFn p) :=
  differentiableOn_univ.mp (analyticOnNhd_monomialFn p).differentiableOn

private lemma norm_exp_neg_ofReal_mul_I (x : ℝ) : ‖Complex.exp (-((x : ℂ) * Complex.I))‖ = 1 := by
  rw [← neg_mul, ← Complex.ofReal_neg]; exact Complex.norm_exp_ofReal_mul_I (-x)

private noncomputable def polytorusRotLinearMap {n : ℕ} (θ : Fin n → ℝ) :
    EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n) where
  toFun z := WithLp.toLp 2 (fun i ↦ Complex.exp (θ i * Complex.I) * z i)
  map_add' x y := by ext i; simp [mul_add]
  map_smul' c x := by ext i; simp [mul_left_comm]

/-- Polytorus rotation `z ↦ (e^{i θ_1} z_1, …, e^{i θ_n} z_n)` as a `ℂ`-linear homeomorphism of
`EuclideanSpace ℂ (Fin n)`. -/
noncomputable def polytorusRot {n : ℕ} (θ : Fin n → ℝ) :
    EuclideanSpace ℂ (Fin n) ≃L[ℂ] EuclideanSpace ℂ (Fin n) :=
  ContinuousLinearEquiv.equivOfInverse
    (LinearMap.mkContinuous (polytorusRotLinearMap θ) 1 fun z ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact le_of_eq (Finset.sum_congr rfl fun i _ ↦ by simp [polytorusRotLinearMap]))
    (LinearMap.mkContinuous (polytorusRotLinearMap (-θ)) 1 fun z ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact le_of_eq (Finset.sum_congr rfl fun i _ ↦ by
        simp [polytorusRotLinearMap, norm_exp_neg_ofReal_mul_I]))
    (fun z ↦ by ext i; simp [polytorusRotLinearMap, ← mul_assoc, ← Complex.exp_add])
    (fun z ↦ by ext i; simp [polytorusRotLinearMap, ← mul_assoc, ← Complex.exp_add])

/-- Definitional unfolding of `polytorusRot` in `WithLp.toLp 2` coordinates. -/
theorem polytorusRot_def {n : ℕ} (θ : Fin n → ℝ) (z : EuclideanSpace ℂ (Fin n)) :
    polytorusRot θ z = WithLp.toLp 2 (fun i ↦ Complex.exp (θ i * Complex.I) * z i) := by rfl

/-- Coordinatewise evaluation of `polytorusRot θ z`. -/
@[simp, grind =] theorem polytorusRot_apply {n : ℕ} (θ : Fin n → ℝ)
    (z : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    polytorusRot θ z i = Complex.exp (θ i * Complex.I) * z i := by rfl

/-- Rotation by the zero angle vector is the identity equivalence. -/
@[simp] theorem polytorusRot_zero {n : ℕ} :
    polytorusRot (0 : Fin n → ℝ) = ContinuousLinearEquiv.refl ℂ (EuclideanSpace ℂ (Fin n)) := by
  ext z i; simp

/-- Addition of angle vectors corresponds to composition of polytorus rotations. -/
theorem polytorusRot_add {n : ℕ} (θ₁ θ₂ : Fin n → ℝ) :
    polytorusRot (θ₁ + θ₂) = (polytorusRot θ₁).trans (polytorusRot θ₂) := by
  ext z i; simp only [Pi.add_apply, Complex.ofReal_add, add_mul, Complex.exp_add,
    polytorusRot_apply, ContinuousLinearEquiv.trans_apply]; ring

/-- Negating the angle vector inverts `polytorusRot`. -/
theorem polytorusRot_neg {n : ℕ} (θ : Fin n → ℝ) : polytorusRot (-θ) = (polytorusRot θ).symm := by
  ext z i; rfl

/-- `polytorusRot θ` preserves Euclidean norms. -/
@[simp] theorem norm_polytorusRot {n : ℕ} (θ : Fin n → ℝ) (z : EuclideanSpace ℂ (Fin n)) :
    ‖polytorusRot θ z‖ = ‖z‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

/-- Diagonal eigenfunction transformation of `monomialFn p` under `polytorusRot θ`. -/
theorem monomialFn_polytorusRot {n : ℕ} (p : Fin n → ℕ) (θ : Fin n → ℝ)
    (z : EuclideanSpace ℂ (Fin n)) : monomialFn p (polytorusRot θ z) =
      Complex.exp ((∑ i : Fin n, p i * θ i : ℝ) * Complex.I) * monomialFn p z := by
  rw [monomialFn_def, monomialFn_def]
  simp_rw [polytorusRot_apply, mul_pow, Finset.prod_mul_distrib, ← Complex.exp_nat_mul,
    ← Complex.exp_sum]
  congr 2; push_cast; simp_rw [← mul_assoc]; rw [← Finset.sum_mul]

private lemma measurePreserving_circleRot_complex (t : ℝ) :
    MeasurePreserving (fun z : ℂ ↦ Complex.exp (t * Complex.I) * z) volume volume := by
  let Lc : ℂ →ₗ[ℂ] ℂ := Complex.exp (t * Complex.I) • LinearMap.id
  have hdet : LinearMap.det (Lc.restrictScalars ℝ) = 1 := by
    rw [LinearMap.det_restrictScalars_eq_normSq, Complex.normSq_eq_norm_sq]; simp [Lc]
  refine ⟨Continuous.measurable (by fun_prop), ?_⟩
  change Measure.map ⇑(Lc.restrictScalars ℝ) volume = volume
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume (by rw [hdet]; exact one_ne_zero), hdet]
  simp

/-- Polytorus rotation `polytorusRot θ` preserves the product Lebesgue measure
`Complex.piLpMeasure (fun _ : Fin n ↦ (volume : Measure ℂ))`. -/
theorem measurePreserving_polytorusRot {n : ℕ} (θ : Fin n → ℝ) :
    MeasurePreserving (polytorusRot θ)
      (Complex.piLpMeasure (fun _ : Fin n ↦ (volume : Measure ℂ)))
      (Complex.piLpMeasure (fun _ : Fin n ↦ (volume : Measure ℂ))) := by
  let μPi : Measure (Fin n → ℂ) := Measure.pi (fun _ : Fin n ↦ (volume : Measure ℂ))
  let eLp : (Fin n → ℂ) ≃ᵐ EuclideanSpace ℂ (Fin n) := MeasurableEquiv.toLp 2 (Fin n → ℂ)
  have htoLp : MeasurePreserving eLp μPi
      (Complex.piLpMeasure (fun _ : Fin n ↦ (volume : Measure ℂ))) :=
    ⟨WithLp.measurable_toLp 2 _, by rw [Complex.piLpMeasure_def]; rfl⟩
  have hcont_rot : Continuous
      (fun w : Fin n → ℂ ↦ fun i : Fin n ↦ Complex.exp (θ i * Complex.I) * w i) :=
    continuous_pi fun i ↦ continuous_const.mul (continuous_apply i)
  have hrotPi : MeasurePreserving
      (fun w : Fin n → ℂ ↦ fun i : Fin n ↦ Complex.exp (θ i * Complex.I) * w i) μPi μPi := by
    refine ⟨hcont_rot.measurable, ?_⟩
    have h1 := fun i : Fin n ↦ (measurePreserving_circleRot_complex (θ i)).map_eq
    have hsf : ∀ i : Fin n,
        SigmaFinite ((volume : Measure ℂ).map (fun z : ℂ ↦ Complex.exp (θ i * Complex.I) * z)) :=
      fun i ↦ by rw [h1 i]; infer_instance
    dsimp only [μPi]
    rw [Measure.pi_map_pi fun i ↦
      (measurePreserving_circleRot_complex (θ i)).measurable.aemeasurable]
    simp_rw [h1]
  have hcomp : (polytorusRot θ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)) =
      eLp ∘ (fun w i ↦ Complex.exp (θ i * Complex.I) * w i) ∘ eLp.symm := rfl
  rw [hcomp]; exact htoLp.comp (hrotPi.comp (htoLp.symm eLp))

private lemma polytorusRot_mem_of_isReinhardt {n : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hR : Complex.IsReinhardt (WithLp.toLp 2 ⁻¹' Ω)) (θ : Fin n → ℝ)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Ω) : polytorusRot θ z ∈ Ω :=
  Complex.isReinhardt_iff.mp hR hz fun _ ↦ by simp

/-- Polytorus rotation `polytorusRot θ` preserves the restricted Lebesgue measure on any measurable
Reinhardt set `Ω ⊆ EuclideanSpace ℂ (Fin n)`. -/
theorem measurePreserving_polytorusRot_restrict {n : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hΩ : MeasurableSet Ω) (hR : Complex.IsReinhardt (WithLp.toLp 2 ⁻¹' Ω)) (θ : Fin n → ℝ) :
    MeasurePreserving (polytorusRot θ)
      ((Complex.piLpMeasure (fun _ : Fin n ↦ (volume : Measure ℂ))).restrict Ω)
      ((Complex.piLpMeasure (fun _ : Fin n ↦ (volume : Measure ℂ))).restrict Ω) := by
  let μ := Complex.piLpMeasure (fun _ : Fin n ↦ (volume : Measure ℂ))
  let e : EuclideanSpace ℂ (Fin n) ≃ᵐ EuclideanSpace ℂ (Fin n) :=
    (polytorusRot θ).toHomeomorph.toMeasurableEquiv
  have hpre : e ⁻¹' Ω = Ω := by
    ext z; refine ⟨fun hz ↦ ?_, fun hz ↦ polytorusRot_mem_of_isReinhardt hR θ hz⟩
    simpa [e, polytorusRot_neg] using polytorusRot_mem_of_isReinhardt hR (-θ) hz
  refine ⟨(polytorusRot θ).continuous.measurable, Measure.ext fun s hs ↦ ?_⟩
  change Measure.map e (μ.restrict Ω) s = (μ.restrict Ω) s
  rw [e.map_apply, Measure.restrict_apply (e.measurable hs), Measure.restrict_apply hs]
  nth_rw 1 [← hpre]
  rw [← preimage_inter]
  exact (measurePreserving_polytorusRot θ).measure_preimage (hs.inter hΩ).nullMeasurableSet

/-! ### Part 2: Pairwise Orthogonality and Strict Positivity of Monomials -/

/-- Distinct monomials `monomialFn p` and `monomialFn q` (`p ≠ q`) are orthogonal over any
measurable Reinhardt set `Ω ⊆ EuclideanSpace ℂ (Fin n)` with respect to Lebesgue measure. -/
theorem integral_conj_monomialFn_mul_eq_zero {n : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hΩ : MeasurableSet Ω) (hR : Complex.IsReinhardt (WithLp.toLp 2 ⁻¹' Ω))
    {p q : Fin n → ℕ} (hpq : p ≠ q) :
    ∫ z in Ω, conj (monomialFn p z) * monomialFn q z
      ∂(Complex.piLpMeasure (fun _ : Fin n ↦ (volume : Measure ℂ))) = 0 := by
  let μ := Complex.piLpMeasure (fun _ : Fin n ↦ (volume : Measure ℂ))
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hpq
  have hdiff_ne : (q j : ℝ) - (p j : ℝ) ≠ 0 :=
    sub_ne_zero.mpr (Nat.cast_injective.ne (Ne.symm hj))
  let θ : Fin n → ℝ := Pi.single j (Real.pi / ((q j : ℝ) - (p j : ℝ)))
  let G : EuclideanSpace ℂ (Fin n) → ℂ := fun z ↦ conj (monomialFn p z) * monomialFn q z
  have hcomp : ∫ z in Ω, G (polytorusRot θ z) ∂μ = ∫ z in Ω, G z ∂μ :=
    (measurePreserving_polytorusRot_restrict hΩ hR θ).integral_comp
      (polytorusRot θ).toHomeomorph.measurableEmbedding G
  have hrot : ∀ z, G (polytorusRot θ z) = -G z := fun z ↦ by
    dsimp only [G]
    rw [monomialFn_polytorusRot, monomialFn_polytorusRot, map_mul, ← Complex.exp_conj]
    have hsum_single : ∀ r : Fin n → ℕ, (∑ i : Fin n, (r i : ℝ) * θ i) = (r j : ℝ) * θ j :=
      fun r ↦ Finset.sum_eq_single j (fun i _ hij ↦ by simp [θ, Pi.single_eq_of_ne hij])
        (fun hj' ↦ (hj' (Finset.mem_univ j)).elim)
    rw [hsum_single p, hsum_single q]
    have hconj : conj (((p j : ℝ) * θ j : ℝ) * Complex.I) =
        -((p j : ℝ) * θ j : ℝ) * Complex.I := by simp
    rw [hconj]
    have hexp : Complex.exp (-((p j : ℝ) * θ j : ℝ) * Complex.I) *
        Complex.exp (((q j : ℝ) * θ j : ℝ) * Complex.I) = -1 := by
      rw [← Complex.exp_add]
      have hreal : -((p j : ℝ) * θ j) + (q j : ℝ) * θ j = Real.pi := by
        have hθj : θ j = Real.pi / ((q j : ℝ) - (p j : ℝ)) := Pi.single_eq_same j _
        rw [hθj]
        calc -((p j : ℝ) * (Real.pi / ((q j : ℝ) - (p j : ℝ)))) +
              (q j : ℝ) * (Real.pi / ((q j : ℝ) - (p j : ℝ)))
            = ((q j : ℝ) - (p j : ℝ)) * (Real.pi / ((q j : ℝ) - (p j : ℝ))) := by ring
          _ = Real.pi := mul_div_cancel₀ Real.pi hdiff_ne
      have harg : -((p j : ℝ) * θ j : ℝ) * Complex.I + ((q j : ℝ) * θ j : ℝ) * Complex.I =
          Real.pi * Complex.I := by
        calc -((p j : ℝ) * θ j : ℝ) * Complex.I + ((q j : ℝ) * θ j : ℝ) * Complex.I
            = ((-((p j : ℝ) * θ j) + (q j : ℝ) * θ j : ℝ) : ℂ) * Complex.I := by push_cast; ring
          _ = Real.pi * Complex.I := by rw [hreal]
      rw [harg, Complex.exp_pi_mul_I]
    calc (Complex.exp (-((p j : ℝ) * θ j : ℝ) * Complex.I) * conj (monomialFn p z)) *
          (Complex.exp (((q j : ℝ) * θ j : ℝ) * Complex.I) * monomialFn q z)
        = (Complex.exp (-((p j : ℝ) * θ j : ℝ) * Complex.I) *
            Complex.exp (((q j : ℝ) * θ j : ℝ) * Complex.I)) * G z := by dsimp [G]; ring
      _ = -G z := by rw [hexp]; ring
  simp_rw [hrot, integral_neg] at hcomp
  have h2 : (2 : ℂ) * ∫ z in Ω, G z ∂μ = 0 := by
    rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr hcomp.symm
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

private lemma exists_mem_open_forall_coord_ne_zero {n : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hΩ : IsOpen Ω) (hne : Ω.Nonempty) : ∃ z₁ ∈ Ω, ∀ i : Fin n, z₁ i ≠ 0 := by
  obtain ⟨z₀, hz₀⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hΩ z₀ hz₀
  let δ : ℝ := ε / (2 * (n + 1 : ℝ))
  have hδ : 0 < δ := by positivity
  let z₁ : EuclideanSpace ℂ (Fin n) :=
    WithLp.toLp 2 (fun i : Fin n ↦ if z₀ i = 0 then (δ : ℂ) else z₀ i)
  refine ⟨z₁, hball ?_, fun i ↦ ?_⟩
  · rw [mem_ball, EuclideanSpace.dist_eq]
    have hsum : ∑ i : Fin n, dist (z₁ i) (z₀ i) ^ 2 ≤ (ε / 2) ^ 2 := by
      calc ∑ i : Fin n, dist (z₁ i) (z₀ i) ^ 2
          ≤ ∑ _i : Fin n, δ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            dsimp [z₁]; split_ifs with h0
            · rw [h0, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hδ.le]
            · simp [hδ.le]
        _ = (n : ℝ) * δ ^ 2 := by simp
        _ ≤ ((n + 1 : ℝ) * δ) ^ 2 := by nlinarith [sq_nonneg δ]
        _ = (ε / 2) ^ 2 := by dsimp [δ]; field_simp
    exact ((Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq (by positivity))).trans_lt
      (half_lt_self hε)
  · dsimp [z₁]; split_ifs with h0
    · exact Complex.ofReal_ne_zero.mpr hδ.ne'
    · exact h0

/-- On any nonempty open set `Ω ⊆ EuclideanSpace ℂ (Fin n)` with an additive Haar measure `μ`,
every square-integrable monomial `monomialFn p` has strictly positive `L²` norm squared. -/
theorem integral_norm_monomialFn_sq_pos {n : ℕ} {μ : Measure (EuclideanSpace ℂ (Fin n))}
    [μ.IsAddHaarMeasure] {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω) (hne : Ω.Nonempty)
    {p : Fin n → ℕ} (hm : MemLp (monomialFn p) 2 (μ.restrict Ω)) :
    0 < ∫ z in Ω, ‖monomialFn p z‖ ^ 2 ∂μ := by
  obtain ⟨z₁, hz₁, hcoord⟩ := exists_mem_open_forall_coord_ne_zero hΩ hne
  have hval_ne : monomialFn p z₁ ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (hcoord i)
  have hsq_pos : 0 < ‖monomialFn p z₁‖ ^ 2 := pow_pos (norm_pos_iff.mpr hval_ne) 2
  have hcont : Continuous (fun z ↦ ‖monomialFn p z‖ ^ 2) :=
    ((differentiable_monomialFn p).continuous.norm).pow 2
  let V : Set (EuclideanSpace ℂ (Fin n)) := Ω ∩ {z | 0 < ‖monomialFn p z‖ ^ 2}
  have hV_open : IsOpen V := hΩ.inter (isOpen_lt continuous_const hcont)
  have hint : Integrable (fun z ↦ ‖monomialFn p z‖ ^ 2) (μ.restrict Ω) :=
    (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  have hsupp_meas : MeasurableSet (Function.support fun z ↦ ‖monomialFn p z‖ ^ 2) :=
    hcont.measurable (measurableSet_singleton 0).compl
  rw [integral_pos_iff_support_of_nonneg (fun _ ↦ sq_nonneg _) hint,
    Measure.restrict_apply hsupp_meas]
  exact (hV_open.measure_pos μ ⟨z₁, hz₁, hsq_pos⟩).trans_le
    (measure_mono fun _ hz ↦ ⟨hz.2.ne', hz.1⟩)

/-- On any nonempty open set `Ω`, the `L²` class of a square-integrable monomial `monomialFn p`
has strictly positive norm. -/
theorem norm_monomialFn_Lp_pos {n : ℕ} {μ : Measure (EuclideanSpace ℂ (Fin n))}
    [μ.IsAddHaarMeasure] {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω) (hne : Ω.Nonempty)
    {p : Fin n → ℕ} (hm : MemLp (monomialFn p) 2 (μ.restrict Ω)) :
    0 < ‖Complex.BergmanSpace.of (monomialFn p)
      (differentiable_monomialFn p).differentiableOn hm‖ := by
  rw [norm_pos_iff]; intro h0
  have hpos := integral_norm_monomialFn_sq_pos hΩ hne hm
  have hae : (0 : Lp ℂ 2 (μ.restrict Ω)) =ᵐ[μ.restrict Ω] monomialFn p := by
    have h1 := Complex.BergmanSpace.coeFn_of (monomialFn p)
      (differentiable_monomialFn p).differentiableOn hm
    rwa [h0, ZeroMemClass.coe_zero] at h1
  have hae_sq : (fun z ↦ ‖monomialFn p z‖ ^ 2) =ᵐ[μ.restrict Ω] (fun _ ↦ (0 : ℝ)) := by
    filter_upwards [hae, Lp.coeFn_zero ℂ 2 (μ.restrict Ω)] with z hz hz0
    rw [← hz, hz0]; simp
  rw [integral_congr_ae hae_sq, integral_zero] at hpos
  exact lt_irrefl 0 hpos

/-! ### Part 3: Polytorus Fourier Projection and Identity Theorem -/

private noncomputable def ν_circle : Measure ℝ :=
  ENNReal.ofReal (2 * Real.pi)⁻¹ • volume.restrict (Ioc 0 (2 * Real.pi))

private instance instIsProbabilityMeasure_ν_circle : IsProbabilityMeasure ν_circle := ⟨by
  dsimp [ν_circle]
  rw [smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, smul_eq_mul,
    ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ Real.two_pi_pos.ne',
    ENNReal.ofReal_one]⟩

/-- Normalized probability Haar measure `(2π)⁻ⁿ dθ₁ ⋯ dθₙ` on `(0, 2π]ⁿ ⊆ Fin n → ℝ`. -/
noncomputable def ν_torus (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n ↦
    ENNReal.ofReal (2 * Real.pi)⁻¹ • volume.restrict (Ioc 0 (2 * Real.pi))

/-- Definitional unfolding of `ν_torus`. -/
theorem ν_torus_def (n : ℕ) :
    ν_torus n = Measure.pi fun _ : Fin n ↦
      ENNReal.ofReal (2 * Real.pi)⁻¹ • volume.restrict (Ioc 0 (2 * Real.pi)) := by rfl

/-- `ν_torus n` is a probability measure on `Fin n → ℝ`. -/
instance instIsProbabilityMeasure_ν_torus (n : ℕ) : IsProbabilityMeasure (ν_torus n) := by
  change IsProbabilityMeasure (Measure.pi fun _ : Fin n ↦ ν_circle); infer_instance

/-- Polytorus `p`-th Fourier mode projection of `f : EuclideanSpace ℂ (Fin n) → ℂ`:
`∫ θ, e^{-i ∑_j p_j θ_j} f(polytorusRot θ z) ∂(ν_torus n)`. -/
noncomputable def polytorusProj {n : ℕ} (p : Fin n → ℕ)
    (f : EuclideanSpace ℂ (Fin n) → ℂ) (z : EuclideanSpace ℂ (Fin n)) : ℂ :=
  ∫ θ, Complex.exp (-((∑ i : Fin n, p i * θ i : ℝ) * Complex.I)) *
    f (polytorusRot θ z) ∂(ν_torus n)

/-- Definitional unfolding of `polytorusProj`. -/
theorem polytorusProj_def {n : ℕ} (p : Fin n → ℕ)
    (f : EuclideanSpace ℂ (Fin n) → ℂ) (z : EuclideanSpace ℂ (Fin n)) :
    polytorusProj p f z =
      ∫ θ, Complex.exp (-((∑ i : Fin n, p i * θ i : ℝ) * Complex.I)) *
        f (polytorusRot θ z) ∂(ν_torus n) := by rfl

private lemma exists_bound_on_polytorus_closedBall {n : ℕ}
    {U : Set (Fin n → ℂ)} (hU : IsOpen U) (hR : Complex.IsReinhardt U)
    {g : (Fin n → ℂ) → ℂ} (hg : ContinuousOn g U) {w₀ : Fin n → ℂ} (hw₀ : w₀ ∈ U) :
    ∃ δ > 0, ∃ M : ℝ, 0 ≤ M ∧ closedBall w₀ δ ⊆ U ∧
      ∀ (θ : Fin n → ℝ) (w : Fin n → ℂ), w ∈ closedBall w₀ δ →
        ‖g (fun i ↦ Complex.exp (θ i * Complex.I) * w i)‖ ≤ M := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU w₀ hw₀
  let δ : ℝ := r / 2
  have hδ : 0 < δ := half_pos hr
  have hcb_sub : closedBall w₀ δ ⊆ U := (closedBall_subset_ball (half_lt_self hr)).trans hball
  let S₁ : Set (Fin n → ℂ) := univ.pi fun _ : Fin n ↦ sphere (0 : ℂ) 1
  have hS₁ : IsCompact S₁ := isCompact_univ_pi fun _ ↦ isCompact_sphere 0 1
  let mulMap : (Fin n → ℂ) × (Fin n → ℂ) → (Fin n → ℂ) := fun q i ↦ q.1 i * q.2 i
  have hmul_cont : Continuous mulMap := continuous_pi fun i ↦
    ((continuous_apply i).comp continuous_fst).mul ((continuous_apply i).comp continuous_snd)
  let K : Set (Fin n → ℂ) := mulMap '' (S₁ ×ˢ closedBall w₀ δ)
  have hKU : K ⊆ U := by
    rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
    refine Complex.isReinhardt_iff.mp hR (hcb_sub hw) fun i ↦ ?_
    have hu1 : ‖u i‖ = 1 := by simpa using hu i (mem_univ i)
    simp [mulMap, hu1]
  obtain ⟨M₀, hM₀⟩ :=
    ((hS₁.prod (isCompact_closedBall w₀ δ)).image hmul_cont).exists_bound_of_continuousOn
      (hg.mono hKU)
  refine ⟨δ, hδ, max M₀ 0, le_max_right _ _, hcb_sub, fun θ w hw ↦ ?_⟩
  exact (hM₀ _ ⟨⟨fun i ↦ Complex.exp (θ i * Complex.I), w⟩, ⟨fun _ _ ↦ by simp, hw⟩, rfl⟩).trans
    (le_max_left _ _)

/-- On any open Reinhardt set `Ω ⊆ EuclideanSpace ℂ (Fin n)`, if `f` is complex differentiable on
`Ω`, then `polytorusProj p f` is complex-analytic on `Ω`. -/
theorem analyticOnNhd_polytorusProj {n : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hΩ : IsOpen Ω) (hR : Complex.IsReinhardt (WithLp.toLp 2 ⁻¹' Ω))
    (p : Fin n → ℕ) {f : EuclideanSpace ℂ (Fin n) → ℂ} (hf : DifferentiableOn ℂ f Ω) :
    AnalyticOnNhd ℂ (polytorusProj p f) Ω := by
  let eL : (Fin n → ℂ) ≃L[ℂ] EuclideanSpace ℂ (Fin n) :=
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n ↦ ℂ)).symm
  let U : Set (Fin n → ℂ) := WithLp.toLp 2 ⁻¹' Ω
  have hU : IsOpen U := hΩ.preimage eL.continuous
  let g : (Fin n → ℂ) → ℂ := f ∘ eL
  have hg : DifferentiableOn ℂ g U := hf.comp eL.differentiable.differentiableOn fun _ hw ↦ hw
  let F : (Fin n → ℝ) → (Fin n → ℂ) → ℂ := fun θ w ↦
    Complex.exp (-((∑ i : Fin n, p i * θ i : ℝ) * Complex.I)) *
      g (fun i ↦ Complex.exp (θ i * Complex.I) * w i)
  have han_U : AnalyticOnNhd ℂ (fun w ↦ ∫ θ, F θ w ∂(ν_torus n)) U := by
    refine Complex.analyticOnNhd_integral_of_norm_le hU ?_ ?_ ?_
    · intro w hw
      obtain ⟨δ, hδ, M, _, _, hM⟩ :=
        exists_bound_on_polytorus_closedBall hU hR hg.continuousOn hw
      have hcont : Continuous (fun θ : Fin n → ℝ ↦ F θ w) :=
        Continuous.mul (by fun_prop) (hg.continuousOn.comp_continuous
          (continuous_pi fun i ↦ Continuous.mul (by fun_prop) continuous_const) fun _ ↦
            Complex.isReinhardt_iff.mp hR hw fun _ ↦ by simp)
      refine Integrable.of_bound hcont.aestronglyMeasurable M (Eventually.of_forall fun θ ↦ ?_)
      dsimp only [F]; rw [norm_mul, norm_exp_neg_ofReal_mul_I, one_mul]
      exact hM θ w (mem_closedBall_self hδ.le)
    · refine Eventually.of_forall fun θ ↦ DifferentiableOn.const_mul ?_ _
      let rotL : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) :=
        ContinuousLinearMap.pi fun i ↦
          Complex.exp (θ i * Complex.I) • ContinuousLinearMap.proj (R := ℂ) i
      exact hg.comp rotL.differentiable.differentiableOn fun _ hw ↦
        Complex.isReinhardt_iff.mp hR hw fun _ ↦ by simp
    · intro w₀ hw₀
      obtain ⟨δ, hδ, M, _, _, hM⟩ :=
        exists_bound_on_polytorus_closedBall hU hR hg.continuousOn hw₀
      refine ⟨δ, hδ, M, fun w hw ↦ ?_⟩
      calc ∫ θ, ‖F θ w‖ ∂(ν_torus n)
          ≤ ∫ _θ, M ∂(ν_torus n) :=
            integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
              (integrable_const M) (Eventually.of_forall fun θ ↦ by
                dsimp only [F]; rw [norm_mul, norm_exp_neg_ofReal_mul_I, one_mul]
                exact hM θ w hw.1)
        _ = M := by simp
  have heq : polytorusProj p f = (fun w ↦ ∫ θ, F θ w ∂(ν_torus n)) ∘ eL.symm := rfl
  rw [heq]; exact han_U.comp (fun z _ ↦ eL.symm.analyticAt z) fun _ hz ↦ hz

/-- On any open Reinhardt set `Ω ⊆ EuclideanSpace ℂ (Fin n)`, if `f` is complex differentiable on
`Ω`, then so is `polytorusProj p f`. -/
theorem differentiableOn_polytorusProj {n : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hΩ : IsOpen Ω) (hR : Complex.IsReinhardt (WithLp.toLp 2 ⁻¹' Ω))
    (p : Fin n → ℕ) {f : EuclideanSpace ℂ (Fin n) → ℂ} (hf : DifferentiableOn ℂ f Ω) :
    DifferentiableOn ℂ (polytorusProj p f) Ω :=
  (analyticOnNhd_polytorusProj hΩ hR p hf).differentiableOn

private lemma integral_exp_int_mul_I_ν_circle (m : ℤ) :
    ∫ t, Complex.exp ((m : ℂ) * (t : ℂ) * Complex.I) ∂ν_circle = if m = 0 then 1 else 0 := by
  split_ifs with hm
  · subst hm; simp
  · dsimp [ν_circle]
    rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
      ← intervalIntegral.integral_of_le Real.two_pi_pos.le]
    let c : ℂ := (m : ℂ) * Complex.I
    have hc_ne : c ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hm) Complex.I_ne_zero
    let P : ℝ → ℂ := fun t ↦ c⁻¹ * Complex.exp (c * (t : ℂ))
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt P (Complex.exp ((m : ℂ) * (t : ℂ) * Complex.I)) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ c * (x : ℂ)) c t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
      refine ((h1.cexp).const_mul c⁻¹).congr_deriv ?_
      have harg : c * (t : ℂ) = (m : ℂ) * (t : ℂ) * Complex.I := by dsimp [c]; ring
      calc c⁻¹ * (Complex.exp (c * (t : ℂ)) * c)
          = (c⁻¹ * c) * Complex.exp (c * (t : ℂ)) := by ring
        _ = Complex.exp ((m : ℂ) * (t : ℂ) * Complex.I) := by
            rw [inv_mul_cancel₀ hc_ne, one_mul, harg]
    have hint : IntervalIntegrable
        (fun t : ℝ ↦ Complex.exp ((m : ℂ) * (t : ℂ) * Complex.I)) volume 0 (2 * Real.pi) :=
      (Continuous.continuousOn (by fun_prop)).intervalIntegrable
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hper : P (2 * Real.pi) - P 0 = 0 := by
      dsimp [P, c]
      have harg : (m : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ) =
          (m : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [harg, Complex.exp_int_mul_two_pi_mul_I m]; simp
    rw [hper, smul_zero]

private lemma integral_polytorus_monomial {n : ℕ} (p q : Fin n → ℕ)
    (z : EuclideanSpace ℂ (Fin n)) (c : ℂ) :
    (∫ θ, Complex.exp (-((∑ i : Fin n, p i * θ i : ℝ) * Complex.I)) *
      (c * monomialFn q (polytorusRot θ z)) ∂(ν_torus n)) =
      if q = p then c * monomialFn p z else 0 := by
  have hfun : (fun θ : Fin n → ℝ ↦ Complex.exp (-((∑ i : Fin n, p i * θ i : ℝ) * Complex.I)) *
      (c * monomialFn q (polytorusRot θ z))) =
      fun θ ↦ (c * monomialFn q z) *
        ∏ i : Fin n, Complex.exp ((((q i : ℤ) - (p i : ℤ) : ℤ) : ℂ) * (θ i : ℂ) * Complex.I) := by
    ext θ; rw [monomialFn_polytorusRot]
    have hexp : Complex.exp (-((∑ i : Fin n, p i * θ i : ℝ) * Complex.I)) *
        Complex.exp ((∑ i : Fin n, q i * θ i : ℝ) * Complex.I) =
        Complex.exp (∑ i : Fin n,
          (((q i : ℤ) - (p i : ℤ) : ℤ) : ℂ) * (θ i : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast
      rw [← neg_mul, ← add_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    calc Complex.exp (-((∑ i : Fin n, p i * θ i : ℝ) * Complex.I)) *
          (c * (Complex.exp ((∑ i : Fin n, q i * θ i : ℝ) * Complex.I) * monomialFn q z))
        = (c * monomialFn q z) *
            (Complex.exp (-((∑ i : Fin n, p i * θ i : ℝ) * Complex.I)) *
              Complex.exp ((∑ i : Fin n, q i * θ i : ℝ) * Complex.I)) := by ring
      _ = _ := by rw [hexp, Complex.exp_sum]
  rw [hfun, integral_const_mul]
  let f_coord : Fin n → ℝ → ℂ := fun i t ↦
    Complex.exp ((((q i : ℤ) - (p i : ℤ) : ℤ) : ℂ) * (t : ℂ) * Complex.I)
  have hprod : (∫ θ : Fin n → ℝ, ∏ i : Fin n, f_coord i (θ i) ∂(ν_torus n)) =
      ∏ i : Fin n, ∫ t, f_coord i t ∂ν_circle :=
    MeasureTheory.integral_fin_nat_prod_eq_prod (μ := fun _ : Fin n ↦ ν_circle) f_coord
  rw [hprod]; simp_rw [f_coord, integral_exp_int_mul_I_ν_circle]
  split_ifs with hqp
  · subst hqp; simp
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp hqp
    have hprod0 : (∏ i : Fin n,
        (if ((q i : ℤ) - (p i : ℤ)) = 0 then (1 : ℂ) else 0)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [sub_ne_zero.mpr (Nat.cast_injective.ne hj)])
    rw [hprod0, mul_zero]

/-- On any open connected Reinhardt domain `Ω ⊆ EuclideanSpace ℂ (Fin n)` containing `0`, the
polytorus projection `polytorusProj p f` equals `c_p * monomialFn p` everywhere on `Ω`, where
`c_p = Complex.holomorphicTaylorCoeff (f ∘ WithLp.toLp 2) 0 p`. -/
theorem polytorusProj_eq_taylorCoeff_mul_monomialFn {n : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hΩ : IsOpen Ω) (hconn : IsConnected Ω) (h0 : (0 : EuclideanSpace ℂ (Fin n)) ∈ Ω)
    (hR : Complex.IsReinhardt (WithLp.toLp 2 ⁻¹' Ω))
    (p : Fin n → ℕ) {f : EuclideanSpace ℂ (Fin n) → ℂ} (hf : DifferentiableOn ℂ f Ω)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Ω) :
    polytorusProj p f z =
      Complex.holomorphicTaylorCoeff (f ∘ WithLp.toLp 2) 0 p * monomialFn p z := by
  let eL : (Fin n → ℂ) ≃L[ℂ] EuclideanSpace ℂ (Fin n) :=
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n ↦ ℂ)).symm
  let U : Set (Fin n → ℂ) := WithLp.toLp 2 ⁻¹' Ω
  have hU : IsOpen U := hΩ.preimage eL.continuous
  let g : (Fin n → ℂ) → ℂ := f ∘ WithLp.toLp 2
  have hg : DifferentiableOn ℂ g U := hf.comp eL.differentiable.differentiableOn fun _ hw ↦ hw
  obtain ⟨r₀, hr₀, hballU⟩ := Metric.isOpen_iff.mp hU 0 h0
  let r : ℝ := r₀ / 2
  have hr : 0 < r := half_pos hr₀
  have hcb_eq : (univ.pi fun _ : Fin n ↦ closedBall (0 : ℂ) r) =
      closedBall (0 : Fin n → ℂ) r := by simpa using (closedBall_pi (0 : Fin n → ℂ) hr.le).symm
  have hcbU : (univ.pi fun _ : Fin n ↦ closedBall (0 : ℂ) r) ⊆ U :=
    hcb_eq ▸ (closedBall_subset_ball (half_lt_self hr₀)).trans hballU
  obtain ⟨M, hM⟩ := (isCompact_univ_pi fun _ : Fin n ↦ isCompact_sphere (0 : ℂ) r)
    |>.exists_bound_of_continuousOn
      (hg.continuousOn.mono ((pi_mono fun _ _ ↦ sphere_subset_closedBall).trans hcbU))
  let c : (Fin n → ℕ) → ℂ := Complex.holomorphicTaylorCoeff g 0
  have hc_bdd : ∀ q : Fin n → ℕ, ‖(∏ i : Fin n, (r : ℂ) ^ q i) • c q‖ ≤ M := fun q ↦ by
    have hcauchy := Complex.norm_holomorphicTaylorCoeff_le (c := 0) hU hg (fun _ ↦ hr) hcbU hM q
    calc ‖(∏ i : Fin n, (r : ℂ) ^ q i) • c q‖
        = (∏ i : Fin n, r ^ q i) * ‖c q‖ := by simp [norm_prod, Real.norm_of_nonneg hr.le]
      _ ≤ (∏ i : Fin n, r ^ q i) * (M * ∏ i : Fin n, r⁻¹ ^ q i) :=
          mul_le_mul_of_nonneg_left hcauchy (Finset.prod_nonneg fun _ _ ↦ pow_nonneg hr.le _)
      _ = M * ∏ i : Fin n, (r * r⁻¹) ^ q i := by
          rw [mul_left_comm, ← Finset.prod_mul_distrib]; simp only [mul_pow]
      _ = M := by
          rw [Finset.prod_eq_one fun _ _ ↦ by rw [mul_inv_cancel₀ hr.ne', one_pow], mul_one]
  let ρ : ℝ := r / 2
  have hρ : 0 < ρ := half_pos hr
  have hρr : ∀ _ : Fin n, ρ < ‖(r : ℂ)‖ := fun _ ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg hr.le]; exact half_lt_self hr
  have hu_sum : Summable (fun q : Fin n → ℕ ↦ (∏ i : Fin n, ρ ^ q i) * ‖c q‖) :=
    Complex.summable_prod_pow_mul_norm_of_norm_smul_le hc_bdd (fun _ ↦ hρ.le) hρr
  let V : Set (EuclideanSpace ℂ (Fin n)) := eL.symm ⁻¹' ball (0 : Fin n → ℂ) ρ
  have hV_nhds : V ∈ 𝓝 (0 : EuclideanSpace ℂ (Fin n)) :=
    (isOpen_ball.preimage eL.symm.continuous).mem_nhds (by simp [hρ])
  have hlocal : ∀ y ∈ V, polytorusProj p f y = c p * monomialFn p y := by
    intro y hy
    have hy_pi : ∀ i : Fin n, ‖y i‖ < ρ := fun i ↦
      (norm_le_pi_norm (eL.symm y) i).trans_lt (mem_ball_zero_iff.mp hy)
    have hdom : HasSum
        (fun q : Fin n → ℕ ↦ ∫ θ, Complex.exp (-((∑ i : Fin n, p i * θ i : ℝ) * Complex.I)) *
          (c q * monomialFn q (polytorusRot θ y)) ∂(ν_torus n))
        (polytorusProj p f y) := by
      refine hasSum_integral_of_dominated_convergence
        (fun q _ ↦ (∏ i : Fin n, ρ ^ q i) * ‖c q‖) ?_ ?_ ?_ ?_ ?_
      · intro q
        exact Continuous.aestronglyMeasurable (by simp only [monomialFn_polytorusRot]; fun_prop)
      · intro q
        refine Eventually.of_forall fun θ ↦ ?_
        rw [monomialFn_polytorusRot, norm_mul, norm_exp_neg_ofReal_mul_I, one_mul,
          norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, mul_comm ‖c q‖,
          monomialFn_def, norm_prod]
        refine mul_le_mul_of_nonneg_right
          (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_) (norm_nonneg _)
        rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hy_pi i).le _
      · exact Eventually.of_forall fun _ ↦ hu_sum
      · exact integrable_const _
      · refine Eventually.of_forall fun θ ↦ ?_
        have hrot_mem :
            WithLp.ofLp (polytorusRot θ y) ∈ univ.pi fun _ : Fin n ↦ ball (0 : ℂ) r := fun i _ ↦ by
          rw [mem_ball_zero_iff]; simpa using (hy_pi i).trans (half_lt_self hr)
        have hts := Complex.hasSum_holomorphicTaylorCoeff (c := 0) hU hg (fun _ ↦ hr) hcbU hrot_mem
        simpa [g, c, monomialFn_def, mul_comm (c _)] using
          hts.const_smul (Complex.exp (-((∑ i : Fin n, p i * θ i : ℝ) * Complex.I)))
    simp_rw [integral_polytorus_monomial] at hdom
    have hite : (fun q : Fin n → ℕ ↦ if q = p then c q * monomialFn p y else 0) =
        fun q ↦ if q = p then c p * monomialFn p y else 0 := by
      ext q; split_ifs with h <;> [subst h; skip] <;> rfl
    rw [hite] at hdom
    exact hdom.unique (hasSum_ite_eq p (c p * monomialFn p y))
  exact (analyticOnNhd_polytorusProj hΩ hR p hf).eqOn_of_preconnected_of_eventuallyEq
    (analyticOnNhd_const.mul (analyticOnNhd_monomialFn p)) hconn.isPreconnected h0
    (Filter.eventuallyEq_iff_exists_mem.mpr ⟨V, hV_nhds, hlocal⟩) hz

private lemma sq_integral_le_integral_sq_of_prob {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {u : α → ℝ} (hu : Integrable u ν)
    (hu2 : Integrable (fun x ↦ u x ^ 2) ν) :
    (∫ x, u x ∂ν) ^ 2 ≤ ∫ x, u x ^ 2 ∂ν := by
  let m : ℝ := ∫ x, u x ∂ν
  have hnn : 0 ≤ ∫ x, (u x - m) ^ 2 ∂ν := integral_nonneg fun x ↦ sq_nonneg (u x - m)
  have hd : Integrable (fun x ↦ u x ^ 2 - 2 * m * u x) ν := hu2.sub (hu.const_mul (2 * m))
  have hexp : ∫ x, (u x - m) ^ 2 ∂ν = (∫ x, u x ^ 2 ∂ν) - m ^ 2 := by
    have heq : (fun x ↦ (u x - m) ^ 2) = fun x ↦ (u x ^ 2 - 2 * m * u x) + m ^ 2 := by
      ext x; ring
    rw [heq, integral_add hd (integrable_const (m ^ 2)),
      integral_sub hu2 (hu.const_mul (2 * m)), integral_const_mul, integral_const]
    simp only [probReal_univ, one_smul]; dsimp [m]; ring
  linarith

private lemma continuous_polytorusRot_uncurry (n : ℕ) :
    Continuous (fun q : (Fin n → ℝ) × EuclideanSpace ℂ (Fin n) ↦ polytorusRot q.1 q.2) := by
  let eL : (Fin n → ℂ) ≃L[ℂ] EuclideanSpace ℂ (Fin n) :=
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n ↦ ℂ)).symm
  have heq : (fun q : (Fin n → ℝ) × EuclideanSpace ℂ (Fin n) ↦ polytorusRot q.1 q.2) =
      fun q ↦ eL (fun i ↦ Complex.exp (q.1 i * Complex.I) * (eL.symm q.2) i) := rfl
  rw [heq]; refine eL.continuous.comp (continuous_pi fun i ↦ ?_)
  exact (Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_fst)).mul
      continuous_const)).mul ((continuous_apply i).comp (eL.symm.continuous.comp continuous_snd))

/-- On an open Reinhardt domain `Ω`, `polytorusProj p` preserves `L²` integrability. -/
theorem memLp_polytorusProj {n : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hΩ : IsOpen Ω) (hR : Complex.IsReinhardt (WithLp.toLp 2 ⁻¹' Ω))
    (p : Fin n → ℕ) {f : EuclideanSpace ℂ (Fin n) → ℂ} (hf : DifferentiableOn ℂ f Ω)
    (hfm : MemLp f 2 ((Complex.piLpMeasure (fun _ : Fin n ↦ (volume : Measure ℂ))).restrict Ω)) :
    MemLp (polytorusProj p f) 2
      ((Complex.piLpMeasure (fun _ : Fin n ↦ (volume : Measure ℂ))).restrict Ω) := by
  let μ := Complex.piLpMeasure (fun _ : Fin n ↦ (volume : Measure ℂ))
  let μΩ := μ.restrict Ω
  let eL : (Fin n → ℂ) ≃L[ℂ] EuclideanSpace ℂ (Fin n) :=
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n ↦ ℂ)).symm
  have hproj_meas : AEStronglyMeasurable (polytorusProj p f) μΩ :=
    (differentiableOn_polytorusProj hΩ hR p hf).continuousOn.aestronglyMeasurable hΩ.measurableSet
  rw [memLp_two_iff_integrable_sq_norm hproj_meas]
  have hf_sq : Integrable (fun z ↦ ‖f z‖ ^ 2) μΩ :=
    (memLp_two_iff_integrable_sq_norm hfm.aestronglyMeasurable).mp hfm
  have hsq_int_θ : ∀ z ∈ Ω, Integrable (fun θ ↦ ‖f (polytorusRot θ z)‖ ^ 2) (ν_torus n) := by
    intro z hz
    obtain ⟨δ, hδ, M, _, _, hM⟩ := exists_bound_on_polytorus_closedBall
      (hΩ.preimage eL.continuous) hR
      (hf.continuousOn.comp eL.continuous.continuousOn fun _ hw ↦ hw) (w₀ := WithLp.ofLp z) hz
    have hcont_θ : Continuous (fun θ : Fin n → ℝ ↦ ‖f (polytorusRot θ z)‖ ^ 2) :=
      (Continuous.norm (hf.continuousOn.comp_continuous
        ((continuous_polytorusRot_uncurry n).comp (Continuous.prodMk_left z))
        fun θ ↦ polytorusRot_mem_of_isReinhardt hR θ hz)).pow 2
    exact Integrable.of_bound hcont_θ.aestronglyMeasurable (M ^ 2)
      (Eventually.of_forall fun θ ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _)
          (hM θ (WithLp.ofLp z) (mem_closedBall_self hδ.le)) 2)
  have hpt : ∀ z ∈ Ω, ‖polytorusProj p f z‖ ^ 2 ≤
      ∫ θ, ‖f (polytorusRot θ z)‖ ^ 2 ∂(ν_torus n) := by
    intro z hz
    obtain ⟨δ, hδ, M, _, _, hM⟩ := exists_bound_on_polytorus_closedBall
      (hΩ.preimage eL.continuous) hR
      (hf.continuousOn.comp eL.continuous.continuousOn fun _ hw ↦ hw) (w₀ := WithLp.ofLp z) hz
    have hcont_θ : Continuous (fun θ : Fin n → ℝ ↦ ‖f (polytorusRot θ z)‖) :=
      Continuous.norm (hf.continuousOn.comp_continuous
        ((continuous_polytorusRot_uncurry n).comp (Continuous.prodMk_left z))
        fun θ ↦ polytorusRot_mem_of_isReinhardt hR θ hz)
    have hu_int : Integrable (fun θ ↦ ‖f (polytorusRot θ z)‖) (ν_torus n) :=
      Integrable.of_bound hcont_θ.aestronglyMeasurable M (Eventually.of_forall fun θ ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact hM θ (WithLp.ofLp z) (mem_closedBall_self hδ.le))
    have h1 : ‖polytorusProj p f z‖ ≤ ∫ θ, ‖f (polytorusRot θ z)‖ ∂(ν_torus n) :=
      (norm_integral_le_integral_norm _).trans_eq
        (integral_congr_ae (Eventually.of_forall fun θ ↦ by
          dsimp only; rw [norm_mul, norm_exp_neg_ofReal_mul_I, one_mul]))
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
      (sq_integral_le_integral_sq_of_prob hu_int (hsq_int_θ z hz))
  refine ⟨(hproj_meas.norm).pow 2, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hjoint_meas : AEMeasurable
      (fun q : (Fin n → ℝ) × EuclideanSpace ℂ (Fin n) ↦
        ENNReal.ofReal (‖f (polytorusRot q.1 q.2)‖ ^ 2))
      ((ν_torus n).prod μΩ) := by
    have hprod_eq : (ν_torus n).prod μΩ =
        ((ν_torus n).restrict univ).prod (μ.restrict Ω) := by rw [Measure.restrict_univ]
    rw [hprod_eq, Measure.prod_restrict]
    have hcontOn : ContinuousOn
        (fun q : (Fin n → ℝ) × EuclideanSpace ℂ (Fin n) ↦ ‖f (polytorusRot q.1 q.2)‖ ^ 2)
        (univ ×ˢ Ω) :=
      ((hf.continuousOn.comp (s := univ ×ˢ Ω) (continuous_polytorusRot_uncurry n).continuousOn
        fun q hq ↦ polytorusRot_mem_of_isReinhardt hR q.1 hq.2).norm).pow 2
    exact ENNReal.measurable_ofReal.comp_aemeasurable
      (hcontOn.aestronglyMeasurable (MeasurableSet.univ.prod hΩ.measurableSet)).aemeasurable
  have hae_le : ∀ᵐ z ∂μΩ, ‖‖polytorusProj p f z‖ ^ 2‖ₑ ≤
      ∫⁻ θ, ENNReal.ofReal (‖f (polytorusRot θ z)‖ ^ 2) ∂(ν_torus n) := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with z hz
    rw [Real.eNorm_eq_ofReal (sq_nonneg _)]
    exact (ENNReal.ofReal_le_ofReal (hpt z hz)).trans
      (ofReal_integral_eq_lintegral_ofReal (hsq_int_θ z hz)
        (Eventually.of_forall fun _ ↦ sq_nonneg _)).le
  calc ∫⁻ z, ‖‖polytorusProj p f z‖ ^ 2‖ₑ ∂μΩ
      ≤ ∫⁻ z, (∫⁻ θ, ENNReal.ofReal (‖f (polytorusRot θ z)‖ ^ 2) ∂(ν_torus n)) ∂μΩ :=
        lintegral_mono_ae hae_le
    _ = ∫⁻ θ, (∫⁻ z, ENNReal.ofReal (‖f (polytorusRot θ z)‖ ^ 2) ∂μΩ) ∂(ν_torus n) := by
        rw [← lintegral_prod_symm _ hjoint_meas, lintegral_prod _ hjoint_meas]
    _ = ∫⁻ _θ, (∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2) ∂μΩ) ∂(ν_torus n) := lintegral_congr fun θ ↦ by
        have hmp := measurePreserving_polytorusRot_restrict hΩ.measurableSet hR θ
        have hemb := (polytorusRot θ).toHomeomorph.measurableEmbedding
        exact (hemb.lintegral_map (μ := μΩ)
          (f := fun y : EuclideanSpace ℂ (Fin n) ↦ ENNReal.ofReal (‖f y‖ ^ 2))).symm.trans
          (by rw [show Measure.map ⇑(polytorusRot θ).toHomeomorph μΩ =
            Measure.map (polytorusRot θ) μΩ from rfl, hmp.map_eq])
    _ = ∫⁻ z, ‖‖f z‖ ^ 2‖ₑ ∂μΩ := by
        rw [lintegral_const, measure_univ, mul_one]
        exact lintegral_congr fun _ ↦ (Real.eNorm_eq_ofReal (sq_nonneg _)).symm
    _ < ⊤ := hasFiniteIntegral_iff_eNorm.mp hf_sq.hasFiniteIntegral

/-- On an open connected Reinhardt domain `Ω` containing `0`, for every holomorphic `L²` function
`f`, each Taylor monomial `z ↦ c_p * monomialFn p z` belongs to `L²(Ω)`. -/
theorem memLp_taylorCoeff_mul_monomialFn {n : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hΩ : IsOpen Ω) (hconn : IsConnected Ω) (h0 : (0 : EuclideanSpace ℂ (Fin n)) ∈ Ω)
    (hR : Complex.IsReinhardt (WithLp.toLp 2 ⁻¹' Ω))
    (p : Fin n → ℕ) {f : EuclideanSpace ℂ (Fin n) → ℂ} (hf : DifferentiableOn ℂ f Ω)
    (hfm : MemLp f 2 ((Complex.piLpMeasure (fun _ : Fin n ↦ (volume : Measure ℂ))).restrict Ω)) :
    MemLp (fun z ↦ Complex.holomorphicTaylorCoeff (f ∘ WithLp.toLp 2) 0 p * monomialFn p z) 2
      ((Complex.piLpMeasure (fun _ : Fin n ↦ (volume : Measure ℂ))).restrict Ω) := by
  refine (memLp_polytorusProj hΩ hR p hf hfm).ae_eq ?_
  filter_upwards [ae_restrict_mem hΩ.measurableSet] with z hz
  exact polytorusProj_eq_taylorCoeff_mul_monomialFn hΩ hconn h0 hR p hf hz

/-- If a holomorphic `L²` function `f` on an open connected Reinhardt domain `Ω` containing `0`
has nonzero `p`-th Taylor coefficient at `0`, then `monomialFn p` belongs to `L²(Ω)`. -/
theorem memLp_monomialFn_of_taylorCoeff_ne_zero {n : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hΩ : IsOpen Ω) (hconn : IsConnected Ω) (h0 : (0 : EuclideanSpace ℂ (Fin n)) ∈ Ω)
    (hR : Complex.IsReinhardt (WithLp.toLp 2 ⁻¹' Ω))
    {p : Fin n → ℕ} {f : EuclideanSpace ℂ (Fin n) → ℂ} (hf : DifferentiableOn ℂ f Ω)
    (hfm : MemLp f 2 ((Complex.piLpMeasure (fun _ : Fin n ↦ (volume : Measure ℂ))).restrict Ω))
    (hc : Complex.holomorphicTaylorCoeff (f ∘ WithLp.toLp 2) 0 p ≠ 0) :
    MemLp (monomialFn p) 2
      ((Complex.piLpMeasure (fun _ : Fin n ↦ (volume : Measure ℂ))).restrict Ω) :=
  ((memLp_taylorCoeff_mul_monomialFn hΩ hconn h0 hR p hf hfm).const_mul
    (Complex.holomorphicTaylorCoeff (f ∘ WithLp.toLp 2) 0 p)⁻¹).ae_eq
    (Eventually.of_forall fun z ↦ inv_mul_cancel_left₀ hc (monomialFn p z))

/-! ### Part 4: Origin Reproducing Integral Identities -/

private lemma integral_polytorus_avg_eq {n : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hΩ : IsOpen Ω) (hR : Complex.IsReinhardt (WithLp.toLp 2 ⁻¹' Ω))
    {h : EuclideanSpace ℂ (Fin n) → ℂ} (hh_cont : ContinuousOn h Ω)
    (hh_int : IntegrableOn h Ω (Complex.piLpMeasure (fun _ : Fin n ↦ (volume : Measure ℂ)))) :
    (∫ z in Ω, (∫ θ, h (polytorusRot θ z) ∂(ν_torus n))
      ∂(Complex.piLpMeasure (fun _ : Fin n ↦ (volume : Measure ℂ)))) =
      ∫ z in Ω, h z ∂(Complex.piLpMeasure (fun _ : Fin n ↦ (volume : Measure ℂ))) := by
  let μ := Complex.piLpMeasure (fun _ : Fin n ↦ (volume : Measure ℂ))
  let μΩ := μ.restrict Ω
  let H : (Fin n → ℝ) × EuclideanSpace ℂ (Fin n) → ℂ := fun q ↦ h (polytorusRot q.1 q.2)
  have hH_meas : AEStronglyMeasurable H ((ν_torus n).prod μΩ) := by
    have hprod_eq : (ν_torus n).prod μΩ =
        ((ν_torus n).restrict univ).prod (μ.restrict Ω) := by rw [Measure.restrict_univ]
    rw [hprod_eq, Measure.prod_restrict]
    exact (hh_cont.comp (s := univ ×ˢ Ω) (continuous_polytorusRot_uncurry n).continuousOn
      fun q hq ↦ polytorusRot_mem_of_isReinhardt hR q.1 hq.2).aestronglyMeasurable
        (MeasurableSet.univ.prod hΩ.measurableSet)
  have hmp := fun θ : Fin n → ℝ ↦ measurePreserving_polytorusRot_restrict hΩ.measurableSet hR θ
  have hH_int : Integrable H ((ν_torus n).prod μΩ) := by
    rw [integrable_prod_iff hH_meas]
    refine ⟨Eventually.of_forall fun θ ↦
      ((hmp θ).integrable_comp_emb (polytorusRot θ).toHomeomorph.measurableEmbedding).mpr hh_int,
      ?_⟩
    have hnorm : (fun θ ↦ ∫ z, ‖H (θ, z)‖ ∂μΩ) = fun _ ↦ ∫ z, ‖h z‖ ∂μΩ :=
      funext fun θ ↦
        (hmp θ).integral_comp (polytorusRot θ).toHomeomorph.measurableEmbedding fun z ↦ ‖h z‖
    rw [hnorm]; exact integrable_const _
  calc ∫ z, (∫ θ, H (θ, z) ∂(ν_torus n)) ∂μΩ
      = ∫ θ, (∫ z, H (θ, z) ∂μΩ) ∂(ν_torus n) := by
          rw [← integral_prod_symm H hH_int, integral_prod H hH_int]
    _ = ∫ _θ, (∫ z, h z ∂μΩ) ∂(ν_torus n) :=
          integral_congr_ae (Eventually.of_forall fun θ ↦
            (hmp θ).integral_comp (polytorusRot θ).toHomeomorph.measurableEmbedding h)
    _ = ∫ z, h z ∂μΩ := by simp

/-- **Origin mean-value reproducing identity on finite-measure Reinhardt domains.** For an open
connected Reinhardt domain `Ω ⊆ EuclideanSpace ℂ (Fin n)` containing `0` with finite Lebesgue
measure `μ Ω < ⊤`, every holomorphic `f ∈ L²(Ω)` satisfies `∫ z in Ω, f z ∂μ = μ.real Ω * f 0`. -/
theorem reinhardt_integral_eq_measureReal_mul_eval_zero {n : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω) (hconn : IsConnected Ω)
    (h0 : (0 : EuclideanSpace ℂ (Fin n)) ∈ Ω) (hR : Complex.IsReinhardt (WithLp.toLp 2 ⁻¹' Ω))
    (hfin : Complex.piLpMeasure (fun _ : Fin n ↦ (volume : Measure ℂ)) Ω < ⊤)
    {f : EuclideanSpace ℂ (Fin n) → ℂ} (hf : DifferentiableOn ℂ f Ω)
    (hfm : MemLp f 2 ((Complex.piLpMeasure (fun _ : Fin n ↦ (volume : Measure ℂ))).restrict Ω)) :
    ∫ z in Ω, f z ∂(Complex.piLpMeasure (fun _ : Fin n ↦ (volume : Measure ℂ))) =
      (Complex.piLpMeasure (fun _ : Fin n ↦ (volume : Measure ℂ))).real Ω * f 0 := by
  let μ := Complex.piLpMeasure (fun _ : Fin n ↦ (volume : Measure ℂ))
  have : IsFiniteMeasure (μ.restrict Ω) := ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  rw [← integral_polytorus_avg_eq hΩ hR hf.continuousOn (hfm.integrable one_le_two)]
  have hpt : ∀ z ∈ Ω, (∫ θ, f (polytorusRot θ z) ∂(ν_torus n)) = f 0 := fun z hz ↦ by
    simpa [polytorusProj_def] using
      polytorusProj_eq_taylorCoeff_mul_monomialFn hΩ hconn h0 hR 0 hf hz
  rw [setIntegral_congr_fun hΩ.measurableSet hpt, setIntegral_const, Complex.real_smul]

/-- On an open connected finite-measure Reinhardt domain `Ω` containing `0` (not necessarily
bounded), `Complex.bergmanKernel μ Ω z 0 = ((μ.real Ω)⁻¹ : ℂ)` for all `z ∈ Ω`. -/
theorem reinhardt_bergmanKernel_zero_right {n : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hΩ : IsOpen Ω) (hconn : IsConnected Ω) (h0 : (0 : EuclideanSpace ℂ (Fin n)) ∈ Ω)
    (hR : Complex.IsReinhardt (WithLp.toLp 2 ⁻¹' Ω))
    (hfin : Complex.piLpMeasure (fun _ : Fin n ↦ (volume : Measure ℂ)) Ω < ⊤)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Ω) :
    Complex.bergmanKernel (Complex.piLpMeasure (fun _ : Fin n ↦ (volume : Measure ℂ))) Ω z 0 =
      (((Complex.piLpMeasure (fun _ : Fin n ↦ (volume : Measure ℂ))).real Ω)⁻¹ : ℂ) := by
  let μ := Complex.piLpMeasure (fun _ : Fin n ↦ (volume : Measure ℂ))
  have : IsFiniteMeasure (μ.restrict Ω) := ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  have hvol_pos : 0 < μ.real Ω := ENNReal.toReal_pos (hΩ.measure_pos μ ⟨0, h0⟩).ne' hfin.ne
  refine Complex.eq_bergmanKernel_of_reproducing hΩ h0 (differentiableOn_const _)
    (memLp_const (μ := μ.restrict Ω) _) (fun f hf hfm ↦ ?_) z hz
  simp only [map_inv₀, Complex.conj_ofReal]
  rw [integral_const_mul, reinhardt_integral_eq_measureReal_mul_eval_zero hΩ hconn h0 hR hfin
    hf hfm, ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hvol_pos.ne'), one_mul]

private lemma holomorphicTaylorCoeff_single_one {n : ℕ} (g : (Fin n → ℂ) → ℂ)
    (c : Fin n → ℂ) (j : Fin n) :
    Complex.holomorphicTaylorCoeff g c (Pi.single j 1 : Fin n → ℕ) =
      fderiv ℂ g c (Pi.single j (1 : ℂ)) := by
  let α₁ : Fin n → ℕ := Pi.single j 1
  change Complex.holomorphicTaylorCoeff g c α₁ = fderiv ℂ g c (Pi.single j (1 : ℂ))
  rw [Complex.holomorphicTaylorCoeff_def]
  have hsum : (∑ i : Fin n, α₁ i) = 1 := by simp [α₁]
  let P : ∀ m : ℕ, (Fin m → Fin n) → Prop :=
    fun m a ↦ ∀ i : Fin n, Fintype.card {k : Fin m // a k = i} = α₁ i
  have haux : ∀ (m : ℕ), m = 1 →
      ((m.factorial : ℂ)⁻¹ • ∑ a ∈ Finset.univ.filter (P m),
        iteratedFDeriv ℂ m g c (fun k ↦ Pi.single (a k) (1 : ℂ))) =
      fderiv ℂ g c (Pi.single j (1 : ℂ)) := by
    rintro _ rfl
    simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_smul]
    have hfilt : Finset.univ.filter (P 1) = {fun _ : Fin 1 ↦ j} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, P]
      refine ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩
      · funext k; rw [Subsingleton.elim k 0]
        by_contra hne
        have hcj := ha j; simp only [α₁, Pi.single_eq_same] at hcj
        have hemp : IsEmpty {k : Fin 1 // a k = j} :=
          ⟨fun ⟨k, hk⟩ ↦ hne (by rwa [Subsingleton.elim k 0] at hk)⟩
        exact zero_ne_one (Fintype.card_eq_zero.symm.trans hcj)
      · subst ha; intro i
        by_cases hij : j = i
        · subst hij; dsimp only [α₁]; rw [Pi.single_eq_same]
          have : Unique {k : Fin 1 // j = j} :=
            ⟨⟨⟨0, rfl⟩⟩, fun ⟨k, _⟩ ↦ Subtype.ext (Subsingleton.elim k 0)⟩
          exact Fintype.card_unique
        · simp only [α₁, Pi.single_eq_of_ne (Ne.symm hij)]
          have : IsEmpty {k : Fin 1 // j = i} := ⟨fun ⟨_, hk⟩ ↦ hij hk⟩
          exact Fintype.card_eq_zero
    rw [hfilt, Finset.sum_singleton, iteratedFDeriv_one_apply]
  exact haux (∑ i : Fin n, α₁ i) hsum

/-- **Origin first-derivative reproducing identity on Reinhardt domains.** For an open connected
Reinhardt domain `Ω ⊆ EuclideanSpace ℂ (Fin n)` containing `0`, if `z ↦ z j` belongs to `L²(Ω)`,
then `∫ z in Ω, conj (z j) * f z ∂μ = (∫ z in Ω, ‖z j‖ ^ 2 ∂μ) * fderiv ℂ f 0 (single j 1)`. -/
theorem reinhardt_integral_conj_coord_mul_eq {n : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hΩ : IsOpen Ω) (hconn : IsConnected Ω) (h0 : (0 : EuclideanSpace ℂ (Fin n)) ∈ Ω)
    (hR : Complex.IsReinhardt (WithLp.toLp 2 ⁻¹' Ω)) (j : Fin n)
    (hzj : MemLp (fun z : EuclideanSpace ℂ (Fin n) ↦ z j) 2
      ((Complex.piLpMeasure (fun _ : Fin n ↦ (volume : Measure ℂ))).restrict Ω))
    {f : EuclideanSpace ℂ (Fin n) → ℂ} (hf : DifferentiableOn ℂ f Ω)
    (hfm : MemLp f 2 ((Complex.piLpMeasure (fun _ : Fin n ↦ (volume : Measure ℂ))).restrict Ω)) :
    ∫ z in Ω, conj (z j) * f z
      ∂(Complex.piLpMeasure (fun _ : Fin n ↦ (volume : Measure ℂ))) =
      (∫ z in Ω, ‖z j‖ ^ 2 ∂(Complex.piLpMeasure (fun _ : Fin n ↦ (volume : Measure ℂ)))) *
        fderiv ℂ f 0 (EuclideanSpace.single j 1) := by
  let μ := Complex.piLpMeasure (fun _ : Fin n ↦ (volume : Measure ℂ))
  let μΩ := μ.restrict Ω
  let eL : (Fin n → ℂ) ≃L[ℂ] EuclideanSpace ℂ (Fin n) :=
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n ↦ ℂ)).symm
  have hc1 : Complex.holomorphicTaylorCoeff (f ∘ WithLp.toLp 2) 0 (Pi.single j 1 : Fin n → ℕ) =
      fderiv ℂ f 0 (EuclideanSpace.single j 1) := by
    rw [holomorphicTaylorCoeff_single_one]
    have hdf0 : DifferentiableAt ℂ f (eL 0) :=
      hf.differentiableAt (hΩ.mem_nhds (by simpa using h0))
    have hcomp : f ∘ WithLp.toLp 2 = f ∘ ⇑eL := rfl
    rw [hcomp, (hdf0.hasFDerivAt.comp (0 : Fin n → ℂ) eL.hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply]
    simp [eL]
  let h : EuclideanSpace ℂ (Fin n) → ℂ := fun z ↦ conj (z j) * f z
  have hh_cont : ContinuousOn h Ω :=
    (continuous_star.comp (EuclideanSpace.proj j).continuous).continuousOn.mul hf.continuousOn
  have hh_int : IntegrableOn h Ω μ := by
    change Integrable h μΩ
    refine (L2.integrable_inner (hzj.toLp (fun z ↦ z j)) (hfm.toLp f)).congr ?_
    filter_upwards [hzj.coeFn_toLp, hfm.coeFn_toLp] with z h1 h2
    dsimp only [h]; rw [h1, h2, RCLike.inner_apply, mul_comm]
  rw [← integral_polytorus_avg_eq hΩ hR hh_cont hh_int]
  have hpt : ∀ z ∈ Ω, (∫ θ, h (polytorusRot θ z) ∂(ν_torus n)) =
      ((‖z j‖ ^ 2 : ℝ) : ℂ) * fderiv ℂ f 0 (EuclideanSpace.single j 1) := by
    intro z hz
    let p₁ : Fin n → ℕ := Pi.single j 1
    have hproj := polytorusProj_eq_taylorCoeff_mul_monomialFn hΩ hconn h0 hR p₁ hf hz
    rw [hc1, monomialFn_single, pow_one] at hproj
    have heq_θ : (fun θ : Fin n → ℝ ↦ h (polytorusRot θ z)) =
        fun θ ↦ conj (z j) *
          (Complex.exp (-((∑ i : Fin n, p₁ i * θ i : ℝ) * Complex.I)) *
            f (polytorusRot θ z)) := by
      ext θ; dsimp only [h]
      have hsum : (∑ i : Fin n, (p₁ i : ℝ) * θ i) = θ j :=
        Finset.sum_eq_single j (fun i _ hij ↦ by simp [p₁, Pi.single_eq_of_ne hij])
          (fun hj' ↦ (hj' (Finset.mem_univ j)).elim) |>.trans (by simp [p₁])
      rw [hsum, polytorusRot_apply, map_mul, ← Complex.exp_conj]
      have hconj : conj ((θ j : ℂ) * Complex.I) = -((θ j : ℂ) * Complex.I) := by simp
      rw [hconj]; ring
    rw [heq_θ, integral_const_mul, ← polytorusProj_def, hproj]
    calc conj (z j) * (fderiv ℂ f 0 (EuclideanSpace.single j 1) * z j)
        = (z j * conj (z j)) * fderiv ℂ f 0 (EuclideanSpace.single j 1) := by ring
      _ = ((‖z j‖ ^ 2 : ℝ) : ℂ) * fderiv ℂ f 0 (EuclideanSpace.single j 1) := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [setIntegral_congr_fun hΩ.measurableSet hpt, integral_mul_const, integral_complex_ofReal]

/-! ### Part 5: Finite-Monomial Bergman Space Spanning, Basis, Kernel, and Multi-Index Count -/

/-- On an open connected Reinhardt domain `Ω` containing `0`, if `S` is the exact `Finset` of
square-integrable monomials on `Ω`, then every holomorphic `L²` function `f` on `Ω` equals its
finite Taylor polynomial over `S` at every point of `Ω`. -/
theorem eq_sum_monomialFn_of_memLp_iff {n : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hΩ : IsOpen Ω) (hconn : IsConnected Ω) (h0 : (0 : EuclideanSpace ℂ (Fin n)) ∈ Ω)
    (hR : Complex.IsReinhardt (WithLp.toLp 2 ⁻¹' Ω))
    {S : Finset (Fin n → ℕ)}
    (hS : ∀ p : Fin n → ℕ, MemLp (monomialFn p) 2
      ((Complex.piLpMeasure (fun _ : Fin n ↦ (volume : Measure ℂ))).restrict Ω) ↔ p ∈ S)
    {f : EuclideanSpace ℂ (Fin n) → ℂ} (hf : DifferentiableOn ℂ f Ω)
    (hfm : MemLp f 2 ((Complex.piLpMeasure (fun _ : Fin n ↦ (volume : Measure ℂ))).restrict Ω))
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Ω) :
    f z = ∑ p ∈ S, Complex.holomorphicTaylorCoeff (f ∘ WithLp.toLp 2) 0 p * monomialFn p z := by
  let eL : (Fin n → ℂ) ≃L[ℂ] EuclideanSpace ℂ (Fin n) :=
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n ↦ ℂ)).symm
  let U : Set (Fin n → ℂ) := WithLp.toLp 2 ⁻¹' Ω
  have hU : IsOpen U := hΩ.preimage eL.continuous
  let g : (Fin n → ℂ) → ℂ := f ∘ WithLp.toLp 2
  have hg : DifferentiableOn ℂ g U := hf.comp eL.differentiable.differentiableOn fun _ hw ↦ hw
  let c : (Fin n → ℕ) → ℂ := Complex.holomorphicTaylorCoeff g 0
  have hc_zero : ∀ p ∉ S, c p = 0 := fun p hpS ↦ by
    by_contra hne
    exact hpS ((hS p).mp (memLp_monomialFn_of_taylorCoeff_ne_zero hΩ hconn h0 hR hf hfm hne))
  obtain ⟨r₀, hr₀, hballU⟩ := Metric.isOpen_iff.mp hU 0 h0
  let r : ℝ := r₀ / 2
  have hr : 0 < r := half_pos hr₀
  have hcb_eq : (univ.pi fun _ : Fin n ↦ closedBall (0 : ℂ) r) =
      closedBall (0 : Fin n → ℂ) r := by simpa using (closedBall_pi (0 : Fin n → ℂ) hr.le).symm
  have hcbU : (univ.pi fun _ : Fin n ↦ closedBall (0 : ℂ) r) ⊆ U :=
    hcb_eq ▸ (closedBall_subset_ball (half_lt_self hr₀)).trans hballU
  let V : Set (EuclideanSpace ℂ (Fin n)) := eL.symm ⁻¹' ball (0 : Fin n → ℂ) r
  have hV_nhds : V ∈ 𝓝 (0 : EuclideanSpace ℂ (Fin n)) :=
    (isOpen_ball.preimage eL.symm.continuous).mem_nhds (by simp [hr])
  have hlocal : ∀ y ∈ V, f y = ∑ p ∈ S, c p * monomialFn p y := by
    intro y hy
    have hy_pi : WithLp.ofLp y ∈ univ.pi fun _ : Fin n ↦ ball (0 : ℂ) r := fun i _ ↦ by
      rw [mem_ball_zero_iff]
      exact (norm_le_pi_norm (eL.symm y) i).trans_lt (mem_ball_zero_iff.mp hy)
    have hts := Complex.hasSum_holomorphicTaylorCoeff (c := 0) hU hg (fun _ ↦ hr) hcbU hy_pi
    have hts' : HasSum (fun p : Fin n → ℕ ↦ c p * monomialFn p y) (f y) := by
      simpa [g, c, monomialFn_def, mul_comm] using hts
    exact hts'.unique (hasSum_sum_of_ne_finset_zero fun p hpS ↦ by simp [hc_zero p hpS])
  have han_f : AnalyticOnNhd ℂ f Ω := hf.analyticOnNhd_of_finiteDimensional hΩ
  have han_sum : AnalyticOnNhd ℂ (fun y ↦ ∑ p ∈ S, c p * monomialFn p y) Ω := fun y hy ↦
    Finset.analyticAt_fun_sum S fun p _ ↦ analyticAt_const.mul (analyticOnNhd_monomialFn p y hy)
  exact han_f.eqOn_of_preconnected_of_eventuallyEq han_sum hconn.isPreconnected h0
    (Filter.eventuallyEq_iff_exists_mem.mpr ⟨V, hV_nhds, hlocal⟩) hz

/-- For every `u` in `Complex.bergmanSpace μ Ω` on an open connected Reinhardt domain `Ω`
containing `0` whose square-integrable monomials are `S`, `Complex.BergmanSpace.representative u`
expands on `Ω` as the finite Taylor polynomial over `S`. -/
theorem representative_eq_sum_monomialFn_of_memLp_iff {n : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hΩ : IsOpen Ω) (hconn : IsConnected Ω) (h0 : (0 : EuclideanSpace ℂ (Fin n)) ∈ Ω)
    (hR : Complex.IsReinhardt (WithLp.toLp 2 ⁻¹' Ω)) {S : Finset (Fin n → ℕ)}
    (hS : ∀ p : Fin n → ℕ, MemLp (monomialFn p) 2
      ((Complex.piLpMeasure (fun _ : Fin n ↦ (volume : Measure ℂ))).restrict Ω) ↔ p ∈ S)
    (u : Complex.bergmanSpace (Complex.piLpMeasure (fun _ : Fin n ↦ (volume : Measure ℂ))) Ω)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Ω) :
    Complex.BergmanSpace.representative u z = ∑ p ∈ S, Complex.holomorphicTaylorCoeff
      (Complex.BergmanSpace.representative u ∘ WithLp.toLp 2) 0 p * monomialFn p z :=
  eq_sum_monomialFn_of_memLp_iff hΩ hconn h0 hR hS
    (Complex.BergmanSpace.differentiableOn_representative u)
    ((Lp.memLp (u : Lp ℂ 2 ((Complex.piLpMeasure (fun _ ↦ volume)).restrict Ω))).ae_eq
      (Complex.BergmanSpace.coeFn_ae_eq_representative u)) hz

private noncomputable def monomialBergmanElem {n : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    {S : Finset (Fin n → ℕ)} (hS : ∀ p : Fin n → ℕ, MemLp (monomialFn p) 2
      ((Complex.piLpMeasure (fun _ : Fin n ↦ (volume : Measure ℂ))).restrict Ω) ↔ p ∈ S) (p : S) :
    Complex.bergmanSpace (Complex.piLpMeasure (fun _ : Fin n ↦ (volume : Measure ℂ))) Ω :=
  Complex.BergmanSpace.of (monomialFn p.1) (differentiable_monomialFn p.1).differentiableOn
    ((hS p.1).mpr p.2)

private lemma representative_sum_bergmanSpace {n : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hΩ : IsOpen Ω) {ι : Type*} (s : Finset ι) (v : ι → Complex.bergmanSpace
      (Complex.piLpMeasure (fun _ : Fin n ↦ (volume : Measure ℂ))) Ω)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Ω) :
    Complex.BergmanSpace.representative (∑ i ∈ s, v i) z =
      ∑ i ∈ s, Complex.BergmanSpace.representative (v i) z := by
  classical
  induction s using Finset.induction with
  | empty => simp [hΩ, hz]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        Complex.BergmanSpace.representative_add hΩ _ _ hz, ih]

private lemma eq_sum_monomialBergmanElem {n : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hΩ : IsOpen Ω) (hconn : IsConnected Ω) (h0 : (0 : EuclideanSpace ℂ (Fin n)) ∈ Ω)
    (hR : Complex.IsReinhardt (WithLp.toLp 2 ⁻¹' Ω)) {S : Finset (Fin n → ℕ)}
    (hS : ∀ p : Fin n → ℕ, MemLp (monomialFn p) 2
      ((Complex.piLpMeasure (fun _ : Fin n ↦ (volume : Measure ℂ))).restrict Ω) ↔ p ∈ S)
    (u : Complex.bergmanSpace (Complex.piLpMeasure (fun _ : Fin n ↦ (volume : Measure ℂ))) Ω) :
    u = ∑ p : S, Complex.holomorphicTaylorCoeff
      (Complex.BergmanSpace.representative u ∘ WithLp.toLp 2) 0 p.1 • monomialBergmanElem hS p := by
  refine Complex.BergmanSpace.ext hΩ fun z hz ↦ ?_
  rw [representative_eq_sum_monomialFn_of_memLp_iff hΩ hconn h0 hR hS u hz,
    representative_sum_bergmanSpace hΩ _ _ hz]
  simp_rw [Complex.BergmanSpace.representative_smul hΩ _ _ hz, monomialBergmanElem,
    Complex.BergmanSpace.representative_of hΩ _ _ _ hz, smul_eq_mul]
  exact (Finset.sum_attach S fun p ↦ Complex.holomorphicTaylorCoeff
    (Complex.BergmanSpace.representative u ∘ WithLp.toLp 2) 0 p * monomialFn p z).symm

/-- **Finite-monomial Bergman space spanning.** On an open connected Reinhardt domain `Ω`
containing `0`, if `S` is the `Finset` of square-integrable monomials on `Ω`, then
`Complex.bergmanSpace μ Ω` equals the `ℂ`-linear span of `{monomialFn p | p ∈ S}` in `L²(Ω)`. -/
theorem bergmanSpace_eq_span_of_memLp_iff {n : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hΩ : IsOpen Ω) (hconn : IsConnected Ω) (h0 : (0 : EuclideanSpace ℂ (Fin n)) ∈ Ω)
    (hR : Complex.IsReinhardt (WithLp.toLp 2 ⁻¹' Ω)) {S : Finset (Fin n → ℕ)}
    (hS : ∀ p : Fin n → ℕ, MemLp (monomialFn p) 2
      ((Complex.piLpMeasure (fun _ : Fin n ↦ (volume : Measure ℂ))).restrict Ω) ↔ p ∈ S) :
    Complex.bergmanSpace (Complex.piLpMeasure (fun _ : Fin n ↦ (volume : Measure ℂ))) Ω =
      Submodule.span ℂ ((fun p : S ↦ (Complex.BergmanSpace.of (monomialFn p.1)
        (differentiable_monomialFn p.1).differentiableOn ((hS p.1).mpr p.2) :
        Lp ℂ 2 ((Complex.piLpMeasure (fun _ : Fin n ↦ (volume : Measure ℂ))).restrict Ω))) ''
        Set.univ) := by
  apply le_antisymm
  · intro u_Lp hu_mem
    have hu_eq := congrArg Subtype.val
      (eq_sum_monomialBergmanElem hΩ hconn h0 hR hS ⟨u_Lp, hu_mem⟩)
    change u_Lp = _ at hu_eq; rw [hu_eq, Submodule.coe_sum]
    refine sum_mem fun p _ ↦ ?_
    rw [SetLike.val_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, mem_univ p, rfl⟩)
  · rw [Submodule.span_le]; rintro _ ⟨p, _, rfl⟩; exact (monomialBergmanElem hS p).2

/-- If no monomial `monomialFn p` belongs to `L²(Ω)` on an open connected Reinhardt domain `Ω`
containing `0`, then `Complex.bergmanSpace μ Ω = ⊥`. -/
theorem bergmanSpace_eq_bot_of_not_memLp {n : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hΩ : IsOpen Ω) (hconn : IsConnected Ω) (h0 : (0 : EuclideanSpace ℂ (Fin n)) ∈ Ω)
    (hR : Complex.IsReinhardt (WithLp.toLp 2 ⁻¹' Ω))
    (hnot : ∀ p : Fin n → ℕ, ¬ MemLp (monomialFn p) 2
      ((Complex.piLpMeasure (fun _ : Fin n ↦ (volume : Measure ℂ))).restrict Ω)) :
    Complex.bergmanSpace (Complex.piLpMeasure (fun _ : Fin n ↦ (volume : Measure ℂ))) Ω = ⊥ := by
  have hS : ∀ p : Fin n → ℕ, MemLp (monomialFn p) 2
      ((Complex.piLpMeasure (fun _ : Fin n ↦ (volume : Measure ℂ))).restrict Ω) ↔
      p ∈ (∅ : Finset (Fin n → ℕ)) := fun p ↦ by simp [hnot p]
  rw [bergmanSpace_eq_span_of_memLp_iff hΩ hconn h0 hR hS]; simp

/-- When no monomial belongs to `L²(Ω)`, `Module.finrank ℂ (Complex.bergmanSpace μ Ω) = 0`. -/
theorem finrank_bergmanSpace_eq_zero_of_not_memLp {n : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hΩ : IsOpen Ω) (hconn : IsConnected Ω) (h0 : (0 : EuclideanSpace ℂ (Fin n)) ∈ Ω)
    (hR : Complex.IsReinhardt (WithLp.toLp 2 ⁻¹' Ω))
    (hnot : ∀ p : Fin n → ℕ, ¬ MemLp (monomialFn p) 2
      ((Complex.piLpMeasure (fun _ : Fin n ↦ (volume : Measure ℂ))).restrict Ω)) :
    Module.finrank ℂ
      (Complex.bergmanSpace (Complex.piLpMeasure (fun _ : Fin n ↦ (volume : Measure ℂ))) Ω) =
      0 := by
  have hbot := bergmanSpace_eq_bot_of_not_memLp hΩ hconn h0 hR hnot
  have : Subsingleton
      (Complex.bergmanSpace (Complex.piLpMeasure (fun _ : Fin n ↦ (volume : Measure ℂ))) Ω) :=
    ⟨fun x y ↦ Subtype.ext (by
      have hx : x.1 ∈ (⊥ : Submodule ℂ _) := hbot ▸ x.2
      have hy : y.1 ∈ (⊥ : Submodule ℂ _) := hbot ▸ y.2
      rw [Submodule.mem_bot] at hx hy; rw [hx, hy])⟩
  exact Module.finrank_zero_of_subsingleton

private noncomputable def monomialBergmanBasis {n : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hΩ : IsOpen Ω) (hconn : IsConnected Ω) (h0 : (0 : EuclideanSpace ℂ (Fin n)) ∈ Ω)
    (hR : Complex.IsReinhardt (WithLp.toLp 2 ⁻¹' Ω)) {S : Finset (Fin n → ℕ)}
    (hS : ∀ p : Fin n → ℕ, MemLp (monomialFn p) 2
      ((Complex.piLpMeasure (fun _ : Fin n ↦ (volume : Measure ℂ))).restrict Ω) ↔ p ∈ S) :
    Module.Basis S ℂ
      (Complex.bergmanSpace (Complex.piLpMeasure (fun _ : Fin n ↦ (volume : Measure ℂ))) Ω) := by
  let μ := Complex.piLpMeasure (fun _ : Fin n ↦ (volume : Measure ℂ))
  refine Module.Basis.mk (v := monomialBergmanElem hS) ?_ ?_
  · rw [Fintype.linearIndependent_iff]; intro g hg i
    have hinner : inner ℂ (monomialBergmanElem hS i)
        (∑ j : S, g j • monomialBergmanElem hS j) = 0 := by rw [hg, inner_zero_right]
    rw [inner_sum] at hinner
    have hterm : ∀ j : S, inner ℂ (monomialBergmanElem hS i)
        (g j • monomialBergmanElem hS j) =
        if j = i then g i * (‖monomialBergmanElem hS i‖ ^ 2 : ℂ) else 0 := fun j ↦ by
      rw [inner_smul_right]; split_ifs with hji
      · subst hji; rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal]
      · have horth : inner ℂ (monomialBergmanElem hS i) (monomialBergmanElem hS j) = 0 := by
          rw [Submodule.coe_inner, L2.inner_def]
          have hae : (fun z ↦ inner ℂ ((monomialBergmanElem hS i : Lp ℂ 2 (μ.restrict Ω)) z)
              ((monomialBergmanElem hS j : Lp ℂ 2 (μ.restrict Ω)) z)) =ᵐ[μ.restrict Ω]
              fun z ↦ conj (monomialFn i.1 z) * monomialFn j.1 z := by
            filter_upwards [Complex.BergmanSpace.coeFn_of (monomialFn i.1)
                (differentiable_monomialFn i.1).differentiableOn ((hS i.1).mpr i.2),
              Complex.BergmanSpace.coeFn_of (monomialFn j.1)
                (differentiable_monomialFn j.1).differentiableOn ((hS j.1).mpr j.2)] with z hi hj
            dsimp only [monomialBergmanElem]; rw [hi, hj, RCLike.inner_apply, mul_comm]
          rw [integral_congr_ae hae]
          exact integral_conj_monomialFn_mul_eq_zero hΩ.measurableSet hR
            (Subtype.coe_ne_coe.mpr (Ne.symm hji))
        rw [horth, mul_zero]
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hinner
    exact (mul_eq_zero.mp hinner).resolve_right (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr
      (norm_monomialFn_Lp_pos hΩ ⟨0, h0⟩ ((hS i.1).mpr i.2)).ne'))
  · intro u _; rw [eq_sum_monomialBergmanElem hΩ hconn h0 hR hS u]
    exact sum_mem fun p _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)

/-- When the square-integrable monomials on an open connected Reinhardt domain `Ω` containing `0`
form a finite set `S`, `Complex.bergmanSpace μ Ω` is finite-dimensional over `ℂ`. -/
theorem finiteDimensional_bergmanSpace_of_memLp_iff {n : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hΩ : IsOpen Ω) (hconn : IsConnected Ω) (h0 : (0 : EuclideanSpace ℂ (Fin n)) ∈ Ω)
    (hR : Complex.IsReinhardt (WithLp.toLp 2 ⁻¹' Ω)) {S : Finset (Fin n → ℕ)}
    (hS : ∀ p : Fin n → ℕ, MemLp (monomialFn p) 2
      ((Complex.piLpMeasure (fun _ : Fin n ↦ (volume : Measure ℂ))).restrict Ω) ↔ p ∈ S) :
    FiniteDimensional ℂ
      (Complex.bergmanSpace (Complex.piLpMeasure (fun _ : Fin n ↦ (volume : Measure ℂ))) Ω) :=
  Module.Finite.of_basis (monomialBergmanBasis hΩ hconn h0 hR hS)

/-- When the square-integrable monomials on an open connected Reinhardt domain `Ω` containing `0`
form a finite set `S`, `Module.finrank ℂ (Complex.bergmanSpace μ Ω) = S.card`. -/
theorem finrank_bergmanSpace_of_memLp_iff {n : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hΩ : IsOpen Ω) (hconn : IsConnected Ω) (h0 : (0 : EuclideanSpace ℂ (Fin n)) ∈ Ω)
    (hR : Complex.IsReinhardt (WithLp.toLp 2 ⁻¹' Ω)) {S : Finset (Fin n → ℕ)}
    (hS : ∀ p : Fin n → ℕ, MemLp (monomialFn p) 2
      ((Complex.piLpMeasure (fun _ : Fin n ↦ (volume : Measure ℂ))).restrict Ω) ↔ p ∈ S) :
    Module.finrank ℂ
      (Complex.bergmanSpace (Complex.piLpMeasure (fun _ : Fin n ↦ (volume : Measure ℂ))) Ω) =
      S.card := by
  rw [Module.finrank_eq_card_basis (monomialBergmanBasis hΩ hconn h0 hR hS), Fintype.card_coe]

private lemma memLp_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α} (s : Finset ι)
    {f : ι → α → ℂ} {p : ℝ≥0∞} (hf : ∀ i ∈ s, MemLp (f i) p μ) :
    MemLp (fun x ↦ ∑ i ∈ s, f i x) p μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℂ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Explicit Bergman kernel expansion over finitely many square-integrable monomials.** On an
open connected Reinhardt domain `Ω` containing `0` whose square-integrable monomials are `S`,
`Complex.bergmanKernel μ Ω z w = ∑ p ∈ S, (∫ x in Ω, ‖monomialFn p x‖ ^ 2 ∂μ)⁻¹ * z^p * conj (w^p)`
for all `z, w ∈ Ω`. -/
theorem bergmanKernel_eq_sum_monomialFn_of_memLp_iff {n : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hΩ : IsOpen Ω) (hconn : IsConnected Ω) (h0 : (0 : EuclideanSpace ℂ (Fin n)) ∈ Ω)
    (hR : Complex.IsReinhardt (WithLp.toLp 2 ⁻¹' Ω))
    {S : Finset (Fin n → ℕ)}
    (hS : ∀ p : Fin n → ℕ, MemLp (monomialFn p) 2
      ((Complex.piLpMeasure (fun _ : Fin n ↦ (volume : Measure ℂ))).restrict Ω) ↔ p ∈ S)
    {z w : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Ω) (hw : w ∈ Ω) :
    Complex.bergmanKernel (Complex.piLpMeasure (fun _ : Fin n ↦ (volume : Measure ℂ))) Ω z w =
      ∑ p ∈ S,
        (((∫ x in Ω, ‖monomialFn p x‖ ^ 2
          ∂(Complex.piLpMeasure (fun _ : Fin n ↦ (volume : Measure ℂ)))) : ℝ)⁻¹ : ℂ) *
          monomialFn p z * conj (monomialFn p w) := by
  let μ := Complex.piLpMeasure (fun _ : Fin n ↦ (volume : Measure ℂ))
  let I_sq : (Fin n → ℕ) → ℝ := fun p ↦ ∫ x in Ω, ‖monomialFn p x‖ ^ 2 ∂μ
  let g : EuclideanSpace ℂ (Fin n) → ℂ := fun x ↦
    ∑ p ∈ S, ((I_sq p)⁻¹ : ℂ) * monomialFn p x * conj (monomialFn p w)
  have hg_diff : DifferentiableOn ℂ g Ω := fun x _ ↦
    DifferentiableWithinAt.fun_sum fun p _ ↦
      ((differentiable_monomialFn p x).differentiableWithinAt.const_mul _).mul_const _
  have hg_memLp : MemLp g 2 (μ.restrict Ω) :=
    memLp_sum_finset S fun p hp ↦ (((hS p).mpr hp).const_mul ((I_sq p)⁻¹ : ℂ)).mul_const _
  refine Complex.eq_bergmanKernel_of_reproducing hΩ hw hg_diff hg_memLp (fun f hf hfm ↦ ?_) z hz
  let c : (Fin n → ℕ) → ℂ := Complex.holomorphicTaylorCoeff (f ∘ WithLp.toLp 2) 0
  have hf_sum : ∀ x ∈ Ω, f x = ∑ q ∈ S, c q * monomialFn q x := fun x hx ↦
    eq_sum_monomialFn_of_memLp_iff hΩ hconn h0 hR hS hf hfm hx
  have hpair_int : ∀ p ∈ S, ∀ q ∈ S,
      IntegrableOn (fun x ↦ conj (monomialFn p x) * monomialFn q x) Ω μ := by
    intro p hp q hq
    have hp_m := (hS p).mpr hp; have hq_m := (hS q).mpr hq
    change Integrable (fun x ↦ conj (monomialFn p x) * monomialFn q x) (μ.restrict Ω)
    refine (L2.integrable_inner (hp_m.toLp _) (hq_m.toLp _)).congr ?_
    filter_upwards [hp_m.coeFn_toLp, hq_m.coeFn_toLp] with x h1 h2
    rw [h1, h2, RCLike.inner_apply, mul_comm]
  have hcongr : ∀ x ∈ Ω, conj (g x) * f x =
      ∑ p ∈ S, ∑ q ∈ S, (((I_sq p)⁻¹ : ℂ) * monomialFn p w * c q) *
        (conj (monomialFn p x) * monomialFn q x) := fun x hx ↦ by
    rw [hf_sum x hx]; dsimp only [g]; rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [map_mul, map_inv₀, Complex.conj_ofReal,
      RingHomCompTriple.comp_apply, RingHom.id_apply]
    ring
  rw [setIntegral_congr_fun hΩ.measurableSet hcongr,
    integral_finsetSum S fun p hp ↦ integrable_sum_finset S fun q hq ↦
      (hpair_int p hp q hq).const_mul _]
  have hp_eval : ∀ p ∈ S,
      (∫ x in Ω, (∑ q ∈ S, (((I_sq p)⁻¹ : ℂ) * monomialFn p w * c q) *
        (conj (monomialFn p x) * monomialFn q x)) ∂μ) = c p * monomialFn p w := fun p hp ↦ by
    rw [integral_finsetSum S fun q hq ↦ (hpair_int p hp q hq).const_mul _]
    have hq_eval : ∀ q ∈ S,
        (∫ x in Ω, (((I_sq p)⁻¹ : ℂ) * monomialFn p w * c q) *
          (conj (monomialFn p x) * monomialFn q x) ∂μ) =
        if q = p then c p * monomialFn p w else 0 := fun q _ ↦ by
      rw [integral_const_mul]
      split_ifs with hqp
      · subst q
        have hself : (∫ x in Ω, conj (monomialFn p x) * monomialFn p x ∂μ) = (I_sq p : ℂ) := by
          have heq : (fun x ↦ conj (monomialFn p x) * monomialFn p x) =
              fun x ↦ ((‖monomialFn p x‖ ^ 2 : ℝ) : ℂ) := by
            ext x; rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          rw [heq, integral_complex_ofReal]
        have hne : (I_sq p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
          (integral_norm_monomialFn_sq_pos hΩ ⟨0, h0⟩ ((hS p).mpr hp)).ne'
        rw [hself]
        calc (((I_sq p)⁻¹ : ℂ) * monomialFn p w * c p) * (I_sq p : ℂ)
            = (((I_sq p : ℂ))⁻¹ * (I_sq p : ℂ)) * (c p * monomialFn p w) := by ring
          _ = c p * monomialFn p w := by rw [inv_mul_cancel₀ hne, one_mul]
      · rw [integral_conj_monomialFn_mul_eq_zero hΩ.measurableSet hR (Ne.symm hqp), mul_zero]
    rw [Finset.sum_congr rfl hq_eval, Finset.sum_ite_eq' S p]
    simp [hp]
  rw [Finset.sum_congr rfl hp_eval, ← hf_sum w hw]

/-- Finite set `{p : Fin n → ℕ | multiIndexNorm p ≤ k}` of multi-indices of total degree `≤ k`. -/
def multiIndicesLe (n k : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.range (k + 1)).filter fun p ↦ multiIndexNorm p ≤ k

/-- Definitional unfolding of `multiIndicesLe`. -/
theorem multiIndicesLe_def (n k : ℕ) : multiIndicesLe n k =
    (Fintype.piFinset fun _ : Fin n ↦ Finset.range (k + 1)).filter
      fun p ↦ multiIndexNorm p ≤ k := by rfl

/-- Membership characterization of `multiIndicesLe`: `p ∈ multiIndicesLe n k ↔ |p| ≤ k`. -/
@[simp, grind =]
theorem mem_multiIndicesLe_iff {n k : ℕ} {p : Fin n → ℕ} :
    p ∈ multiIndicesLe n k ↔ multiIndexNorm p ≤ k := by
  rw [multiIndicesLe_def, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun i ↦ Finset.mem_range.mpr ?_, h⟩⟩
  have hi : p i ≤ multiIndexNorm p :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  omega

private lemma multiIndexNorm_cons {n : ℕ} (a : ℕ) (q : Fin n → ℕ) :
    multiIndexNorm (Fin.cons a q) = a + multiIndexNorm q := by
  rw [multiIndexNorm_def, Fin.sum_univ_succ]; simp [multiIndexNorm_def]

/-- **Stars-and-bars multi-index count.** The number of multi-indices `p : Fin n → ℕ` satisfying
`multiIndexNorm p ≤ k` equals `Nat.choose (n + k) k`. -/
theorem card_multiIndices_le (n k : ℕ) : (multiIndicesLe n k).card = Nat.choose (n + k) k := by
  induction n generalizing k with
  | zero =>
      have hfilt : multiIndicesLe 0 k = {0} := by
        ext p; rw [mem_multiIndicesLe_iff, Finset.mem_singleton, Subsingleton.elim p 0]
        simp [multiIndexNorm_def]
      rw [zero_add, Nat.choose_self, hfilt, Finset.card_singleton]
  | succ n ih_n =>
      induction k with
      | zero =>
          have hfilt : multiIndicesLe (n + 1) 0 = {0} := by
            ext p; rw [mem_multiIndicesLe_iff, Finset.mem_singleton, Nat.le_zero,
              multiIndexNorm_def, Finset.sum_eq_zero_iff]
            exact ⟨fun h ↦ funext fun i ↦ h i (Finset.mem_univ i), fun h _ _ ↦ by subst h; rfl⟩
          rw [add_zero, Nat.choose_zero_right, hfilt, Finset.card_singleton]
      | succ k ih_k =>
          set A := multiIndicesLe (n + 1) (k + 1)
          let P0 : (Fin (n + 1) → ℕ) → Prop := fun p ↦ p 0 = 0
          have hpart := Finset.card_filter_add_card_filter_not (s := A) P0
          have hcard0 : (A.filter P0).card = Nat.choose (n + (k + 1)) (k + 1) := by
            rw [← ih_n (k + 1)]
            refine Finset.card_bij (fun p _ ↦ Fin.tail p) ?_ ?_ ?_
            · intro p hp
              rw [Finset.mem_filter, mem_multiIndicesLe_iff] at hp; rw [mem_multiIndicesLe_iff]
              have hsum : multiIndexNorm p = p 0 + multiIndexNorm (Fin.tail p) :=
                Fin.sum_univ_succ p
              dsimp [P0] at hp; omega
            · intro p₁ hp₁ p₂ hp₂ htail; rw [Finset.mem_filter] at hp₁ hp₂
              rw [← Fin.cons_self_tail p₁, ← Fin.cons_self_tail p₂, hp₁.2, hp₂.2, htail]
            · intro q hq; rw [mem_multiIndicesLe_iff] at hq
              refine ⟨Fin.cons 0 q, ?_, by ext i; simp⟩
              rw [Finset.mem_filter, mem_multiIndicesLe_iff, multiIndexNorm_cons]
              exact ⟨by omega, rfl⟩
          have hcard1 : (A.filter (fun p ↦ ¬ P0 p)).card = Nat.choose (n + 1 + k) k := by
            rw [← ih_k]
            refine Finset.card_bij (fun p _ ↦ Fin.cons (p 0 - 1) (Fin.tail p)) ?_ ?_ ?_
            · intro p hp
              rw [Finset.mem_filter, mem_multiIndicesLe_iff] at hp
              rw [mem_multiIndicesLe_iff, multiIndexNorm_cons]
              have h1 : multiIndexNorm p = p 0 + multiIndexNorm (Fin.tail p) := Fin.sum_univ_succ p
              dsimp [P0] at hp; omega
            · intro p₁ hp₁ p₂ hp₂ heq; rw [Finset.mem_filter] at hp₁ hp₂
              have h0_eq : p₁ 0 - 1 = p₂ 0 - 1 := by simpa using congr_fun heq 0
              have htail_eq : Fin.tail p₁ = Fin.tail p₂ := by simpa using congrArg Fin.tail heq
              dsimp [P0] at hp₁ hp₂
              rw [← Fin.cons_self_tail p₁, ← Fin.cons_self_tail p₂, show p₁ 0 = p₂ 0 by omega,
                htail_eq]
            · intro q hq; rw [mem_multiIndicesLe_iff] at hq
              let p : Fin (n + 1) → ℕ := Fin.cons (q 0 + 1) (Fin.tail q)
              refine ⟨p, ?_, by simp [p, Fin.cons_self_tail]⟩
              rw [Finset.mem_filter, mem_multiIndicesLe_iff]
              have h1 : multiIndexNorm q = q 0 + multiIndexNorm (Fin.tail q) := Fin.sum_univ_succ q
              have h2 : multiIndexNorm p = (q 0 + 1) + multiIndexNorm (Fin.tail q) :=
                multiIndexNorm_cons _ _
              exact ⟨by omega, by simp [P0, p]⟩
          rw [← hpart, hcard0, hcard1, show n + 1 + k = n + k + 1 by omega,
            show n + (k + 1) = n + k + 1 by omega, show n + 1 + (k + 1) = n + k + 1 + 1 by omega,
            add_comm, ← Nat.choose_succ_succ (n + k + 1) k]

/-- Characterization of multi-indices of total degree `≤ 1`: either `p = 0` or `p = Pi.single j 1`
for some coordinate `j : Fin n`. -/
theorem multiIndexNorm_le_one_iff {n : ℕ} {p : Fin n → ℕ} :
    multiIndexNorm p ≤ 1 ↔ p = 0 ∨ ∃ j : Fin n, p = Pi.single j 1 := by
  constructor
  · intro h
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h0 | h1
    · left
      rw [multiIndexNorm_def, Finset.sum_eq_zero_iff] at h0
      exact funext fun i ↦ h0 i (Finset.mem_univ i)
    · right
      have hpos : 0 < ∑ i : Fin n, p i := by rw [← multiIndexNorm_def, h1]; exact zero_lt_one
      obtain ⟨j, _, _⟩ := Finset.sum_pos_iff.mp hpos
      refine ⟨j, ?_⟩
      have hsplit := Finset.add_sum_erase Finset.univ p (Finset.mem_univ j)
      rw [← multiIndexNorm_def, h1] at hsplit
      have hrest : ∑ i ∈ Finset.univ.erase j, p i = 0 := by omega
      have hpj : p j = 1 := by omega
      rw [Finset.sum_eq_zero_iff] at hrest
      ext i
      by_cases hij : i = j
      · subst hij; simp [hpj]
      · simp [Pi.single_eq_of_ne hij, hrest i (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)]
  · rintro (rfl | ⟨j, rfl⟩) <;> simp

/-- Explicit enumeration `multiIndicesLe n 1 = insert 0 {Pi.single j 1 | j : Fin n}`. -/
theorem multiIndicesLe_one (n : ℕ) :
    multiIndicesLe n 1 =
      insert 0 (Finset.univ.image fun j : Fin n ↦ (Pi.single j 1 : Fin n → ℕ)) := by
  ext p
  rw [mem_multiIndicesLe_iff, multiIndexNorm_le_one_iff, Finset.mem_insert, Finset.mem_image]
  simp [eq_comm]

/-- **Degree-one Bergman kernel formula on Reinhardt domains.** When the square-integrable
monomials on an open connected Reinhardt domain `Ω` containing `0` are precisely those with
`multiIndexNorm p ≤ 1`, the Bergman kernel takes the affine-diagonal Hermitian form
`K_Ω(z, w) = (μ.real Ω)⁻¹ + ∑ j, (∫ x in Ω, ‖x j‖ ^ 2 ∂μ)⁻¹ * z j * conj (w j)` on `Ω`. -/
theorem bergmanKernel_of_memLp_iff_le_one {n : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hΩ : IsOpen Ω) (hconn : IsConnected Ω) (h0 : (0 : EuclideanSpace ℂ (Fin n)) ∈ Ω)
    (hR : Complex.IsReinhardt (WithLp.toLp 2 ⁻¹' Ω))
    (hS1 : ∀ p : Fin n → ℕ, MemLp (monomialFn p) 2
      ((Complex.piLpMeasure (fun _ : Fin n ↦ (volume : Measure ℂ))).restrict Ω) ↔
      multiIndexNorm p ≤ 1)
    {z w : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Ω) (hw : w ∈ Ω) :
    Complex.bergmanKernel (Complex.piLpMeasure (fun _ : Fin n ↦ (volume : Measure ℂ))) Ω z w =
      (((Complex.piLpMeasure (fun _ : Fin n ↦ (volume : Measure ℂ))).real Ω)⁻¹ : ℂ) +
        ∑ j : Fin n,
          (((∫ x in Ω, ‖x j‖ ^ 2
            ∂(Complex.piLpMeasure (fun _ : Fin n ↦ (volume : Measure ℂ)))) : ℝ)⁻¹ : ℂ) *
            z j * conj (w j) := by
  have hS : ∀ p : Fin n → ℕ, MemLp (monomialFn p) 2
      ((Complex.piLpMeasure (fun _ : Fin n ↦ (volume : Measure ℂ))).restrict Ω) ↔
      p ∈ multiIndicesLe n 1 := fun p ↦ (hS1 p).trans mem_multiIndicesLe_iff.symm
  rw [bergmanKernel_eq_sum_monomialFn_of_memLp_iff hΩ hconn h0 hR hS hz hw, multiIndicesLe_one]
  have h0_notMem :
      (0 : Fin n → ℕ) ∉ Finset.univ.image (fun j : Fin n ↦ (Pi.single j 1 : Fin n → ℕ)) := by
    rw [Finset.mem_image]; rintro ⟨j, _, hj⟩
    have := congr_fun hj j; simp at this
  have hinj : ∀ j₁ ∈ (Finset.univ : Finset (Fin n)), ∀ j₂ ∈ (Finset.univ : Finset (Fin n)),
      (Pi.single j₁ 1 : Fin n → ℕ) = (Pi.single j₂ 1 : Fin n → ℕ) → j₁ = j₂ := by
    intro j₁ _ j₂ _ heq; by_contra hne
    have h1 := congr_fun heq j₁; simp [Pi.single_eq_of_ne hne] at h1
  rw [Finset.sum_insert h0_notMem, Finset.sum_image hinj]
  simp only [monomialFn_zero, norm_one, one_pow, setIntegral_const, smul_eq_mul, mul_one,
    map_one, monomialFn_single, pow_one]

end Papers.arxiv_2602_13732
