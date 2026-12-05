module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jokubas Petkevicius, "Spectral Collapse
   Under Geometric Alignment of Extreme Events", arXiv:2606.25810,
   https://arxiv.org/abs/2606.25810v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.EffectiveRank
public import PaperLib.Analysis.Matrix.RayleighBound
public import PaperLib.Probability.StochasticCalculus.QuadraticVariation.Bracket
public import PaperLib.Probability.StochasticCalculus.QuadraticVariation.Uniqueness
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic

import PaperLib.LinearAlgebra.TensorProduct.Rank
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Spectral Collapse Under Geometric Alignment of Extreme Events: Definitions and Lemmas

This module formalizes the foundational definitions, stochastic quadratic covariation models, and
preliminary spectral and matrix inequalities from J. Petkevicius, *"Spectral Collapse Under
Geometric Alignment of Extreme Events"* (`arXiv:2606.25810v1`).

## Main declarations

- **Increment matrix, jump matrix, eigenvalues, effective rank, and spectral weight**:
  `incrementMatrixDensity`, `incrementMatrixDensity_apply`,
  `incrementMatrixDensity_eq_of_hasDerivAt`, `posSemidef_incrementMatrixDensity_of_integral`,
  `isPredictableQuadVar_integral_diag`, `isPredictableQuadVar_matrix_diag`,
  `jumpMatrix`, `jumpMatrix_def`, `jumpMatrix_apply`, `isHermitian_jumpMatrix`,
  `posSemidef_jumpMatrix`, `rank_jumpMatrix_le`,
  `orderedEigenvalues`, `orderedEigenvalues_antitone`, `orderedEigenvalues_nonneg`,
  `leadingEigenvalue`, `symmPart`, `isHermitian_symmPart`, `symmPart_eq_self`,
  `topEigenvalue`, `topEigenvalue_eq_leadingEigenvalue`,
  `effectiveRank`, `effectiveRank_def`, `one_le_effectiveRank`, `effectiveRank_le_dim`,
  `effectiveRank_eq_one_iff`, `effectiveRank_eq_dim_iff`,
  `spectralWeight`, `matrixSpectralWeight`, `matrixSpectralWeight_eq_spectralWeight`,
  `spectralWeight_pos`, `spectralWeight_le_one_of_posSemidef`.
- **Pathwise and mean quadratic covariation**:
  `normalizedDir`, `norm_normalizedDir`, `sq_norm_smul_vecMulVec_normalizedDir`,
  `pathwiseDiffusionCov`, `pathwiseJumpCov`, `pathwiseQuadCov`,
  `posSemidef_pathwiseDiffusionCov`, `posSemidef_pathwiseJumpCov`, `posSemidef_pathwiseQuadCov`,
  `pathwiseJumpCov_eq_jumpMatrix`, `meanQuadCov`, `meanQuadCov_eq_add`.
- **Preliminary spectral and trace lemmas**:
  `leadingEigenvalue_le_trace`, `trace_le_dim_mul_leadingEigenvalue`,
  `trace_jumpMatrix`, `abs_dotProduct_mulVec_le_opNorm`, `opNorm_sq_le_trace_mul_self`,
  `weyl_eigenvalues_le_add`, `weyl_add_le_eigenvalues`, `weyl_eigenvalues_of_posSemidef`.

## Source correspondence

- Section 2 (Definitions): `incrementMatrixDensity`, `jumpMatrix`, `orderedEigenvalues`,
  `leadingEigenvalue`, `symmPart`, `topEigenvalue`, `effectiveRank`, `spectralWeight`,
  `matrixSpectralWeight`, and their positivity, rank, and characterization properties.
- Section 3 (Stochastic Model): `normalizedDir`, `pathwiseDiffusionCov`, `pathwiseJumpCov`,
  `pathwiseQuadCov`, `pathwiseJumpCov_eq_jumpMatrix`, `meanQuadCov`, and `meanQuadCov_eq_add`.
- Section 4 (Preliminary Lemmas): `leadingEigenvalue_le_trace`,
  `trace_le_dim_mul_leadingEigenvalue`, `trace_jumpMatrix`, `abs_dotProduct_mulVec_le_opNorm`,
  `opNorm_sq_le_trace_mul_self`, `weyl_eigenvalues_le_add`, `weyl_add_le_eigenvalues`, and
  `weyl_eigenvalues_of_posSemidef`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_25810

open scoped Matrix NNReal Topology

/-! ### 1. Definitions: Increment Matrix Density, Jump Matrix, Spectrum, and Weights -/

section Definitions

/-- Entrywise time derivative of a quadratic covariation process `quadCov` at time `t` and sample
`ω`, forming the `d × d` increment matrix density. -/
noncomputable def incrementMatrixDensity {Ω : Type*} {d : ℕ}
    (quadCov : Fin d → Fin d → ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ deriv (fun s ↦ quadCov i j s ω) t

/-- Entrywise evaluation of `incrementMatrixDensity`. -/
@[simp, grind =]
theorem incrementMatrixDensity_apply {Ω : Type*} {d : ℕ}
    (quadCov : Fin d → Fin d → ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) (i j : Fin d) :
    incrementMatrixDensity quadCov t ω i j = deriv (fun s ↦ quadCov i j s ω) t :=
  rfl

/-- If every entry `s ↦ quadCov i j s ω` has derivative `Q i j` at `t`, then
`incrementMatrixDensity quadCov t ω = Q`. -/
theorem incrementMatrixDensity_eq_of_hasDerivAt {Ω : Type*} {d : ℕ}
    {quadCov : Fin d → Fin d → ℝ → Ω → ℝ} {t : ℝ} {ω : Ω} {Q : Matrix (Fin d) (Fin d) ℝ}
    (h : ∀ i j, HasDerivAt (fun s ↦ quadCov i j s ω) (Q i j) t) :
    incrementMatrixDensity quadCov t ω = Q := by
  ext i j
  exact (h i j).deriv

/-- When `quadCov i j s ω = ∫ u in (0 : ℝ)..s, Q u ω i j` for an interval-integrable density `Q`
that is strongly measurable near `t`, continuous at `t`, and positive semidefinite at `t`, the
increment matrix density at `t` is positive semidefinite. -/
theorem posSemidef_incrementMatrixDensity_of_integral {Ω : Type*} {d : ℕ}
    {quadCov : Fin d → Fin d → ℝ → Ω → ℝ} {Q : ℝ → Ω → Matrix (Fin d) (Fin d) ℝ}
    {t : ℝ} {ω : Ω}
    (hcov : ∀ i j s, quadCov i j s ω = ∫ u in (0 : ℝ)..s, Q u ω i j)
    (hint : ∀ i j, IntervalIntegrable (fun u ↦ Q u ω i j) MeasureTheory.volume 0 t)
    (hmeas : ∀ i j, StronglyMeasurableAtFilter
      (fun u ↦ Q u ω i j) (𝓝 t) MeasureTheory.volume)
    (hcont : ∀ i j, ContinuousAt (fun u ↦ Q u ω i j) t)
    (hpsd : (Q t ω).PosSemidef) :
    (incrementMatrixDensity quadCov t ω).PosSemidef := by
  have hderiv : ∀ i j, HasDerivAt (fun s ↦ quadCov i j s ω) (Q t ω i j) t := by
    intro i j
    simp_rw [hcov i j]
    exact intervalIntegral.integral_hasDerivAt_right (hint i j) (hmeas i j) (hcont i j)
  rwa [incrementMatrixDensity_eq_of_hasDerivAt hderiv]

/-- A real process `M` whose squared process minus `∫ u in (0 : ℝ)..(t : ℝ), q u ω` is a
martingale for a nonnegative integrable density `q` has that cumulative integral as its
predictable quadratic variation. -/
theorem isPredictableQuadVar_integral_diag {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : MeasureTheory.Measure Ω} {ℱ : MeasureTheory.Filtration ℝ≥0 mΩ}
    (M : ℝ≥0 → Ω → ℝ) (q : ℝ → Ω → ℝ)
    (hsa : MeasureTheory.StronglyAdapted ℱ
      fun t ω ↦ ∫ u in (0 : ℝ)..(t : ℝ), q u ω)
    (hintP : ∀ t : ℝ≥0, MeasureTheory.Integrable
      (fun ω ↦ ∫ u in (0 : ℝ)..(t : ℝ), q u ω) P)
    (hint_ae : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      IntervalIntegrable (fun u ↦ q u ω) MeasureTheory.volume 0 (t : ℝ))
    (hnonneg_ae : ∀ᵐ ω ∂P, ∀ u : ℝ, 0 ≤ u → 0 ≤ q u ω)
    (hmart : MeasureTheory.Martingale
      (fun t ω ↦ M t ω ^ 2 - ∫ u in (0 : ℝ)..(t : ℝ), q u ω) ℱ P) :
    ProbabilityTheory.IsPredictableQuadVar ℱ P M
      (fun t ω ↦ ∫ u in (0 : ℝ)..(t : ℝ), q u ω) := by
  rw [ProbabilityTheory.isPredictableQuadVar_iff]
  refine ⟨hsa, hintP, Filter.Eventually.of_forall fun ω ↦ intervalIntegral.integral_same, ?_,
    hmart⟩
  filter_upwards [hint_ae, hnonneg_ae] with ω hintω hnnω
  refine ⟨?_, ?_⟩
  · let g : ℝ → ℝ := fun u ↦ if 0 ≤ u then q u ω else 0
    have hg_int : ∀ b : ℝ, IntervalIntegrable g MeasureTheory.volume 0 b := by
      intro b
      rcases le_total 0 b with hb | hb
      · let t : ℝ≥0 := ⟨b, hb⟩
        refine (hintω t).congr_ae ?_
        rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
        refine Filter.Eventually.of_forall fun u hu ↦ ?_
        rw [Set.uIoc_of_le (show (0 : ℝ) ≤ (t : ℝ) from t.2)] at hu
        change q u ω = if 0 ≤ u then q u ω else 0
        split_ifs with h
        · rfl
        · exact absurd hu.1.le h
      · rw [IntervalIntegrable.symm_iff]
        refine IntervalIntegrable.zero.congr_ae ?_
        rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
        have hne0 : ∀ᵐ u ∂MeasureTheory.volume, u ≠ (0 : ℝ) :=
          MeasureTheory.ae_iff.mpr (by simp)
        filter_upwards [hne0] with u hu0 hu
        rw [Set.uIoc_of_le hb] at hu
        change (0 : ℝ) = if 0 ≤ u then q u ω else 0
        split_ifs with h
        · exact absurd h (not_le.mpr (lt_of_le_of_ne hu.2 hu0))
        · rfl
    have hcont_g : Continuous (fun x : ℝ ↦ ∫ u in (0 : ℝ)..x, g u) :=
      intervalIntegral.continuous_primitive (fun a b ↦ (hg_int a).symm.trans (hg_int b)) 0
    refine (hcont_g.comp continuous_subtype_val).congr fun t ↦ ?_
    refine intervalIntegral.integral_congr_ae_restrict ?_
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    refine Filter.Eventually.of_forall fun u hu ↦ ?_
    rw [Set.uIoc_of_le (show (0 : ℝ) ≤ (t : ℝ) from t.2)] at hu
    split_ifs with h
    · rfl
    · exact absurd hu.1.le h
  · intro s t hst
    have hsub : Set.uIcc (s : ℝ) (t : ℝ) ⊆ Set.uIcc (0 : ℝ) (t : ℝ) := by
      rw [Set.uIcc_of_le (NNReal.coe_le_coe.mpr hst),
        Set.uIcc_of_le (show (0 : ℝ) ≤ (t : ℝ) from t.2)]
      exact Set.Icc_subset_Icc_left (show (0 : ℝ) ≤ (s : ℝ) from s.2)
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hintω s) ((hintω t).mono_set hsub)
    have hnonneg_st : 0 ≤ ∫ u in (s : ℝ)..(t : ℝ), q u ω :=
      intervalIntegral.integral_nonneg (NNReal.coe_le_coe.mpr hst)
        fun u hu ↦ hnnω u ((show (0 : ℝ) ≤ (s : ℝ) from s.2).trans hu.1)
    linarith

/-- Specialization of `isPredictableQuadVar_integral_diag` to the `i`-th diagonal entry of a
positive-semidefinite matrix density `Q`. -/
theorem isPredictableQuadVar_matrix_diag {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : MeasureTheory.Measure Ω} {ℱ : MeasureTheory.Filtration ℝ≥0 mΩ}
    {d : ℕ} (i : Fin d) (M : ℝ≥0 → Ω → ℝ) (Q : ℝ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (hsa : MeasureTheory.StronglyAdapted ℱ
      fun t ω ↦ ∫ u in (0 : ℝ)..(t : ℝ), Q u ω i i)
    (hintP : ∀ t : ℝ≥0, MeasureTheory.Integrable
      (fun ω ↦ ∫ u in (0 : ℝ)..(t : ℝ), Q u ω i i) P)
    (hint_ae : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      IntervalIntegrable (fun u ↦ Q u ω i i) MeasureTheory.volume 0 (t : ℝ))
    (hpsd_ae : ∀ᵐ ω ∂P, ∀ u : ℝ, 0 ≤ u → (Q u ω).PosSemidef)
    (hmart : MeasureTheory.Martingale
      (fun t ω ↦ M t ω ^ 2 - ∫ u in (0 : ℝ)..(t : ℝ), Q u ω i i) ℱ P) :
    ProbabilityTheory.IsPredictableQuadVar ℱ P M
      (fun t ω ↦ ∫ u in (0 : ℝ)..(t : ℝ), Q u ω i i) := by
  refine isPredictableQuadVar_integral_diag M (fun u ω ↦ Q u ω i i) hsa hintP hint_ae ?_ hmart
  filter_upwards [hpsd_ae] with ω hpsdω u hu
  have hq := (hpsdω u hu).dotProduct_mulVec_nonneg (Pi.single i (1 : ℝ))
  simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using hq

/-- Jump matrix `∑ k : Fin m, θ k • vecMulVec (v k) (v k)` built from `m` jump weights `θ` and
direction vectors `v` in `ℝ^d`. -/
def jumpMatrix {d : ℕ} (m : ℕ) (θ : Fin m → ℝ)
    (v : Fin m → EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  ∑ k : Fin m, θ k • Matrix.vecMulVec (v k).ofLp (v k).ofLp

/-- Definitional formula for `jumpMatrix`. -/
theorem jumpMatrix_def {d : ℕ} (m : ℕ) (θ : Fin m → ℝ)
    (v : Fin m → EuclideanSpace ℝ (Fin d)) :
    jumpMatrix m θ v = ∑ k : Fin m, θ k • Matrix.vecMulVec (v k).ofLp (v k).ofLp :=
  rfl

/-- Entrywise evaluation of `jumpMatrix`. -/
@[simp, grind =]
theorem jumpMatrix_apply {d : ℕ} (m : ℕ) (θ : Fin m → ℝ)
    (v : Fin m → EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    jumpMatrix m θ v i j = ∑ k : Fin m, θ k * v k i * v k j := by
  simp [jumpMatrix, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, mul_assoc]

/-- Every real `jumpMatrix` is symmetric (`IsHermitian`). -/
theorem isHermitian_jumpMatrix {d : ℕ} (m : ℕ) (θ : Fin m → ℝ)
    (v : Fin m → EuclideanSpace ℝ (Fin d)) :
    (jumpMatrix m θ v).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, jumpMatrix_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- A `jumpMatrix` with nonnegative weights `θ k ≥ 0` is positive semidefinite. -/
theorem posSemidef_jumpMatrix {d : ℕ} {m : ℕ} {θ : Fin m → ℝ}
    (hθ : ∀ k : Fin m, 0 ≤ θ k) (v : Fin m → EuclideanSpace ℝ (Fin d)) :
    (jumpMatrix m θ v).PosSemidef := by
  rw [jumpMatrix_def]
  refine Finset.sum_induction _ (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M.PosSemidef)
    (fun _ _ hA hB ↦ hA.add hB) Matrix.PosSemidef.zero fun k _ ↦ ?_
  have hk : (Matrix.vecMulVec (v k).ofLp (v k).ofLp).PosSemidef := by
    simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (v k).ofLp
  exact hk.smul (hθ k)

/-- The rank of `jumpMatrix m θ v` is at most the number of jump terms `m`. -/
theorem rank_jumpMatrix_le {d : ℕ} (m : ℕ) (θ : Fin m → ℝ)
    (v : Fin m → EuclideanSpace ℝ (Fin d)) :
    (jumpMatrix m θ v).rank ≤ m := by
  rw [jumpMatrix_def]
  exact Matrix.rank_sum_smul_vecMulVec_le θ (fun k ↦ (v k).ofLp) (fun k ↦ (v k).ofLp)

/-- Decreasingly ordered eigenvalues `λ_1 ≥ λ_2 ≥ ... ≥ λ_d` of a real symmetric matrix `A`,
indexed by `Fin d`. -/
noncomputable def orderedEigenvalues {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) : Fin d → ℝ :=
  fun k ↦ hA.eigenvalues₀ (k.cast (Fintype.card_fin d).symm)

/-- The eigenvalues `orderedEigenvalues hA` are antitone (nonincreasing) in the index. -/
theorem orderedEigenvalues_antitone {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) :
    Antitone (orderedEigenvalues hA) :=
  fun _ _ hij ↦ hA.eigenvalues₀_antitone hij

/-- Every eigenvalue in `orderedEigenvalues` of a positive-semidefinite matrix is nonnegative. -/
theorem orderedEigenvalues_nonneg {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) (k : Fin d) :
    0 ≤ orderedEigenvalues hA.isHermitian k :=
  hA.eigenvalues₀_nonneg (k.cast (Fintype.card_fin d).symm)

/-- The largest (leading) eigenvalue `λ_1(A)` of a real symmetric `d × d` matrix `A` (`0 < d`). -/
noncomputable def leadingEigenvalue {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (hd : 0 < d) : ℝ :=
  orderedEigenvalues hA ⟨0, hd⟩

/-- Every sorted eigenvalue of `A` is bounded above by `leadingEigenvalue hA hd`. -/
theorem orderedEigenvalues_le_leadingEigenvalue {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (hd : 0 < d) (k : Fin d) :
    orderedEigenvalues hA k ≤ leadingEigenvalue hA hd :=
  orderedEigenvalues_antitone hA (Nat.zero_le k.1)

/-- Symmetric part `(1 / 2) • (A + Aᵀ)` of a real square matrix `A`. -/
noncomputable def symmPart {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (2⁻¹ : ℝ) • (A + Aᵀ)

/-- The symmetric part `symmPart A` of any real matrix `A` is `IsHermitian`. -/
theorem isHermitian_symmPart {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    (symmPart A).IsHermitian := by
  ext i j
  simp only [symmPart, Matrix.conjTranspose_apply, star_trivial, Matrix.smul_apply,
    Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
  ring

/-- For a real symmetric matrix `A`, `symmPart A = A`. -/
theorem symmPart_eq_self {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) :
    symmPart A = A := by
  rw [symmPart, hA.isSymm.eq, ← two_smul ℝ A, smul_smul]
  norm_num

/-- Totalized leading eigenvalue of `symmPart A`, avoiding dependent symmetry proofs on random
matrices. -/
noncomputable def topEigenvalue {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hd : 0 < d) : ℝ :=
  leadingEigenvalue (isHermitian_symmPart A) hd

/-- On symmetric matrices, `topEigenvalue A hd` agrees with `leadingEigenvalue hA hd`. -/
theorem topEigenvalue_eq_leadingEigenvalue {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (hd : 0 < d) :
    topEigenvalue A hd = leadingEigenvalue hA hd := by
  simp only [topEigenvalue, leadingEigenvalue, orderedEigenvalues, Matrix.IsHermitian.eigenvalues₀]
  exact congrFun (LinearMap.IsSymmetric.eigenvalues_congr
    (congrArg Matrix.toEuclideanLin (symmPart_eq_self hA))
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_symmPart A))
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA) finrank_euclideanSpace) _

/-- Effective rank `(tr A)^2 / tr(A^2)` of a real `d × d` matrix `A`. -/
noncomputable def effectiveRank {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  Matrix.effectiveRank A

/-- Definitional formula for `effectiveRank`. -/
theorem effectiveRank_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    effectiveRank A = A.trace ^ 2 / (A * A).trace :=
  rfl

/-- Every positive-semidefinite matrix with positive trace satisfies `1 ≤ effectiveRank A`. -/
theorem one_le_effectiveRank {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) (htr : 0 < A.trace) :
    1 ≤ effectiveRank A :=
  hA.one_le_effectiveRank htr

/-- Every positive-semidefinite `d × d` matrix satisfies `effectiveRank A ≤ d`. -/
theorem effectiveRank_le_dim {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) :
    effectiveRank A ≤ d := by
  refine hA.effectiveRank_le_rank.trans ?_
  exact_mod_cast (by simpa using A.rank_le_card_height : A.rank ≤ d)

private lemma trace_eq_sum_orderedEigenvalues {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) :
    A.trace = ∑ k : Fin d, orderedEigenvalues hA k := by
  rw [hA.trace_eq_sum_eigenvalues]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
  let φ : Fin d ≃ Fin d := (Fin.castOrderIso (Fintype.card_fin d).symm).toEquiv.trans e
  refine (Fintype.sum_equiv φ _ _ fun k ↦ ?_).symm
  dsimp [φ, orderedEigenvalues]
  rw [hA.eigenvalues_apply_equivOfCardEq]
  rfl

private lemma trace_sq_eq_sum_sq_orderedEigenvalues {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) :
    (A * A).trace = ∑ k : Fin d, orderedEigenvalues hA k ^ 2 := by
  have hspec := hA.spectral_theorem
  have hmul : A * A = Unitary.conjStarAlgAut ℝ (Matrix (Fin d) (Fin d) ℝ)
      hA.eigenvectorUnitary
      (Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) *
        Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)) := by
    rw [map_mul, ← hspec]
  rw [hmul, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self,
    Matrix.one_mul, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
  let φ : Fin d ≃ Fin d := (Fin.castOrderIso (Fintype.card_fin d).symm).toEquiv.trans e
  refine (Fintype.sum_equiv φ _ _ fun k ↦ ?_).symm
  dsimp [φ, orderedEigenvalues]
  rw [hA.eigenvalues_apply_equivOfCardEq, sq]
  rfl

private lemma sum_sq_sub_eq_dim_mul_sum_sq_sub_sq_sum {d : ℕ} (f : Fin d → ℝ) :
    ∑ i : Fin d, ∑ j : Fin d, (f i - f j) ^ 2 =
      2 * ((d : ℝ) * ∑ k : Fin d, f k ^ 2 - (∑ k : Fin d, f k) ^ 2) := by
  have h1 : ∀ i : Fin d, ∑ j : Fin d, (f i - f j) ^ 2 =
      (d : ℝ) * f i ^ 2 - 2 * (f i * ∑ j : Fin d, f j) + ∑ j : Fin d, f j ^ 2 := by
    intro i
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc, ← Finset.mul_sum]
  simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- A positive-semidefinite matrix with positive trace has `effectiveRank A = 1` if and only if
`A.rank = 1`. -/
theorem effectiveRank_eq_one_iff {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) (htr : 0 < A.trace) :
    effectiveRank A = 1 ↔ A.rank = 1 := by
  classical
  refine ⟨fun heff ↦ ?_, fun hrank ↦ ?_⟩
  · have hrank_ne : A.rank ≠ 0 := by
      intro hr0
      rw [hA.rank_eq_card_pos_eigenvalues, Finset.card_eq_zero] at hr0
      have hall0 : ∀ i : Fin d, hA.isHermitian.eigenvalues i = 0 := by
        intro i
        have hi : i ∉ Finset.univ.filter (fun j ↦ 0 < hA.isHermitian.eigenvalues j) := by
          rw [hr0]
          simp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
        exact le_antisymm hi (hA.eigenvalues_nonneg i)
      rw [hA.isHermitian.trace_eq_sum_eigenvalues] at htr
      simp [hall0] at htr
    have hAA_ne : (A * A).trace ≠ 0 := by
      intro h0
      rw [effectiveRank_def, h0, div_zero] at heff
      exact zero_ne_one heff
    have hsq_eq : A.trace ^ 2 = (A * A).trace := by
      rw [effectiveRank_def, div_eq_one_iff_eq hAA_ne] at heff
      exact heff
    let μ := hA.isHermitian.eigenvalues
    have htr_sum : A.trace = ∑ i : Fin d, μ i := hA.isHermitian.trace_eq_sum_eigenvalues
    have hAA_sum : (A * A).trace = ∑ i : Fin d, μ i ^ 2 := hA.trace_sq_eq_sum_sq_eigenvalues
    have hcross0 : ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, μ i * μ j = 0 := by
      have hexp : (∑ i : Fin d, μ i) ^ 2 =
          ∑ i : Fin d, μ i ^ 2 + ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, μ i * μ j := by
        rw [sq, Finset.sum_mul]
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.add_sum_erase Finset.univ (fun j ↦ μ i * μ j) (Finset.mem_univ i), sq]
      rw [htr_sum, hAA_sum] at hsq_eq
      linarith
    have hpair0 : ∀ i j : Fin d, i ≠ j → μ i * μ j = 0 := by
      intro i j hij
      have hi_zero : ∑ k ∈ Finset.univ.erase i, μ i * μ k = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
          Finset.sum_nonneg fun l _ ↦ mul_nonneg (hA.eigenvalues_nonneg k)
            (hA.eigenvalues_nonneg l)).mp hcross0 i (Finset.mem_univ i)
      exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
        mul_nonneg (hA.eigenvalues_nonneg i) (hA.eigenvalues_nonneg k)).mp hi_zero j
        (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
    have hrank_le : A.rank ≤ 1 := by
      rw [hA.rank_eq_card_pos_eigenvalues, Finset.card_le_one]
      intro i hi j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      by_contra hij
      have hmul := hpair0 i j hij
      linarith [mul_pos hi hj]
    omega
  · have hle : effectiveRank A ≤ 1 := by
      change Matrix.effectiveRank A ≤ 1
      simpa [hrank] using hA.effectiveRank_le_rank
    exact le_antisymm hle (hA.one_le_effectiveRank htr)

/-- A positive-semidefinite `d × d` matrix (`0 < d`) with positive trace has `effectiveRank A = d`
if and only if all of its eigenvalues are equal. -/
theorem effectiveRank_eq_dim_iff {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) (htr : 0 < A.trace) (hd : 0 < d) :
    effectiveRank A = d ↔
      ∀ i j, orderedEigenvalues hA.isHermitian i = orderedEigenvalues hA.isHermitian j := by
  let μ := orderedEigenvalues hA.isHermitian
  have htr_sum : A.trace = ∑ k : Fin d, μ k := trace_eq_sum_orderedEigenvalues hA.isHermitian
  have hAA_sum : (A * A).trace = ∑ k : Fin d, μ k ^ 2 :=
    trace_sq_eq_sum_sq_orderedEigenvalues hA.isHermitian
  refine ⟨fun heff i j ↦ ?_, fun hall ↦ ?_⟩
  · have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have hAA_ne : (A * A).trace ≠ 0 := by
      intro h0
      rw [effectiveRank_def, h0, div_zero] at heff
      exact hd_ne heff.symm
    have heq : (∑ k : Fin d, μ k) ^ 2 = (d : ℝ) * ∑ k : Fin d, μ k ^ 2 := by
      rw [effectiveRank_def, div_eq_iff hAA_ne, htr_sum, hAA_sum] at heff
      linarith
    have hsum0 : ∑ a : Fin d, ∑ b : Fin d, (μ a - μ b) ^ 2 = 0 := by
      rw [sum_sq_sub_eq_dim_mul_sum_sq_sub_sq_sum μ, heq, sub_self, mul_zero]
    have ha0 : ∑ b : Fin d, (μ i - μ b) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
        Finset.sum_nonneg fun b _ ↦ sq_nonneg (μ a - μ b)).mp hsum0 i (Finset.mem_univ i)
    have hab0 : (μ i - μ j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ sq_nonneg (μ i - μ b)).mp ha0 j
        (Finset.mem_univ j)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hab0)
  · let c := μ ⟨0, hd⟩
    have hμc : ∀ k : Fin d, μ k = c := fun k ↦ hall k ⟨0, hd⟩
    have htr_c : A.trace = (d : ℝ) * c := by
      rw [htr_sum]
      simp [hμc]
    have hAA_c : (A * A).trace = (d : ℝ) * c ^ 2 := by
      rw [hAA_sum]
      simp [hμc]
    have hc_ne : c ≠ 0 := by
      intro hc0
      rw [hc0, mul_zero] at htr_c
      linarith
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    rw [effectiveRank_def, htr_c, hAA_c]
    field_simp [hd_ne, hc_ne]

/-- Spectral weight observable `exp(-λ_1(A))` associated with a real symmetric matrix `A`. -/
noncomputable def spectralWeight {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (hd : 0 < d) : ℝ :=
  Real.exp (- leadingEigenvalue hA hd)

/-- Totalized spectral weight `exp(-topEigenvalue A hd)` for arbitrary real `d × d` matrices. -/
noncomputable def matrixSpectralWeight {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hd : 0 < d) : ℝ :=
  Real.exp (- topEigenvalue A hd)

/-- On symmetric matrices, `matrixSpectralWeight A hd` coincides with `spectralWeight hA hd`. -/
theorem matrixSpectralWeight_eq_spectralWeight {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (hd : 0 < d) :
    matrixSpectralWeight A hd = spectralWeight hA hd := by
  rw [matrixSpectralWeight, spectralWeight, topEigenvalue_eq_leadingEigenvalue hA hd]

/-- The spectral weight `spectralWeight hA hd` is strictly positive. -/
theorem spectralWeight_pos {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (hd : 0 < d) :
    0 < spectralWeight hA hd :=
  Real.exp_pos _

/-- For any positive-semidefinite matrix `A`, `spectralWeight hA.isHermitian hd ≤ 1`. -/
theorem spectralWeight_le_one_of_posSemidef {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) (hd : 0 < d) :
    spectralWeight hA.isHermitian hd ≤ 1 := by
  rw [spectralWeight, Real.exp_le_one_iff, neg_nonpos]
  exact orderedEigenvalues_nonneg hA ⟨0, hd⟩

end Definitions

/-! ### 2. Pathwise and Mean Quadratic Covariation -/

section StochasticModel

open scoped Matrix.Norms.L2Operator

/-- Unit direction vector of `y : EuclideanSpace ℝ (Fin d)`, defined as `‖y‖⁻¹ • y` when
`y ≠ 0` and defaulting to the first standard basis vector `e_0` when `y = 0`. -/
noncomputable def normalizedDir {d : ℕ} (hd : 0 < d) (y : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  @ite _ (y ≠ 0) (Classical.propDecidable _)
    ((‖y‖⁻¹) • y) (EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ))

/-- Evaluation of `normalizedDir` on a nonzero vector. -/
@[simp]
theorem normalizedDir_of_ne_zero {d : ℕ} (hd : 0 < d) {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ≠ 0) :
    normalizedDir hd y = (‖y‖⁻¹) • y := by
  rw [normalizedDir]
  split_ifs
  rfl

/-- Evaluation of `normalizedDir` on `0`. -/
@[simp]
theorem normalizedDir_zero {d : ℕ} (hd : 0 < d) :
    normalizedDir hd 0 = EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ) := by
  rw [normalizedDir]
  split_ifs with h
  · exact False.elim (h rfl)
  · rfl

/-- Every vector returned by `normalizedDir hd y` has unit Euclidean norm. -/
theorem norm_normalizedDir {d : ℕ} (hd : 0 < d) (y : EuclideanSpace ℝ (Fin d)) :
    ‖normalizedDir hd y‖ = 1 := by
  by_cases hy : y = 0
  · subst hy
    simp
  · rw [normalizedDir_of_ne_zero hd hy, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]

/-- Scaling the outer product of `normalizedDir hd y` by `‖y‖ ^ 2` recovers `vecMulVec y y`. -/
theorem sq_norm_smul_vecMulVec_normalizedDir {d : ℕ} (hd : 0 < d)
    (y : EuclideanSpace ℝ (Fin d)) :
    ‖y‖ ^ 2 • Matrix.vecMulVec (normalizedDir hd y).ofLp (normalizedDir hd y).ofLp =
      Matrix.vecMulVec y.ofLp y.ofLp := by
  by_cases hy : y = 0
  · subst hy
    ext i j
    simp [Matrix.vecMulVec_apply]
  · have hnorm : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
    ext i j
    rw [normalizedDir_of_ne_zero hd hy]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, PiLp.smul_apply]
    field_simp [hnorm]

/-- Pathwise integrated diffusion covariation matrix `∫ t in 0..T, σ t ω * (σ t ω)ᵀ`. -/
noncomputable def pathwiseDiffusionCov {Ω : Type*} {d : ℕ}
    (σ : ℝ → Ω → Matrix (Fin d) (Fin d) ℝ) (T : ℝ) (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ ∫ t in (0 : ℝ)..T, (σ t ω * (σ t ω)ᵀ) i j

/-- Pathwise cumulative jump covariation matrix `∑ k < M ω, ΔY ω k ⊗ ΔY ω k`. -/
noncomputable def pathwiseJumpCov {Ω : Type*} {d : ℕ}
    (M : Ω → ℕ) (ΔY : Ω → ℕ → EuclideanSpace ℝ (Fin d)) (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
  ∑ k ∈ Finset.range (M ω), Matrix.vecMulVec (ΔY ω k).ofLp (ΔY ω k).ofLp

/-- Pathwise total quadratic covariation
`pathwiseDiffusionCov σ T ω + pathwiseJumpCov M ΔY ω`. -/
noncomputable def pathwiseQuadCov {Ω : Type*} {d : ℕ}
    (σ : ℝ → Ω → Matrix (Fin d) (Fin d) ℝ) (M : Ω → ℕ)
    (ΔY : Ω → ℕ → EuclideanSpace ℝ (Fin d)) (T : ℝ) (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
  pathwiseDiffusionCov σ T ω + pathwiseJumpCov M ΔY ω

/-- For `0 ≤ T` and interval-integrable diffusion entries on `0..T`, `pathwiseDiffusionCov σ T ω`
is positive semidefinite. -/
theorem posSemidef_pathwiseDiffusionCov {Ω : Type*} {d : ℕ}
    {σ : ℝ → Ω → Matrix (Fin d) (Fin d) ℝ} {T : ℝ} {ω : Ω} (hT : 0 ≤ T)
    (hint : ∀ i j, IntervalIntegrable
      (fun t ↦ (σ t ω * (σ t ω)ᵀ) i j) MeasureTheory.volume 0 T) :
    (pathwiseDiffusionCov σ T ω).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, pathwiseDiffusionCov, Matrix.of_apply]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t _ ↦ ?_)
    simp [Matrix.mul_apply, mul_comm]
  · simp only [star_trivial, dotProduct, Matrix.mulVec, pathwiseDiffusionCov, Matrix.of_apply,
      Finset.mul_sum]
    have hmul : ∀ i j : Fin d,
        x i * ((∫ t in (0 : ℝ)..T, (σ t ω * (σ t ω)ᵀ) i j) * x j) =
          ∫ t in (0 : ℝ)..T, x i * ((σ t ω * (σ t ω)ᵀ) i j * x j) := by
      intro i j
      rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_const_mul]
    simp_rw [hmul]
    have hint2 : ∀ i j : Fin d, IntervalIntegrable
        (fun t ↦ x i * ((σ t ω * (σ t ω)ᵀ) i j * x j)) MeasureTheory.volume 0 T :=
      fun i j ↦ ((hint i j).mul_const (x j)).const_mul (x i)
    have hint1 : ∀ i : Fin d, IntervalIntegrable
        (fun t ↦ ∑ j : Fin d, x i * ((σ t ω * (σ t ω)ᵀ) i j * x j))
        MeasureTheory.volume 0 T := by
      intro i
      convert IntervalIntegrable.sum Finset.univ fun j _ ↦ hint2 i j
      simp
    have hrow : ∀ i : Fin d,
        (∑ j : Fin d, ∫ t in (0 : ℝ)..T, x i * ((σ t ω * (σ t ω)ᵀ) i j * x j)) =
          ∫ t in (0 : ℝ)..T, ∑ j : Fin d, x i * ((σ t ω * (σ t ω)ᵀ) i j * x j) :=
      fun i ↦ (intervalIntegral.integral_finsetSum fun j _ ↦ hint2 i j).symm
    simp_rw [hrow]
    rw [← intervalIntegral.integral_finsetSum fun i _ ↦ hint1 i]
    refine intervalIntegral.integral_nonneg hT fun t _ ↦ ?_
    have hsum_sq : ∑ i : Fin d, ∑ j : Fin d, x i * ((σ t ω * (σ t ω)ᵀ) i j * x j) =
        ∑ k : Fin d, (∑ i : Fin d, x i * σ t ω i k) ^ 2 := by
      calc ∑ i : Fin d, ∑ j : Fin d, x i * ((σ t ω * (σ t ω)ᵀ) i j * x j)
          = ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
              (x i * σ t ω i k) * (x j * σ t ω j k) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Matrix.transpose_apply]
            ring
        _ = ∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d,
              (x i * σ t ω i k) * (x j * σ t ω j k) := by
            have hswap : ∀ i : Fin d,
                (∑ j : Fin d, ∑ k : Fin d, (x i * σ t ω i k) * (x j * σ t ω j k)) =
                  ∑ k : Fin d, ∑ j : Fin d, (x i * σ t ω i k) * (x j * σ t ω j k) :=
              fun _ ↦ Finset.sum_comm
            simp_rw [hswap]
            exact Finset.sum_comm
        _ = ∑ k : Fin d, (∑ i : Fin d, x i * σ t ω i k) ^ 2 := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hsum_sq]
    exact Finset.sum_nonneg fun k _ ↦ sq_nonneg _

/-- Every pathwise jump covariation matrix `pathwiseJumpCov M ΔY ω` is positive semidefinite. -/
theorem posSemidef_pathwiseJumpCov {Ω : Type*} {d : ℕ}
    (M : Ω → ℕ) (ΔY : Ω → ℕ → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    (pathwiseJumpCov M ΔY ω).PosSemidef := by
  rw [pathwiseJumpCov]
  refine Finset.sum_induction _ (fun A : Matrix (Fin d) (Fin d) ℝ ↦ A.PosSemidef)
    (fun _ _ hA hB ↦ hA.add hB) Matrix.PosSemidef.zero fun k _ ↦ ?_
  simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (ΔY ω k).ofLp

/-- For `0 ≤ T` and interval-integrable diffusion entries on `0..T`, `pathwiseQuadCov σ M ΔY T ω`
is positive semidefinite. -/
theorem posSemidef_pathwiseQuadCov {Ω : Type*} {d : ℕ}
    {σ : ℝ → Ω → Matrix (Fin d) (Fin d) ℝ} (M : Ω → ℕ)
    (ΔY : Ω → ℕ → EuclideanSpace ℝ (Fin d)) {T : ℝ} {ω : Ω} (hT : 0 ≤ T)
    (hint : ∀ i j, IntervalIntegrable
      (fun t ↦ (σ t ω * (σ t ω)ᵀ) i j) MeasureTheory.volume 0 T) :
    (pathwiseQuadCov σ M ΔY T ω).PosSemidef :=
  (posSemidef_pathwiseDiffusionCov hT hint).add (posSemidef_pathwiseJumpCov M ΔY ω)

/-- Expresses `pathwiseJumpCov M ΔY ω` as a `jumpMatrix` with weights `‖ΔY ω k‖ ^ 2` and unit
directions `normalizedDir hd (ΔY ω k)`. -/
theorem pathwiseJumpCov_eq_jumpMatrix {Ω : Type*} {d : ℕ} (hd : 0 < d)
    (M : Ω → ℕ) (ΔY : Ω → ℕ → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    pathwiseJumpCov M ΔY ω =
      jumpMatrix (M ω) (fun k : Fin (M ω) ↦ ‖ΔY ω k‖ ^ 2)
        (fun k : Fin (M ω) ↦ normalizedDir hd (ΔY ω k)) := by
  rw [pathwiseJumpCov, jumpMatrix_def, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact (sq_norm_smul_vecMulVec_normalizedDir hd (ΔY ω k)).symm

/-- Mean quadratic covariation matrix `∫ ω, pathwiseQuadCov σ M ΔY T ω ∂P`. -/
noncomputable def meanQuadCov {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (σ : ℝ → Ω → Matrix (Fin d) (Fin d) ℝ) (M : Ω → ℕ)
    (ΔY : Ω → ℕ → EuclideanSpace ℝ (Fin d)) (T : ℝ)
    (P : MeasureTheory.Measure Ω) : Matrix (Fin d) (Fin d) ℝ :=
  ∫ ω, pathwiseQuadCov σ M ΔY T ω ∂P

/-- Decomposition of `meanQuadCov` into expected diffusion and expected jump covariation matrices
when both pathwise components are `P`-integrable. -/
theorem meanQuadCov_eq_add {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (σ : ℝ → Ω → Matrix (Fin d) (Fin d) ℝ) (M : Ω → ℕ)
    (ΔY : Ω → ℕ → EuclideanSpace ℝ (Fin d)) (T : ℝ) (P : MeasureTheory.Measure Ω)
    (hdiff : MeasureTheory.Integrable (fun ω ↦ pathwiseDiffusionCov σ T ω) P)
    (hjump : MeasureTheory.Integrable (fun ω ↦ pathwiseJumpCov M ΔY ω) P) :
    meanQuadCov σ M ΔY T P =
      (∫ ω, pathwiseDiffusionCov σ T ω ∂P) + (∫ ω, pathwiseJumpCov M ΔY ω ∂P) := by
  rw [meanQuadCov]
  simp_rw [pathwiseQuadCov]
  exact MeasureTheory.integral_add hdiff hjump

end StochasticModel

/-! ### 3. Preliminary Lemmas -/

section PreliminaryLemmas

/-- **Trace and Leading Eigenvalue (Lower Bound)**: for any positive-semidefinite matrix `J`,
`leadingEigenvalue hJ.isHermitian hd ≤ J.trace`. -/
theorem leadingEigenvalue_le_trace {d : ℕ} {J : Matrix (Fin d) (Fin d) ℝ}
    (hJ : J.PosSemidef) (hd : 0 < d) :
    leadingEigenvalue hJ.isHermitian hd ≤ J.trace := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  simpa [leadingEigenvalue, orderedEigenvalues] using hJ.eigenvalues₀_zero_le_trace

/-- **Trace and Leading Eigenvalue (Upper Bound)**: for any positive-semidefinite `d × d` matrix
`J`, `J.trace ≤ d * leadingEigenvalue hJ.isHermitian hd`. -/
theorem trace_le_dim_mul_leadingEigenvalue {d : ℕ} {J : Matrix (Fin d) (Fin d) ℝ}
    (hJ : J.PosSemidef) (hd : 0 < d) :
    J.trace ≤ d * leadingEigenvalue hJ.isHermitian hd := by
  rw [trace_eq_sum_orderedEigenvalues hJ.isHermitian]
  calc ∑ k : Fin d, orderedEigenvalues hJ.isHermitian k
      ≤ ∑ _k : Fin d, leadingEigenvalue hJ.isHermitian hd :=
        Finset.sum_le_sum fun k _ ↦ orderedEigenvalues_le_leadingEigenvalue hJ.isHermitian hd k
    _ = d * leadingEigenvalue hJ.isHermitian hd := by
        simp

/-- **Rank-1 Decomposition Trace**: when every jump vector `v k` has unit norm, the trace of
`jumpMatrix m θ v` equals `∑ k : Fin m, θ k`. -/
theorem trace_jumpMatrix {d : ℕ} {m : ℕ} (θ : Fin m → ℝ)
    {v : Fin m → EuclideanSpace ℝ (Fin d)} (hv : ∀ k, ‖v k‖ = 1) :
    (jumpMatrix m θ v).trace = ∑ k : Fin m, θ k := by
  rw [jumpMatrix_def, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.trace_smul, smul_eq_mul, Matrix.trace_vecMulVec]
  have hdot : dotProduct (v k).ofLp (v k).ofLp = 1 := by
    have hsq : ‖v k‖ ^ 2 = ∑ i : Fin d, ‖v k i‖ ^ 2 := EuclideanSpace.norm_sq_eq (v k)
    rw [hv k, one_pow] at hsq
    simpa [dotProduct, sq] using hsq.symm
  rw [hdot, mul_one]

section OperatorNormBounds

open scoped Matrix.Norms.L2Operator InnerProductSpace

/-- **Quadratic Form Bound**: for any real symmetric matrix `B` and unit vector `v`,
`|dotProduct v.ofLp (B *ᵥ v.ofLp)| ≤ ‖B‖`. -/
theorem abs_dotProduct_mulVec_le_opNorm {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.IsHermitian) {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) :
    |dotProduct v.ofLp (B *ᵥ v.ofLp)| ≤ ‖B‖ := by
  have hd : 0 < d := by
    by_contra h0
    have hle0 : d ≤ 0 := not_lt.mp h0
    have hv0 : v = 0 := by
      ext i
      exact False.elim (Nat.not_lt_zero i.1 (lt_of_lt_of_le i.isLt hle0))
    rw [hv0, norm_zero] at hv
    exact zero_ne_one hv
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hsand := hB.rayleigh_sandwich_toEuclideanLin v
  rw [hv, one_pow, mul_one, mul_one] at hsand
  have hinner : ⟪v, B.toEuclideanLin v⟫_ℝ = dotProduct v.ofLp (B *ᵥ v.ofLp) :=
    Matrix.inner_toEuclideanCLM B v v
  rw [hinner] at hsand
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
  have heig_le : ∀ k : Fin (Fintype.card (Fin d)), |hB.eigenvalues₀ k| ≤ ‖B‖ := by
    intro k
    rw [hB.l2_opNorm_eq_norm_eigenvalues, ← hB.eigenvalues_apply_equivOfCardEq k]
    exact norm_le_pi_norm hB.eigenvalues (e k)
  have hlo : -‖B‖ ≤ hB.eigenvalues₀
      ⟨Fintype.card (Fin d) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :=
    (abs_le.mp (heig_le _)).1
  have hhi : hB.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤ ‖B‖ :=
    (abs_le.mp (heig_le _)).2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- For any real symmetric matrix `B`, the squared Euclidean operator norm satisfies
`‖B‖ ^ 2 ≤ (B * B).trace`. -/
theorem opNorm_sq_le_trace_mul_self {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.IsHermitian) :
    ‖B‖ ^ 2 ≤ (B * B).trace := by
  have hspec := hB.spectral_theorem
  have hmul : B * B = Unitary.conjStarAlgAut ℝ (Matrix (Fin d) (Fin d) ℝ)
      hB.eigenvectorUnitary
      (Matrix.diagonal (RCLike.ofReal ∘ hB.eigenvalues) *
        Matrix.diagonal (RCLike.ofReal ∘ hB.eigenvalues)) := by
    rw [map_mul, ← hspec]
  have htr : (B * B).trace = ∑ j : Fin d, (hB.eigenvalues j) ^ 2 := by
    rw [hmul, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self,
      Matrix.one_mul, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    simp [sq]
  rw [hB.l2_opNorm_eq_norm_eigenvalues, htr]
  have hsum_nn : 0 ≤ ∑ j : Fin d, (hB.eigenvalues j) ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hle : ‖hB.eigenvalues‖ ≤ Real.sqrt (∑ j : Fin d, (hB.eigenvalues j) ^ 2) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i ↦ ?_
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs (hB.eigenvalues i)]
    exact Real.sqrt_le_sqrt
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg (hB.eigenvalues j)) (Finset.mem_univ i))
  calc ‖hB.eigenvalues‖ ^ 2
      ≤ (Real.sqrt (∑ j : Fin d, (hB.eigenvalues j) ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = ∑ j : Fin d, (hB.eigenvalues j) ^ 2 := Real.sq_sqrt hsum_nn

end OperatorNormBounds

/-- **Weyl's Inequality (Lower Bound)**: for symmetric `d × d` matrices `A` and `E` (`0 < d`),
`orderedEigenvalues hA k + orderedEigenvalues hE ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ ≤
orderedEigenvalues (hA.add hE) k`. -/
theorem weyl_eigenvalues_le_add {d : ℕ} {A E : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (hE : E.IsHermitian) (hd : 0 < d) (k : Fin d) :
    orderedEigenvalues hA k + orderedEigenvalues hE ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ ≤
      orderedEigenvalues (hA.add hE) k := by
  have hk : (k.cast (Fintype.card_fin d).symm : ℕ) + Fintype.card (Fin d) ≤
      (k.cast (Fintype.card_fin d).symm : ℕ) +
        ((⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ : Fin d).cast (Fintype.card_fin d).symm : ℕ) + 1 := by
    simp only [Fin.val_cast, Fintype.card_fin]
    omega
  exact hA.le_eigenvalues₀_add hE hk

/-- **Weyl's Inequality (Upper Bound)**: for symmetric `d × d` matrices `A` and `E` (`0 < d`),
`orderedEigenvalues (hA.add hE) k ≤ orderedEigenvalues hA k + leadingEigenvalue hE hd`. -/
theorem weyl_add_le_eigenvalues {d : ℕ} {A E : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (hE : E.IsHermitian) (hd : 0 < d) (k : Fin d) :
    orderedEigenvalues (hA.add hE) k ≤
      orderedEigenvalues hA k + leadingEigenvalue hE hd := by
  have hk : (k.cast (Fintype.card_fin d).symm : ℕ) +
      ((⟨0, hd⟩ : Fin d).cast (Fintype.card_fin d).symm : ℕ) ≤
      (k.cast (Fintype.card_fin d).symm : ℕ) := by
    simp
  exact hA.eigenvalues₀_add_le hE hk

/-- **Weyl's Inequality (Positive-Semidefinite Perturbation)**: when `E` is positive semidefinite,
`orderedEigenvalues hA k ≤ orderedEigenvalues (hA.add hE.isHermitian) k ≤
orderedEigenvalues hA k + leadingEigenvalue hE.isHermitian hd`. -/
theorem weyl_eigenvalues_of_posSemidef {d : ℕ} {A E : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (hE : E.PosSemidef) (hd : 0 < d) (k : Fin d) :
    orderedEigenvalues hA k ≤ orderedEigenvalues (hA.add hE.isHermitian) k ∧
      orderedEigenvalues (hA.add hE.isHermitian) k ≤
        orderedEigenvalues hA k + leadingEigenvalue hE.isHermitian hd := by
  have hlo := weyl_eigenvalues_le_add hA hE.isHermitian hd k
  have hnn := orderedEigenvalues_nonneg hE ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩
  exact ⟨by linarith, weyl_add_le_eigenvalues hA hE.isHermitian hd k⟩

end PreliminaryLemmas

end Papers.arxiv_2606_25810
