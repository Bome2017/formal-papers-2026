module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lawrence Fulton, Christopher Fulton, Arvind
   Sharma, Aleksandar Tomic, "Retrospective Orthogonal Design: Response-Surface Reconstruction
   from Observational Data", arXiv:2607.26219 (v1), https://arxiv.org/abs/2607.26219v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2607_26219.Defs
public import Papers.arxiv_2607_26219.ErrorAndCalibration
public import Papers.arxiv_2607_26219.FreudenthalInterpolation
public import Papers.arxiv_2607_26219.OrthogonalityAndInvariance
public import Papers.arxiv_2607_26219.ScaleAndCompletion
public import Papers.arxiv_2607_26219.SimulationAndEnvelope

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Mincer Earnings Application, Semantic Effect Shares, and End-to-End Witness

Formalizes Section 5 (`\label{sec-mincer}`, Figure 3 `\label{fig-mincer}`, Tables 6–7
`\label{tbl-mincer-coefficients}`) of Fulton et al.
(`arXiv:2607.26219v1`) under standard Lean axioms: Mincer surface & peak-experience calculus
(`mincerSurface`, `mincerPeakExperience`, `HasDerivAt`/`deriv`), `mincerColumnwiseCompletion` &
five-family SS shares under `IsLinearTrendFirst` (`mincerEffectFamilyShare_linearTrendFirst`),
`reconCellMatrix_univ_eq_one`, and `rod_joint_intended_domain_nonvacuity` (9-obs witness with
`(1, 1) ↦ 3` completion, `IsUnit rodWitnessC.det ∧ rodWitnessC ≠ 1`, five positive shares, and
correlated Loewner feasibility on `simCorrMatrix 3 (2 / 5)`).

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix MatrixOrder
open MeasureTheory ProbabilityTheory Statistics

namespace Papers.arxiv_2607_26219

/-! ### Part 1: Mincer Earnings Surface, Calculus Derivatives, and Peak Experience -/

section MincerSurface

/-- Potential labor-market experience $\max(\mathrm{age} - \mathrm{schooling} - 6, 0)$. -/
def potentialExperience (age schooling : ℝ) : ℝ := max (age - schooling - 6) 0
theorem potentialExperience_def (age schooling : ℝ) :
    potentialExperience age schooling = max (age - schooling - 6) 0 := by rfl
@[simp] theorem potentialExperience_nonneg (age schooling : ℝ) :
    0 ≤ potentialExperience age schooling := le_max_right _ _

/-- Mincer surface $m_{\mathrm{Mincer}}(s, x) = \beta_0 + \beta_1 s + \beta_2 x + \beta_3 x^2$. -/
def mincerSurface (β₀ β₁ β₂ β₃ schooling exp : ℝ) : ℝ :=
  β₀ + β₁ * schooling + β₂ * exp + β₃ * exp ^ 2
theorem mincerSurface_def (β₀ β₁ β₂ β₃ schooling exp : ℝ) :
    mincerSurface β₀ β₁ β₂ β₃ schooling exp =
      β₀ + β₁ * schooling + β₂ * exp + β₃ * exp ^ 2 := by rfl

/-- Linear schooling increment $m(s + \Delta s, x) - m(s, x) = \beta_1 \Delta s$. -/
theorem mincerSurface_schooling_increment (β₀ β₁ β₂ β₃ s Δs x : ℝ) :
    mincerSurface β₀ β₁ β₂ β₃ (s + Δs) x - mincerSurface β₀ β₁ β₂ β₃ s x = β₁ * Δs := by
  simp only [mincerSurface_def]; ring

/-- Stationary / peak experience $x^* = -\beta_2 / (2\beta_3)$. -/
noncomputable def mincerPeakExperience (β₂ β₃ : ℝ) : ℝ := -β₂ / (2 * β₃)
theorem mincerPeakExperience_def (β₂ β₃ : ℝ) :
    mincerPeakExperience β₂ β₃ = -β₂ / (2 * β₃) := by rfl

/-- Completing the square: $m(s, x) = m(s, x^*) + \beta_3 (x - x^*)^2$ for $\beta_3 \ne 0$. -/
theorem mincerSurface_eq_peak_add (β₀ β₁ β₂ : ℝ) {β₃ : ℝ} (hβ₃ : β₃ ≠ 0) (s x : ℝ) :
    mincerSurface β₀ β₁ β₂ β₃ s x = mincerSurface β₀ β₁ β₂ β₃ s
      (mincerPeakExperience β₂ β₃) + β₃ * (x - mincerPeakExperience β₂ β₃) ^ 2 := by
  simp only [mincerSurface_def, mincerPeakExperience_def]
  field_simp [mul_ne_zero two_ne_zero hβ₃]; ring

/-- Under concavity ($\beta_3 < 0$), $m(s, x) \le m(s, x^*)$ for all $s, x$. -/
theorem mincerSurface_le_at_peak (β₀ β₁ β₂ : ℝ) {β₃ : ℝ} (hβ₃ : β₃ < 0) (s x : ℝ) :
    mincerSurface β₀ β₁ β₂ β₃ s x ≤
      mincerSurface β₀ β₁ β₂ β₃ s (mincerPeakExperience β₂ β₃) := by
  rw [mincerSurface_eq_peak_add β₀ β₁ β₂ hβ₃.ne s x]
  linarith [mul_nonpos_of_nonpos_of_nonneg hβ₃.le (sq_nonneg (x - mincerPeakExperience β₂ β₃))]

/-- Under concavity ($\beta_3 < 0$), $x^*$ is the strict unique global maximizer over exp. -/
theorem mincerSurface_lt_at_peak (β₀ β₁ β₂ : ℝ) {β₃ : ℝ} (hβ₃ : β₃ < 0) (s : ℝ)
    {x : ℝ} (hx : x ≠ mincerPeakExperience β₂ β₃) : mincerSurface β₀ β₁ β₂ β₃ s x <
      mincerSurface β₀ β₁ β₂ β₃ s (mincerPeakExperience β₂ β₃) := by
  rw [mincerSurface_eq_peak_add β₀ β₁ β₂ hβ₃.ne s x]
  linarith [mul_neg_of_neg_of_pos hβ₃ (sq_pos_of_ne_zero (sub_ne_zero.mpr hx))]

/-- Partial derivative w.r.t. experience: $\partial_x m(s, x) = \beta_2 + 2 \beta_3 x$. -/
theorem mincerSurface_hasDerivAt_exp (β₀ β₁ β₂ β₃ s x : ℝ) :
    HasDerivAt (fun x' ↦ mincerSurface β₀ β₁ β₂ β₃ s x') (β₂ + 2 * β₃ * x) x := by
  simp only [mincerSurface_def]
  exact (((hasDerivAt_const x (β₀ + β₁ * s)).add ((hasDerivAt_id x).const_mul β₂)).add
    ((hasDerivAt_pow 2 x).const_mul β₃)).congr_deriv (by norm_num; ring)

/-- Stationarity at Mincer peak experience $x^* = -\beta_2 / (2\beta_3)$ when $\beta_3 \ne 0$. -/
theorem mincerSurface_deriv_eq_zero_at_peak (β₀ β₁ β₂ : ℝ) {β₃ : ℝ} (hβ₃ : β₃ ≠ 0) (s : ℝ) :
    HasDerivAt (fun x' ↦ mincerSurface β₀ β₁ β₂ β₃ s x') 0 (mincerPeakExperience β₂ β₃) ∧
      deriv (fun x' ↦ mincerSurface β₀ β₁ β₂ β₃ s x') (mincerPeakExperience β₂ β₃) = 0 := by
  have hd := (show β₂ + 2 * β₃ * mincerPeakExperience β₂ β₃ = 0 by
    rw [mincerPeakExperience_def]; field_simp [mul_ne_zero two_ne_zero hβ₃]; ring) ▸
    mincerSurface_hasDerivAt_exp β₀ β₁ β₂ β₃ s (mincerPeakExperience β₂ β₃)
  exact ⟨hd, hd.deriv⟩

/-- Partial derivative with respect to schooling: $\partial_s m(s, x) = \beta_1$. -/
theorem mincerSurface_hasDerivAt_schooling (β₀ β₁ β₂ β₃ s x : ℝ) :
    HasDerivAt (fun s' ↦ mincerSurface β₀ β₁ β₂ β₃ s' x) β₁ s := by
  rw [show (fun s' ↦ mincerSurface β₀ β₁ β₂ β₃ s' x) = fun s' ↦ β₀ + β₁ * s' +
    (β₂ * x + β₃ * x ^ 2) by ext s'; simp only [mincerSurface_def]; ring]
  exact (((hasDerivAt_const s β₀).add ((hasDerivAt_id' s).const_mul β₁)).add
    (hasDerivAt_const s (β₂ * x + β₃ * x ^ 2))).congr_deriv (by simp)

/-- Exact counts for the $L^* = 19$ Mincer grid ($361$ cells, $360$ contrasts, $209$ empty). -/
theorem mincer_grid_support_counts :
    Fintype.card (LatticeCell 2 19) = 361 ∧ Fintype.card (NonInterceptContrast 2 19) = 360 ∧
    19 - 8 = 11 ∧ 11 * 19 = 209 ∧ 8 * 19 = 152 ∧ 152 + 209 = 361 :=
  ⟨by rw [card_latticeCell]; decide, by rw [card_nonInterceptContrast]; decide,
    by decide, by decide, by decide, by decide⟩

end MincerSurface

/-! ### Part 2: Columnwise Linear Completion and Semantic Five-Family Mincer SS Shares -/

section MincerCompletionAndShares

/-- Specialization of `columnwiseLinearCompletion` to the 2D Mincer lattice with weighted cell
means `weightedCellMean`. -/
noncomputable def mincerColumnwiseCompletion {m L : ℕ} (cell : Fin m → LatticeCell 2 L)
    (s y : Fin m → ℝ) : LatticeCell 2 L → ℝ := columnwiseLinearCompletion L (occupiedCells cell)
  (fun g ↦ weightedCellMean (Finset.univ.filter fun i ↦ cell i = g) s y)
theorem mincerColumnwiseCompletion_def {m L : ℕ} (cell : Fin m → LatticeCell 2 L)
    (s y : Fin m → ℝ) : mincerColumnwiseCompletion cell s y = columnwiseLinearCompletion L
      (occupiedCells cell) (fun g ↦ weightedCellMean (Finset.univ.filter fun i ↦ cell i = g) s y)
    := by rfl

/-- `mincerColumnwiseCompletion` preserves weighted cell means on occupied cells. -/
theorem mincerColumnwiseCompletion_of_mem {m L : ℕ} (cell : Fin m → LatticeCell 2 L)
    (s y : Fin m → ℝ) {g : LatticeCell 2 L} (hg : g ∈ occupiedCells cell) :
    mincerColumnwiseCompletion cell s y g =
      weightedCellMean (Finset.univ.filter fun i ↦ cell i = g) s y :=
  columnwiseLinearCompletion_of_mem L (occupiedCells cell) _ hg

/-- Linear schooling-column interpolation of `mincerColumnwiseCompletion` on empty cells. -/
theorem mincerColumnwiseCompletion_eq_bracketed {m L : ℕ} (cell : Fin m → LatticeCell 2 L)
    (s y : Fin m → ℝ) {g : LatticeCell 2 L} (hg : g ∉ occupiedCells cell)
    (hL : ((occCols (occupiedCells cell) (g 1)).filter (· ≤ g 0)).Nonempty)
    (hR : ((occCols (occupiedCells cell) (g 1)).filter (g 0 ≤ ·)).Nonempty) :
    let i₁ := ((occCols (occupiedCells cell) (g 1)).filter (· ≤ g 0)).max' hL
    let i₂ := ((occCols (occupiedCells cell) (g 1)).filter (g 0 ≤ ·)).min' hR
    let t := ((g 0 : ℝ) - (i₁ : ℝ)) / ((i₂ : ℝ) - (i₁ : ℝ))
    let yObs := fun c ↦ weightedCellMean (Finset.univ.filter fun i ↦ cell i = c) s y
    mincerColumnwiseCompletion cell s y g =
      (1 - t) * yObs (cell2D i₁ (g 1)) + t * yObs (cell2D i₂ (g 1)) :=
  columnwiseLinearCompletion_eq_bracketed (occupiedCells cell) _ hg hL hR

/-- Matrix form of `mincerColumnwiseCompletion`. -/
theorem mincerColumnwiseCompletion_eq_mulVec {m L : ℕ} (cell : Fin m → LatticeCell 2 L)
    (s y : Fin m → ℝ) : mincerColumnwiseCompletion cell s y =
      (columnwiseLinearCompletionMatrix L (occupiedCells cell) *
        cellMeanMatrix cell s).mulVec y := by
  rw [mincerColumnwiseCompletion_def, columnwiseLinearCompletion_eq_mulVec,
    ← Matrix.mulVec_mulVec]; congr 1; ext g; exact (cellMeanMatrix_mulVec cell s y g).symm

/-- The five Mincer effect-family blocks are pairwise disjoint. -/
theorem pairwiseDisjoint_mincerEffectFamilyBlocks {L : ℕ}
    (S : Finset (NonInterceptContrast 2 L)) :
    ((Finset.univ : Finset MincerEffectFamily) : Set MincerEffectFamily).PairwiseDisjoint
      (mincerEffectFamilyBlocks S) := fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun m h₁ h₂ ↦ by
  rw [mem_mincerEffectFamilyBlocks] at h₁ h₂; exact hne (h₁.2.symm.trans h₂.2)

/-- The five Mincer effect-family blocks exhaustively partition any retained specification $S$. -/
theorem biUnion_mincerEffectFamilyBlocks {L : ℕ} (S : Finset (NonInterceptContrast 2 L)) :
    (Finset.univ : Finset MincerEffectFamily).biUnion (mincerEffectFamilyBlocks S) = S := by
  ext m; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_mincerEffectFamilyBlocks]
  exact ⟨fun ⟨_, hm, _⟩ ↦ hm, fun hm ↦ ⟨classifyMincerContrast m, hm, rfl⟩⟩

/-- Within-model unique sum-of-squares share $\mathrm{Share}_f = SS_{J_f} / SS(S)$. -/
noncomputable def rodEffectFamilyShare {k L : ℕ} {F : Type*}
    (B : OrthonormalContrastBasis1D L) (nStar : ℝ) (S : Finset (NonInterceptContrast k L))
    (J : F → Finset (NonInterceptContrast k L)) (y : LatticeCell k L → ℝ) (f : F) : ℝ :=
  rodBlockSS B nStar (J f) y / rodModelSS B nStar S y
theorem rodEffectFamilyShare_def {k L : ℕ} {F : Type*}
    (B : OrthonormalContrastBasis1D L) (nStar : ℝ) (S : Finset (NonInterceptContrast k L))
    (J : F → Finset (NonInterceptContrast k L)) (y : LatticeCell k L → ℝ) (f : F) :
    rodEffectFamilyShare B nStar S J y f =
      rodBlockSS B nStar (J f) y / rodModelSS B nStar S y := by rfl

/-- Every ROD effect-family SS share is nonnegative ($L \ge 1, n^* > 0$). -/
theorem rodEffectFamilyShare_nonneg {k L : ℕ} {F : Type*}
    (B : OrthonormalContrastBasis1D L) {nStar : ℝ} (hL : 1 ≤ L) (hn : 0 < nStar)
    (S : Finset (NonInterceptContrast k L)) (J : F → Finset (NonInterceptContrast k L))
    (y : LatticeCell k L → ℝ) (f : F) : 0 ≤ rodEffectFamilyShare B nStar S J y f :=
  div_nonneg (rodBlockSS_nonneg B hL hn (J f) y) (rodModelSS_nonneg B hL hn S y)

/-- Incremental and Type III SS shares equal the unique unadjusted share $\mathrm{Share}_f$. -/
theorem rodEffectFamilyShare_order_invariant {k L : ℕ} {F : Type*}
    (B : OrthonormalContrastBasis1D L) {nStar : ℝ} (hL : 1 ≤ L) (hn : 0 < nStar)
    (S : Finset (NonInterceptContrast k L)) (J : F → Finset (NonInterceptContrast k L))
    (y : LatticeCell k L → ℝ) (f : F) {A : Finset (NonInterceptContrast k L)}
    (hdisj : Disjoint (J f) A) :
    rodIncrementalSS B nStar (J f) A y / rodModelSS B nStar S y =
      rodEffectFamilyShare B nStar S J y f ∧ rodTypeIIISS B nStar (J f) S y /
        rodModelSS B nStar S y = rodEffectFamilyShare B nStar S J y f := by
  rw [rodEffectFamilyShare_def, rodIncrementalSS_eq_rodBlockSS B nStar hL hn.ne' hdisj y,
    rodTypeIIISS_eq_rodBlockSS B hL hn.ne' (J f) S y]; exact ⟨rfl, rfl⟩

/-- Exhaustive SS shares sum to $1$ for any pairwise-disjoint partition $\{J_f\}$ of $S$. -/
theorem sum_rodEffectFamilyShare_eq_one {k L : ℕ} {F : Type*} [Fintype F]
    (B : OrthonormalContrastBasis1D L) {nStar : ℝ} (hL : 1 ≤ L) (hn : 0 < nStar)
    (S : Finset (NonInterceptContrast k L)) (J : F → Finset (NonInterceptContrast k L))
    (hpart : Finset.univ.biUnion J = S)
    (hdisj : ((Finset.univ : Finset F) : Set F).PairwiseDisjoint J) (y : LatticeCell k L → ℝ)
    (hSS : 0 < rodModelSS B nStar S y) : ∑ f : F, rodEffectFamilyShare B nStar S J y f = 1 := by
  simp only [rodEffectFamilyShare_def, ← Finset.sum_div]
  rw [sum_rodBlockSS_biUnion B nStar hL hn.ne' Finset.univ J hdisj y, hpart, div_self hSS.ne']

/-- Each effect-family SS share in a partition of $S$ is at most $1$ when $SS(S) > 0$. -/
theorem rodEffectFamilyShare_le_one {k L : ℕ} {F : Type*} [Fintype F]
    (B : OrthonormalContrastBasis1D L) {nStar : ℝ} (hL : 1 ≤ L) (hn : 0 < nStar)
    (S : Finset (NonInterceptContrast k L)) (J : F → Finset (NonInterceptContrast k L))
    (hpart : Finset.univ.biUnion J = S)
    (hdisj : ((Finset.univ : Finset F) : Set F).PairwiseDisjoint J) (y : LatticeCell k L → ℝ)
    (hSS : 0 < rodModelSS B nStar S y) (f : F) : rodEffectFamilyShare B nStar S J y f ≤ 1 :=
  (sum_rodEffectFamilyShare_eq_one B hL hn S J hpart hdisj y hSS) ▸ Finset.single_le_sum
    (fun f' _ ↦ rodEffectFamilyShare_nonneg B hL hn S J y f') (Finset.mem_univ f)

/-- Five-family Mincer SS shares sum to $1$ whenever $SS(S) > 0$. -/
theorem sum_mincerEffectFamilyShare_eq_one {L : ℕ}
    (B : OrthonormalContrastBasis1D L) {nStar : ℝ} (hL : 1 ≤ L) (hn : 0 < nStar)
    (S : Finset (NonInterceptContrast 2 L)) (y : LatticeCell 2 L → ℝ)
    (hSS : 0 < rodModelSS B nStar S y) : ∑ f : MincerEffectFamily,
      rodEffectFamilyShare B nStar S (mincerEffectFamilyBlocks S) y f = 1 :=
  sum_rodEffectFamilyShare_eq_one B hL hn S (mincerEffectFamilyBlocks S)
    (biUnion_mincerEffectFamilyBlocks S) (pairwiseDisjoint_mincerEffectFamilyBlocks S) y hSS

private theorem classifyMincerContrast_iff {L : ℕ} (m : NonInterceptContrast 2 L) :
    (classifyMincerContrast m = .schoolingLinear ↔ (m.val 0).val = 1 ∧ (m.val 1).val = 0) ∧
    (classifyMincerContrast m = .experienceLinear ↔ (m.val 0).val = 0 ∧ (m.val 1).val = 1) ∧
    (classifyMincerContrast m = .schoolingNonlinear ↔ 2 ≤ (m.val 0).val ∧ (m.val 1).val = 0) ∧
    (classifyMincerContrast m = .experienceNonlinear ↔ (m.val 0).val = 0 ∧ 2 ≤ (m.val 1).val) ∧
    (classifyMincerContrast m = .schoolingExperienceInteraction ↔
      1 ≤ (m.val 0).val ∧ 1 ≤ (m.val 1).val) := by
  have : (m.val 0).val ≠ 0 ∨ (m.val 1).val ≠ 0 := by
    rcases m.2 with ⟨j, hj⟩; fin_cases j <;> simp_all
  rw [classifyMincerContrast_def]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> split_ifs <;> simp_all <;> omega

private theorem factorEffectBlock_zero_eq {L : ℕ} (S : Finset (NonInterceptContrast 2 L)) :
    factorEffectBlock S ({0} : Finset (Fin 2)) = mincerEffectFamilyBlocks S .schoolingLinear ∪
      mincerEffectFamilyBlocks S .schoolingNonlinear := by
  ext m; simp only [mem_factorEffectBlock, Finset.mem_union, mem_mincerEffectFamilyBlocks,
    Finset.ext_iff, mem_activeFactors, Finset.mem_singleton, classifyMincerContrast_iff m]
  exact ⟨fun ⟨hm, h⟩ ↦ by
    have h1 : (m.val 1).val = 0 := by_contra fun e ↦ absurd ((h 1).mp e) (by decide)
    have := (h 0).mpr rfl; by_cases e : (m.val 0).val = 1 <;>
      [exact Or.inl ⟨hm, e, h1⟩; exact Or.inr ⟨hm, by omega, h1⟩],
    fun h ↦ by rcases h with ⟨hm, _, h1⟩ | ⟨hm, _, h1⟩ <;>
      exact ⟨hm, fun j ↦ by fin_cases j <;> simp [h1, show (m.val 0).val ≠ 0 by omega]⟩⟩

private theorem factorEffectBlock_one_eq {L : ℕ} (S : Finset (NonInterceptContrast 2 L)) :
    factorEffectBlock S ({1} : Finset (Fin 2)) = mincerEffectFamilyBlocks S .experienceLinear ∪
      mincerEffectFamilyBlocks S .experienceNonlinear := by
  ext m; simp only [mem_factorEffectBlock, Finset.mem_union, mem_mincerEffectFamilyBlocks,
    Finset.ext_iff, mem_activeFactors, Finset.mem_singleton, classifyMincerContrast_iff m]
  exact ⟨fun ⟨hm, h⟩ ↦ by
    have h0 : (m.val 0).val = 0 := by_contra fun e ↦ absurd ((h 0).mp e) (by decide)
    have := (h 1).mpr rfl; by_cases e : (m.val 1).val = 1 <;>
      [exact Or.inl ⟨hm, h0, e⟩; exact Or.inr ⟨hm, h0, by omega⟩],
    fun h ↦ by rcases h with ⟨hm, h0, _⟩ | ⟨hm, h0, _⟩ <;>
      exact ⟨hm, fun j ↦ by fin_cases j <;> simp [h0, show (m.val 1).val ≠ 0 by omega]⟩⟩

private theorem factorEffectBlock_zero_one_eq {L : ℕ} (S : Finset (NonInterceptContrast 2 L)) :
    factorEffectBlock S ({0, 1} : Finset (Fin 2)) =
      mincerEffectFamilyBlocks S .schoolingExperienceInteraction := by
  ext m; simp only [mem_factorEffectBlock, mem_mincerEffectFamilyBlocks, Finset.ext_iff,
    mem_activeFactors, Finset.mem_insert, Finset.mem_singleton, classifyMincerContrast_iff m]
  exact ⟨fun ⟨hm, h⟩ ↦ ⟨hm, Nat.pos_of_ne_zero ((h 0).mpr (Or.inl rfl)),
      Nat.pos_of_ne_zero ((h 1).mpr (Or.inr rfl))⟩,
    fun ⟨hm, h0, h1⟩ ↦ ⟨hm, fun j ↦ by fin_cases j <;>
      simp [show (m.val 0).val ≠ 0 by omega, show (m.val 1).val ≠ 0 by omega]⟩⟩

private theorem factor1D_orthog_centered {L : ℕ} (hL : 2 ≤ L) (B : OrthonormalContrastBasis1D L)
    (hlin : IsLinearTrendFirst hL B) {a : Fin L} (ha : 2 ≤ a.val) :
    ∑ ℓ : Fin L, B.factor1D a ℓ * ((ℓ : ℝ) - ((L : ℝ) - 1) / 2) = 0 := by
  rcases (isLinearTrendFirst_iff hL B).mp hlin with ⟨c, hc_pos, hc_eq⟩
  have hne : a ≠ ⟨1, by omega⟩ := fun h ↦ by have := congrArg Fin.val h; simp at this; omega
  have horth := B.sum_factor1D_mul_factor1D a ⟨1, by omega⟩; simp only [hne, ↓reduceIte] at horth
  have hmul : c * ∑ ℓ : Fin L, B.factor1D a ℓ * ((ℓ : ℝ) - ((L : ℝ) - 1) / 2) = 0 := by
    rw [Finset.mul_sum]; simpa only [← horth, B.factor1D_of_val_ne_zero (a := ⟨1, by omega⟩)
      (by simp), hc_eq] using Finset.sum_congr rfl fun _ _ ↦ by ring
  exact (mul_eq_zero.mp hmul).resolve_left hc_pos.ne'

private theorem rodBlockSS_pair {L : ℕ} (B : OrthonormalContrastBasis1D L) {nStar : ℝ}
    (hL : 1 ≤ L) (hn : nStar ≠ 0) (S : Finset (NonInterceptContrast 2 L))
    {f₁ f₂ : MincerEffectFamily} (hf : f₁ ≠ f₂) (y : LatticeCell 2 L → ℝ) :
    rodModelSS B nStar (mincerEffectFamilyBlocks S f₁ ∪ mincerEffectFamilyBlocks S f₂) y =
      rodBlockSS B nStar (mincerEffectFamilyBlocks S f₁) y +
        rodBlockSS B nStar (mincerEffectFamilyBlocks S f₂) y := by
  have hbi := sum_rodBlockSS_biUnion B nStar hL hn {f₁, f₂} (mincerEffectFamilyBlocks S)
    (fun a _ b _ hab ↦ pairwiseDisjoint_mincerEffectFamilyBlocks S
      (Finset.mem_univ a) (Finset.mem_univ b) hab) y
  rw [Finset.sum_pair hf, Finset.biUnion_insert, Finset.singleton_biUnion] at hbi
  exact hbi.symm

/-- Semantic linear-vs-nonlinear characterization of the five-family Mincer SS shares under
`IsLinearTrendFirst`: positive linear trend proportionality for `(1, 0)` and `(0, 1)`, centered
orthogonality for nonlinear blocks, interaction block indices, exhaustive sum `1`, all $5! = 120$
Type I permutations, Type III marginal shares, and Type II factor aggregation. -/
theorem mincerEffectFamilyShare_linearTrendFirst {L : ℕ} (hL : 2 ≤ L)
    (B : OrthonormalContrastBasis1D L) (hlin : IsLinearTrendFirst hL B)
    {nStar : ℝ} (hn : 0 < nStar) (S : Finset (NonInterceptContrast 2 L))
    (y : LatticeCell 2 L → ℝ) (hSS : 0 < rodModelSS B nStar S y) :
    (∀ m ∈ mincerEffectFamilyBlocks S .schoolingLinear, m.val 0 = ⟨1, hL⟩ ∧
      m.val 1 = ⟨0, by omega⟩ ∧ ∃ c : ℝ, 0 < c ∧
        ∀ ℓ : Fin L, B.factor1D (m.val 0) ℓ = c * ((ℓ : ℝ) - ((L : ℝ) - 1) / 2)) ∧
    (∀ m ∈ mincerEffectFamilyBlocks S .experienceLinear, m.val 0 = ⟨0, by omega⟩ ∧
      m.val 1 = ⟨1, hL⟩ ∧ ∃ c : ℝ, 0 < c ∧
        ∀ ℓ : Fin L, B.factor1D (m.val 1) ℓ = c * ((ℓ : ℝ) - ((L : ℝ) - 1) / 2)) ∧
    (∀ m ∈ mincerEffectFamilyBlocks S .schoolingNonlinear, 2 ≤ (m.val 0).val ∧ (m.val 1).val = 0
      ∧ ∑ ℓ : Fin L, B.factor1D (m.val 0) ℓ * ((ℓ : ℝ) - ((L : ℝ) - 1) / 2) = 0) ∧
    (∀ m ∈ mincerEffectFamilyBlocks S .experienceNonlinear, (m.val 0).val = 0 ∧ 2 ≤ (m.val 1).val
      ∧ ∑ ℓ : Fin L, B.factor1D (m.val 1) ℓ * ((ℓ : ℝ) - ((L : ℝ) - 1) / 2) = 0) ∧
    (∀ m ∈ mincerEffectFamilyBlocks S .schoolingExperienceInteraction,
      1 ≤ (m.val 0).val ∧ 1 ≤ (m.val 1).val) ∧
    (∑ f : MincerEffectFamily,
      rodEffectFamilyShare B nStar S (mincerEffectFamilyBlocks S) y f = 1) ∧
    (∀ (e : MincerEffectFamily ≃ Fin 5) (σ : Equiv.Perm (Fin 5)) (f : MincerEffectFamily),
      rodTypeISS B nStar ((mincerEffectFamilyBlocks S ∘ e.symm) ∘ σ) (σ.symm (e f)) y /
        rodModelSS B nStar S y = rodEffectFamilyShare B nStar S (mincerEffectFamilyBlocks S) y f)
    ∧ (∀ f : MincerEffectFamily, rodTypeIIISS B nStar (mincerEffectFamilyBlocks S f) S y /
      rodModelSS B nStar S y = rodEffectFamilyShare B nStar S (mincerEffectFamilyBlocks S) y f) ∧
    (rodTypeIISS B nStar S {0} y / rodModelSS B nStar S y =
      rodEffectFamilyShare B nStar S (mincerEffectFamilyBlocks S) y .schoolingLinear +
        rodEffectFamilyShare B nStar S (mincerEffectFamilyBlocks S) y .schoolingNonlinear) ∧
    (rodTypeIISS B nStar S {1} y / rodModelSS B nStar S y =
      rodEffectFamilyShare B nStar S (mincerEffectFamilyBlocks S) y .experienceLinear +
        rodEffectFamilyShare B nStar S (mincerEffectFamilyBlocks S) y .experienceNonlinear) ∧
    (rodTypeIISS B nStar S {0, 1} y / rodModelSS B nStar S y = rodEffectFamilyShare B nStar S
      (mincerEffectFamilyBlocks S) y .schoolingExperienceInteraction) := by
  have hL1 : 1 ≤ L := by omega
  rcases (isLinearTrendFirst_iff hL B).mp hlin with ⟨c, hc_pos, hc_eq⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, sum_mincerEffectFamilyShare_eq_one B hL1 hn S y hSS,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro m hm; rcases (classifyMincerContrast_iff m).1.mp
      ((mem_mincerEffectFamilyBlocks S _ m).mp hm).2 with ⟨h0, h1⟩
    exact ⟨Fin.ext h0, Fin.ext h1, c, hc_pos, fun ℓ ↦ by
      rw [show m.val 0 = ⟨1, hL⟩ from Fin.ext h0, B.factor1D_of_val_ne_zero (by simp), hc_eq ℓ]⟩
  · intro m hm; rcases (classifyMincerContrast_iff m).2.1.mp ((mem_mincerEffectFamilyBlocks S _
      m).mp hm).2 with ⟨h0, h1⟩; exact ⟨Fin.ext h0, Fin.ext h1, c, hc_pos, fun ℓ ↦ by
      rw [show m.val 1 = ⟨1, hL⟩ from Fin.ext h1, B.factor1D_of_val_ne_zero (by simp), hc_eq ℓ]⟩
  · intro m hm; rcases (classifyMincerContrast_iff m).2.2.1.mp ((mem_mincerEffectFamilyBlocks
      S _ m).mp hm).2 with ⟨h0, h1⟩; exact ⟨h0, h1, factor1D_orthog_centered hL B hlin h0⟩
  · intro m hm; rcases (classifyMincerContrast_iff m).2.2.2.1.mp ((mem_mincerEffectFamilyBlocks
      S _ m).mp hm).2 with ⟨h0, h1⟩; exact ⟨h0, h1, factor1D_orthog_centered hL B hlin h1⟩
  · exact fun m hm ↦ (classifyMincerContrast_iff m).2.2.2.2.mp
      ((mem_mincerEffectFamilyBlocks S _ m).mp hm).2
  · intro e σ f; let blocks := mincerEffectFamilyBlocks S ∘ e.symm
    have hdisj : (Set.univ : Set (Fin 5)).PairwiseDisjoint blocks := fun _ _ _ _ hij ↦
      pairwiseDisjoint_mincerEffectFamilyBlocks S (Finset.mem_univ _) (Finset.mem_univ _)
        (fun heq ↦ hij (e.symm.injective heq))
    have hdisj_i : Disjoint (blocks (e f))
        (Finset.biUnion (Finset.univ.filter (· < e f)) blocks) := by
      rw [Finset.disjoint_biUnion_right]
      exact fun s hs ↦ hdisj (Set.mem_univ _) (Set.mem_univ _) (Finset.mem_filter.mp hs).2.ne'
    rw [rodTypeISS_perm B hL1 hn.ne' blocks hdisj σ (e f) y,
      rodTypeISS_eq_rodBlockSS B hL1 hn.ne' blocks (e f) hdisj_i y]
    simp only [blocks, Function.comp_apply, Equiv.symm_apply_apply, rodEffectFamilyShare_def]
  · exact fun f ↦ by rw [rodTypeIIISS_eq_rodBlockSS B hL1 hn.ne' _ S y, rodEffectFamilyShare_def]
  · rw [rodTypeIISS_eq_rodBlockSS B hL1 hn.ne' S {0} y, factorEffectBlock_zero_eq,
      ← rodModelSS_eq_rodBlockSS B nStar hL1 hn.ne', rodBlockSS_pair B hL1 hn.ne' S (by decide) y,
      add_div, rodEffectFamilyShare_def, rodEffectFamilyShare_def]
  · rw [rodTypeIISS_eq_rodBlockSS B hL1 hn.ne' S {1} y, factorEffectBlock_one_eq,
      ← rodModelSS_eq_rodBlockSS B nStar hL1 hn.ne', rodBlockSS_pair B hL1 hn.ne' S (by decide) y,
      add_div, rodEffectFamilyShare_def, rodEffectFamilyShare_def]
  · rw [rodTypeIISS_eq_rodBlockSS B hL1 hn.ne' S {0, 1} y, factorEffectBlock_zero_one_eq,
      rodEffectFamilyShare_def]

end MincerCompletionAndShares

/-! ### Part 3: Full-Retention Reconstruction Identity and End-to-End 9-Observation Witness -/

section FullRetentionAndWitness

/-- **Full-retention reconstruction identity**: for `J = Finset.univ`, `1 ≤ L`, and `nStar ≠ 0`,
`reconCellMatrix B nStar Finset.univ = 1`. -/
theorem reconCellMatrix_univ_eq_one {k L : ℕ} (B : OrthonormalContrastBasis1D L)
    {nStar : ℝ} (hL : 1 ≤ L) (hn : nStar ≠ 0) :
    reconCellMatrix B nStar (Finset.univ : Finset (NonInterceptContrast k L)) = 1 := by
  have : NeZero L := ⟨by omega⟩; have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  let A := augContrastMatrix B (Finset.univ : Finset (NonInterceptContrast k L))
  let Dinv := Matrix.diagonal (Sum.elim (fun _ : Unit ↦ ((L : ℝ) ^ k)⁻¹)
    (fun _ : ↥(Finset.univ : Finset (NonInterceptContrast k L)) ↦ ((L : ℝ) ^ (k - 1))⁻¹))
  have hDg : Dinv * ProbabilityTheory.gramMatrix A = 1 := by
    rw [gramMatrix_augContrastMatrix B Finset.univ, Matrix.diagonal_mul_diagonal]
    ext (u₁ | m₁) (u₂ | m₂) <;> simp [Matrix.diagonal_apply, Matrix.one_apply,
      inv_mul_cancel₀ (pow_ne_zero _ hLpos.ne')]
  let e := Fintype.equivOfCardEq (show Fintype.card
      (Unit ⊕ ↥(Finset.univ : Finset (NonInterceptContrast k L))) = Fintype.card (LatticeCell k L)
      by rw [Fintype.card_sum, Fintype.card_unit, Fintype.card_coe, Finset.card_univ,
        card_nonInterceptContrast, card_latticeCell]; have := Nat.one_le_pow k L hL; omega)
  let Q := Matrix.of fun g g' ↦ A g (e.symm g')
  let P := Matrix.of fun g' g ↦ (Dinv * A.transpose) (e.symm g') g
  have hQP : Q * P = 1 := mul_eq_one_comm.mp (by
    ext g₁ g₂; have hcomp : (P * Q) g₁ g₂ =
        (Dinv * ProbabilityTheory.gramMatrix A) (e.symm g₁) (e.symm g₂) := by
      simp only [P, Q, Matrix.of_apply, ProbabilityTheory.gramMatrix_def, Matrix.mul_apply,
        Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
    simp [hcomp, hDg, Matrix.one_apply])
  ext g₁ g₂; have hQP_e := congrFun (congrFun hQP g₁) g₂; rw [Matrix.mul_apply] at hQP_e
  rw [(show (∑ g' : LatticeCell k L, Q g₁ g' * P g' g₂) = ∑ i, A g₁ i * (Dinv * A.transpose) i g₂
      from by simpa [Q, P, Matrix.of_apply] using e.symm.sum_comp (fun i ↦
        A g₁ i * (Dinv * A.transpose) i g₂)),
    Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton] at hQP_e
  simp only [Dinv, Matrix.diagonal_mul, Matrix.transpose_apply, Sum.elim_inl, Sum.elim_inr, A,
    augContrastMatrix_apply_inl, augContrastMatrix_apply_inr, one_mul, mul_one] at hQP_e
  rw [reconCellMatrix_def, Matrix.add_apply, Matrix.of_apply, card_latticeCell, Nat.cast_pow,
    Matrix.smul_apply, smul_eq_mul, rodWeightMatrix_eq_smul_one, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_apply, smul_eq_mul, rodGramScalar_def, Matrix.mul_apply, ← hQP_e]
  congr 1; rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Matrix.transpose_apply]; field_simp [hn, pow_ne_zero (k - 1) hLpos.ne']

/-- Observation-to-cell map for the 9-observation witness (`(0,0)` replicated, `(1,1)` empty). -/
def rodWitnessObsCell : Fin 9 → LatticeCell 2 3 := ![cell2D 0 0, cell2D 0 0, cell2D 0 1,
  cell2D 0 2, cell2D 1 0, cell2D 1 2, cell2D 2 0, cell2D 2 1, cell2D 2 2]
theorem rodWitnessObsCell_def : rodWitnessObsCell = ![cell2D 0 0, cell2D 0 0, cell2D 0 1,
  cell2D 0 2, cell2D 1 0, cell2D 1 2, cell2D 2 0, cell2D 2 1, cell2D 2 2] := by rfl

/-- Observed responses for the 9-observation Mincer witness. -/
def rodWitnessYObs : Fin 9 → ℝ := ![2, 0, 2, 1, 3, 2, 1, 4, 0]
theorem rodWitnessYObs_def : rodWitnessYObs = ![2, 0, 2, 1, 3, 2, 1, 4, 0] := by rfl

/-- Per-cell observation counts for `rodWitnessObsCell`. -/
def rodWitnessNObs (c : LatticeCell 2 3) : ℕ :=
  if c = cell2D 0 0 then 2 else if c = cell2D 1 1 then 0 else 1
theorem rodWitnessNObs_def (c : LatticeCell 2 3) :
    rodWitnessNObs c = if c = cell2D 0 0 then 2 else if c = cell2D 1 1 then 0 else 1 := by rfl

private theorem cell2D_eq_iff {L : ℕ} (i₁ j₁ i₂ j₂ : Fin L) :
    cell2D i₁ j₁ = cell2D i₂ j₂ ↔ i₁ = i₂ ∧ j₁ = j₂ :=
  ⟨fun h ↦ ⟨by simpa using congrFun h 0, by simpa using congrFun h 1⟩, by rintro ⟨rfl, rfl⟩; rfl⟩

/-- Grouped observation responses matching `rodWitnessObsCell` and `rodWitnessYObs`. -/
def rodWitnessYGrouped (c : LatticeCell 2 3) : Fin (rodWitnessNObs c) → ℝ :=
  if h0 : c = cell2D 0 0 then fun i ↦ ![2, 0] (finCongr (by simp [rodWitnessNObs_def, h0]) i)
  else fun _ ↦ rodWitnessYObs (![![0, 2, 3], ![4, 0, 5], ![6, 7, 8]] (c 0) (c 1))
theorem rodWitnessYGrouped_def (c : LatticeCell 2 3) : rodWitnessYGrouped c =
    if h0 : c = cell2D 0 0 then fun i ↦ ![2, 0] (finCongr (by simp [rodWitnessNObs_def, h0]) i)
    else fun _ ↦ rodWitnessYObs (![![0, 2, 3], ![4, 0, 5], ![6, 7, 8]] (c 0) (c 1)) := by rfl

/-- Projection coordinates in `[-3, 3]^2` (`0, 1` off-vertex in box `(0, 0)–(1, 1)`). -/
noncomputable def rodWitnessZProj : Fin 9 → Fin 2 → ℝ := ![![-5 / 2, -5 / 2], ![-2, -2],
  ![-3, 0], ![-3, 3], ![0, -3], ![0, 3], ![3, -3], ![3, 0], ![3, 3]]
theorem rodWitnessZProj_def : rodWitnessZProj = ![![-5 / 2, -5 / 2], ![-2, -2], ![-3, 0],
  ![-3, 3], ![0, -3], ![0, 3], ![3, -3], ![3, 0], ![3, 3]] := by rfl

/-- Four-column Mincer basis `[1, s, x, x^2]` evaluated at `rodWitnessZProj`. -/
noncomputable def rodWitnessPhi : Matrix (Fin 9) (Fin 4) ℝ :=
  Matrix.of fun i ↦ ![1, rodWitnessZProj i 0, rodWitnessZProj i 1, rodWitnessZProj i 1 ^ 2]
theorem rodWitnessPhi_def : rodWitnessPhi = Matrix.of fun i ↦
    ![1, rodWitnessZProj i 0, rodWitnessZProj i 1, rodWitnessZProj i 1 ^ 2] := by rfl

/-- Five-stage linear ROD raw-recovery operator for the 9-observation witness. -/
noncomputable def rodWitnessR : Matrix (Fin 4) (Fin 9) ℝ :=
  rodRawRecoveryMatrix defaultProbScale 2 3 (by decide) rodWitnessObsCell (fun _ ↦ 1)
    (columnwiseLinearCompletionMatrix 3 (occupiedCells rodWitnessObsCell))
    linearFirstContrastBasis1D_three 1 Finset.univ rodWitnessZProj rodWitnessPhi
theorem rodWitnessR_def : rodWitnessR = rodRawRecoveryMatrix defaultProbScale 2 3 (by decide)
    rodWitnessObsCell (fun _ ↦ 1) (columnwiseLinearCompletionMatrix 3 (occupiedCells
      rodWitnessObsCell)) linearFirstContrastBasis1D_three 1 Finset.univ rodWitnessZProj
    rodWitnessPhi := by rfl

/-- Response-free `4 × 4` Mincer calibration matrix `C = R * Φ` for the 9-observation witness. -/
noncomputable def rodWitnessC : Matrix (Fin 4) (Fin 4) ℝ :=
  calibrationMatrix rodWitnessR rodWitnessPhi
theorem rodWitnessC_def : rodWitnessC = calibrationMatrix rodWitnessR rodWitnessPhi := by rfl

private def cell2DEquiv (L : ℕ) : LatticeCell 2 L ≃ Fin L × Fin L where
  toFun g := (g 0, g 1); invFun p := cell2D p.1 p.2
  left_inv g := cell2D_self g; right_inv p := Prod.ext (by simp) (by simp)

private theorem rodWitnessObsCell_ne_11 (i : Fin 9) : rodWitnessObsCell i ≠ cell2D 1 1 := by
  fin_cases i <;> simp [rodWitnessObsCell_def, cell2D_eq_iff]

private theorem cell2D_11_notMem_occupied :
    cell2D (1 : Fin 3) 1 ∉ occupiedCells rodWitnessObsCell :=
  fun h ↦ by rcases (mem_occupiedCells _ _).mp h with ⟨i, hi⟩; exact rodWitnessObsCell_ne_11 i hi

private theorem cell_mem_occupied_of_ne_11 {c : LatticeCell 2 3} (hc : c ≠ cell2D 1 1) :
    c ∈ occupiedCells rodWitnessObsCell := by
  rw [← cell2D_self c] at hc ⊢; rw [mem_occupiedCells]
  refine ⟨![![0, 2, 3], ![4, 0, 5], ![6, 7, 8]] (c 0) (c 1), ?_⟩
  generalize c 0 = a at hc ⊢; generalize c 1 = b at hc ⊢
  fin_cases a <;> fin_cases b <;> simp_all [rodWitnessObsCell_def]

private theorem weightedCellMean_witness_eq_fun (f : Fin 9 → ℝ) (c : LatticeCell 2 3) :
    weightedCellMean (Finset.univ.filter fun i : Fin 9 ↦ rodWitnessObsCell i = c)
        (fun _ ↦ 1) f = if c = cell2D 0 0 then (f 0 + f 1) / 2 else if c = cell2D 0 1 then f 2
      else if c = cell2D 0 2 then f 3 else if c = cell2D 1 0 then f 4
      else if c = cell2D 1 1 then 0 else if c = cell2D 1 2 then f 5
      else if c = cell2D 2 0 then f 6 else if c = cell2D 2 1 then f 7 else f 8 := by
  rw [← cell2D_self c, weightedCellMean_def]; simp_rw [Finset.sum_filter, Fin.sum_univ_succ,
    Fin.sum_univ_zero]; generalize c 0 = a; generalize c 1 = b
  fin_cases a <;> fin_cases b <;> simp [rodWitnessObsCell_def, cell2D_eq_iff]; ring

private theorem occCols_witness_1 : occCols (occupiedCells rodWitnessObsCell) 1 = {0, 2} := by
  ext i; rw [mem_occCols]; fin_cases i
  · exact iff_of_true (cell_mem_occupied_of_ne_11 (by simp [cell2D_eq_iff])) (by decide)
  · exact iff_of_false cell2D_11_notMem_occupied (by decide)
  · exact iff_of_true (cell_mem_occupied_of_ne_11 (by simp [cell2D_eq_iff])) (by decide)

private theorem columnwiseLinearCompletion_witness_11 (yObs : LatticeCell 2 3 → ℝ) :
    columnwiseLinearCompletion 3 (occupiedCells rodWitnessObsCell) yObs (cell2D 1 1) =
      (yObs (cell2D 0 1) + yObs (cell2D 2 1)) / 2 := by
  have hF0 : (occCols (occupiedCells rodWitnessObsCell) (cell2D (1 : Fin 3) 1 1)).filter
      (· ≤ cell2D (1 : Fin 3) 1 0) = {0} := by
    ext i; simp only [Finset.mem_filter, cell2D_one, occCols_witness_1, cell2D_zero]
    fin_cases i <;> simp
  have hF2 : (occCols (occupiedCells rodWitnessObsCell) (cell2D (1 : Fin 3) 1 1)).filter
      (cell2D (1 : Fin 3) 1 0 ≤ ·) = {2} := by
    ext i; simp only [Finset.mem_filter, cell2D_one, occCols_witness_1, cell2D_zero]
    fin_cases i <;> simp
  have hbr := columnwiseLinearCompletion_eq_bracketed (occupiedCells rodWitnessObsCell) yObs
    cell2D_11_notMem_occupied ⟨0, by rw [hF0]; simp⟩ ⟨2, by rw [hF2]; simp⟩
  simp_rw [hF0, hF2, Finset.max'_singleton, Finset.min'_singleton, cell2D_zero, cell2D_one] at hbr
  rw [hbr]; norm_num; ring

private theorem rodWitness_completed_table (c : LatticeCell 2 3) :
    mincerColumnwiseCompletion rodWitnessObsCell (fun _ ↦ 1) rodWitnessYObs c =
      if c = cell2D 0 0 then 1 else if c = cell2D 0 1 then 2 else if c = cell2D 0 2 then 1
      else if c = cell2D 1 0 then 3 else if c = cell2D 1 1 then 3 else if c = cell2D 1 2 then 2
      else if c = cell2D 2 0 then 1 else if c = cell2D 2 1 then 4 else 0 := by
  rw [mincerColumnwiseCompletion_def, ← cell2D_self c]
  generalize c 0 = a; generalize c 1 = b; fin_cases a <;> fin_cases b
  case «1».«1» =>
    change columnwiseLinearCompletion 3 (occupiedCells rodWitnessObsCell) _ (cell2D 1 1) = _
    rw [columnwiseLinearCompletion_witness_11]
    simp [weightedCellMean_witness_eq_fun, rodWitnessYObs_def, cell2D_eq_iff]; norm_num
  all_goals
    rw [columnwiseLinearCompletion_of_mem _ _ _ (cell_mem_occupied_of_ne_11
      (by simp [cell2D_eq_iff])), weightedCellMean_witness_eq_fun]
    simp [rodWitnessYObs_def, cell2D_eq_iff]

private theorem latticeCubeInterp_diag_box0 {yTilde : LatticeCell 2 3 → ℝ} {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : latticeCubeInterp 2 3 (by decide) yTilde ![t, t] =
      (1 - t) * yTilde (cell2D 0 0) + t * yTilde (cell2D 1 1) := by
  let b0 : Fin 2 → Fin (3 - 1) := fun _ ↦ 0
  rw [latticeCubeInterp_eq_boxInterp (b := b0) (by decide) yTilde (mem_boxSet_iff.mpr fun j ↦ by
      fin_cases j <;> simp [b0, ht0, ht1]), boxInterp_def, unitCubeCubeInterp_eq_simplexInterp _
    (σ := Equiv.refl (Fin 2)) (fun j ↦ by fin_cases j <;> simp [b0, ht0, ht1])
    (fun i j _ ↦ by fin_cases i <;> fin_cases j <;> simp [b0]),
    simplexInterp_def, Fin.sum_univ_three]
  have hv0 : latticeBoxCorner b0 (freudenthalVertex (Equiv.refl (Fin 2)) 0) = cell2D 0 0 := by
    ext j; fin_cases j <;> simp [latticeBoxCorner_apply, b0, freudenthalVertex_apply]
  have hv2 : latticeBoxCorner b0 (freudenthalVertex (Equiv.refl (Fin 2)) 2) = cell2D 1 1 := by
    ext j; fin_cases j <;> simp [latticeBoxCorner_apply, b0, freudenthalVertex_apply]
  simp [freudenthalBarycentric_def, b0, hv0, hv2]

private theorem rodWitnessZProj_eq_grid (i : Fin 9) (hi0 : i ≠ 0) (hi1 : i ≠ 1) :
    rodWitnessZProj i = fun a ↦ gridPoint defaultProbScale 3 (rodWitnessObsCell i a) := by
  fin_cases i <;> first | exact absurd rfl hi0 | exact absurd rfl hi1 | (ext a; fin_cases a <;>
    simp [rodWitnessZProj_def, rodWitnessObsCell_def, gridPoint_apply, defaultProbScale_def] <;>
    norm_num)

private noncomputable def rodWitnessMPipe : Matrix (Fin 9) (Fin 9) ℝ :=
  rodCubeEvalMatrix defaultProbScale 2 3 (by decide) rodWitnessZProj *
    (columnwiseLinearCompletionMatrix 3 (occupiedCells rodWitnessObsCell) *
      cellMeanMatrix rodWitnessObsCell (fun _ ↦ 1))

private noncomputable def rodWitnessPsi : Matrix (Fin 9) (Fin 4) ℝ := Matrix.of ![
  ![1, -15 / 8, -15 / 8, 205 / 48], ![1, -3 / 2, -3 / 2, 41 / 12], ![1, -3, 0, 0],
  ![1, -3, 3, 9], ![1, 0, -3, 9], ![1, 0, 3, 9], ![1, 3, -3, 9], ![1, 3, 0, 0], ![1, 3, 3, 9]]

private theorem pipe_mul_phi_eq_psi : rodWitnessMPipe * rodWitnessPhi = rodWitnessPsi := by
  ext i j; let f : Fin 9 → ℝ := fun r ↦ rodWitnessPhi r j
  let yObs := fun g ↦ weightedCellMean (Finset.univ.filter fun r ↦ rodWitnessObsCell r = g)
    (fun _ ↦ 1) f
  let yTilde := columnwiseLinearCompletion 3 (occupiedCells rodWitnessObsCell) yObs
  have hmul : (rodWitnessMPipe * rodWitnessPhi) i j =
      rodCubeInterp defaultProbScale 2 3 (by decide) yTilde (rodWitnessZProj i) := by
    change (rodWitnessMPipe.mulVec f) i = _
    rw [rodWitnessMPipe, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, show (cellMeanMatrix
      rodWitnessObsCell (fun _ ↦ 1)).mulVec f = yObs from funext (cellMeanMatrix_mulVec _ _ f),
      ← columnwiseLinearCompletion_eq_mulVec, rodCubeEvalMatrix_mulVec]
  have hbox {k : Fin 9} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hc : (fun a : Fin 2 ↦
      ((↑(3 : ℕ) : ℝ) - 1) * (rodWitnessZProj k a + defaultProbScale) / (2 * defaultProbScale)) =
      ![t, t]) : rodCubeInterp defaultProbScale 2 3 (by decide) yTilde (rodWitnessZProj k) =
      (1 - t) * ((f 0 + f 1) / 2) + t * ((f 2 + f 7) / 2) := by
    rw [rodCubeInterp_def, hc, latticeCubeInterp_diag_box0 ht0 ht1]
    dsimp only [yTilde]; rw [columnwiseLinearCompletion_of_mem _ _ _ (cell_mem_occupied_of_ne_11
      (by simp [cell2D_eq_iff])), columnwiseLinearCompletion_witness_11]
    simp only [yObs, weightedCellMean_witness_eq_fun, cell2D_eq_iff]; norm_num
  rw [hmul]; fin_cases i
  · rw [hbox (t := 1 / 6) (by norm_num) (by norm_num) (by ext a; fin_cases a <;>
      simp [rodWitnessZProj_def, defaultProbScale_def] <;> norm_num)]
    fin_cases j <;> simp [f, rodWitnessPhi_def, rodWitnessZProj_def, rodWitnessPsi] <;> norm_num
  · rw [hbox (t := 1 / 3) (by norm_num) (by norm_num) (by ext a; fin_cases a <;>
      simp [rodWitnessZProj_def, defaultProbScale_def] <;> norm_num)]
    fin_cases j <;> simp [f, rodWitnessPhi_def, rodWitnessZProj_def, rodWitnessPsi] <;> norm_num
  all_goals
    rw [rodWitnessZProj_eq_grid _ (by decide) (by decide), rodCubeInterp_gridPoint
      defaultProbScale_pos]; dsimp only [yTilde]
    rw [columnwiseLinearCompletion_of_mem _ _ _ (cell_mem_occupied_of_ne_11
      (rodWitnessObsCell_ne_11 _))]; dsimp only [yObs]; rw [weightedCellMean_witness_eq_fun]
    fin_cases j <;> simp [f, rodWitnessObsCell_def, rodWitnessPhi_def, rodWitnessZProj_def,
      rodWitnessPsi, cell2D_eq_iff]
  all_goals norm_num

private noncomputable def rodWitnessH : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of ![
  ![9, -3 / 8, -3 / 8, 843 / 16], ![-3 / 2, 843 / 16, -21 / 16, 911 / 96],
  ![-3 / 2, -21 / 16, 843 / 16, 911 / 96], ![221 / 4, 297 / 32, 297 / 32, 28503 / 64]]

private theorem phi_transpose_mul_psi_eq_H :
    rodWitnessPhi.transpose * rodWitnessPsi = rodWitnessH := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_eight]; fin_cases i <;>
    fin_cases j <;> simp [rodWitnessPhi_def, rodWitnessZProj_def, rodWitnessPsi, rodWitnessH] <;>
    norm_num

private theorem isUnit_det_rodWitnessH : IsUnit rodWitnessH.det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four, isUnit_iff_ne_zero]
  simp [Matrix.det_fin_three, rodWitnessH, Fin.succAbove]; norm_num

private theorem isUnit_det_gramMatrix_rodWitnessPhi :
    IsUnit (ProbabilityTheory.gramMatrix rodWitnessPhi).det := by
  rw [ProbabilityTheory.isUnit_det_gramMatrix_iff_injective]; intro u v huv
  have hd (i : Fin 9) : (rodWitnessPhi.mulVec (u - v)) i = 0 :=
    congrFun (show rodWitnessPhi.mulVec (u - v) = 0 by rw [Matrix.mulVec_sub, huv, sub_self]) i
  have h2 := hd 2; have h4 := hd 4; have h5 := hd 5; have h7 := hd 7
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, rodWitnessPhi_def, rodWitnessZProj_def,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h2 h4 h5 h7
  have hds : (u - v) 0 = 0 ∧ (u - v) 1 = 0 ∧ (u - v) 2 = 0 ∧ (u - v) 3 = 0 :=
    ⟨by linarith, by linarith, by linarith, by linarith⟩
  ext j; fin_cases j <;> simp [sub_eq_zero.mp hds.1, sub_eq_zero.mp hds.2.1,
    sub_eq_zero.mp hds.2.2.1, sub_eq_zero.mp hds.2.2.2]

private noncomputable def witnessInner (a b : Fin 3) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, linearFirstContrastBasis1D_three.factor1D a i *
    linearFirstContrastBasis1D_three.factor1D b j *
    mincerColumnwiseCompletion rodWitnessObsCell (fun _ ↦ 1) rodWitnessYObs (cell2D i j)

private theorem witness_blockSS_pos (f : MincerEffectFamily) (a b : Fin 3)
    (hne_ab : a.val ≠ 0 ∨ b.val ≠ 0) (hf : classifyMincerContrast ⟨![a, b], hne_ab.elim
      (fun h ↦ ⟨0, h⟩) (fun h ↦ ⟨1, h⟩)⟩ = f) {v : ℝ} (heq : witnessInner a b = v)
    (hv : v ≠ 0) : 0 < rodBlockSS linearFirstContrastBasis1D_three 1
      (mincerEffectFamilyBlocks Finset.univ f) (mincerColumnwiseCompletion rodWitnessObsCell
        (fun _ ↦ 1) rodWitnessYObs) := by
  let m : NonInterceptContrast 2 3 := ⟨![a, b], hne_ab.elim (fun h ↦ ⟨0, h⟩) (fun h ↦ ⟨1, h⟩)⟩
  have hwp : rodWeightedProj linearFirstContrastBasis1D_three 1 (mincerColumnwiseCompletion
      rodWitnessObsCell (fun _ ↦ 1) rodWitnessYObs) m ≠ 0 := by
    rw [rodWeightedProj_def, rodWeightMatrix_eq_smul_one, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, one_mul, Matrix.mulVec, dotProduct,
      show (∑ g : LatticeCell 2 3, (rodContrastMatrix linearFirstContrastBasis1D_three).transpose
        m g * mincerColumnwiseCompletion rodWitnessObsCell (fun _ ↦ 1) rodWitnessYObs g) =
        interactionScale 3 (interactionOrder m.val) * witnessInner a b from by
      rw [witnessInner, ← Equiv.sum_comp (cell2DEquiv 3).symm, Fintype.sum_prod_type,
        Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [cell2DEquiv, Matrix.transpose_apply, rodContrastMatrix_apply, unscaledContrast_def,
        Fin.prod_univ_two, cell2D_zero, cell2D_one, m]; ring]
    exact mul_ne_zero (by rw [interactionScale_def]; positivity) (heq ▸ hv)
  rw [rodBlockSS_eq_sum]
  have hc : 0 < (rodGramScalar 2 3 1)⁻¹ := inv_pos.mpr (rodGramScalar_pos (by decide) zero_lt_one)
  exact lt_of_lt_of_le (mul_pos hc (sq_pos_of_ne_zero hwp)) (mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) ((mem_mincerEffectFamilyBlocks _ _ _).mpr
      ⟨Finset.mem_univ _, hf⟩)) hc.le)

private theorem mincer_witness_all_shares_pos :
    let yTilde := mincerColumnwiseCompletion rodWitnessObsCell (fun _ ↦ 1) rodWitnessYObs
    (0 < rodModelSS linearFirstContrastBasis1D_three 1 Finset.univ yTilde) ∧
      ∀ f : MincerEffectFamily, 0 < rodEffectFamilyShare linearFirstContrastBasis1D_three 1
        Finset.univ (mincerEffectFamilyBlocks Finset.univ) yTilde f := by
  intro yTilde
  have hvals : witnessInner 1 0 = 1 / Real.sqrt 2 ∧ witnessInner 2 0 = -7 / Real.sqrt 6 ∧
      witnessInner 0 1 = -2 / Real.sqrt 2 ∧ witnessInner 0 2 = -10 / Real.sqrt 6 ∧
      witnessInner 1 1 = -1 / 2 := by
    simp only [witnessInner, Fin.sum_univ_three, OrthonormalContrastBasis1D.factor1D_def,
      rodWitness_completed_table, cell2D_eq_iff]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp <;>
      field_simp <;> ((try rw [Real.sq_sqrt (by norm_num)]); norm_num)
  have hpos : ∀ f : MincerEffectFamily, 0 < rodBlockSS linearFirstContrastBasis1D_three 1
      (mincerEffectFamilyBlocks Finset.univ f) yTilde := by
    rintro (_ | _ | _ | _ | _)
    · exact witness_blockSS_pos .schoolingLinear 1 0 (Or.inl (by decide))
        ((classifyMincerContrast_iff _).1.mpr ⟨rfl, rfl⟩) hvals.1
        (div_ne_zero one_ne_zero (by positivity))
    · exact witness_blockSS_pos .schoolingNonlinear 2 0 (Or.inl (by decide))
        ((classifyMincerContrast_iff _).2.2.1.mpr ⟨le_rfl, rfl⟩) hvals.2.1
        (div_ne_zero (by norm_num) (by positivity))
    · exact witness_blockSS_pos .experienceLinear 0 1 (Or.inr (by decide))
        ((classifyMincerContrast_iff _).2.1.mpr ⟨rfl, rfl⟩) hvals.2.2.1
        (div_ne_zero (by norm_num) (by positivity))
    · exact witness_blockSS_pos .experienceNonlinear 0 2 (Or.inr (by decide))
        ((classifyMincerContrast_iff _).2.2.2.1.mpr ⟨rfl, le_rfl⟩) hvals.2.2.2.1
        (div_ne_zero (by norm_num) (by positivity))
    · exact witness_blockSS_pos .schoolingExperienceInteraction 1 1 (Or.inl (by decide))
        ((classifyMincerContrast_iff _).2.2.2.2.mpr ⟨le_rfl, le_rfl⟩) hvals.2.2.2.2 (by norm_num)
  have hsum := sum_rodBlockSS_biUnion linearFirstContrastBasis1D_three 1 (by decide) one_ne_zero
    Finset.univ (mincerEffectFamilyBlocks Finset.univ)
    (pairwiseDisjoint_mincerEffectFamilyBlocks _) yTilde
  rw [biUnion_mincerEffectFamilyBlocks] at hsum
  have hmod_pos : 0 < rodModelSS linearFirstContrastBasis1D_three 1 Finset.univ yTilde :=
    hsum ▸ Finset.sum_pos (fun f _ ↦ hpos f) ⟨.schoolingLinear, Finset.mem_univ _⟩
  exact ⟨hmod_pos, fun f ↦ div_pos (hpos f) hmod_pos⟩

private theorem simCorrMatrix_three_two_fifths_minEigenvalue :
    (1 / 2 : ℝ) ≤ (isHermitian_relativeInfoMatrix (1 : Matrix (Fin 3) (Fin 3) ℝ)
      (simCorrMatrix_isHermitian 3 (2 / 5))).minEigenvalue := by
  have hloew : (1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) ≤
      (1 : ℝ) • relativeInfoMatrix (1 : Matrix (Fin 3) (Fin 3) ℝ) (simCorrMatrix 3 (2 / 5)) := by
    rw [relativeInfoMatrix_one_left, one_smul, Matrix.le_iff,
      Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨(simCorrMatrix_isHermitian 3 (2 / 5)).sub
      (Matrix.isHermitian_one.smul (IsSelfAdjoint.all _)), fun v ↦ ?_⟩
    rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul]; simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three,
      simCorrMatrix_apply, upperPairIndex_def, upperPairRowOffset_def]
    norm_num; nlinarith [sq_nonneg (v 0 + 4 / 5 * v 1 + 2 / 5 * v 2),
      sq_nonneg (v 1 - 1 / 3 * v 2), sq_nonneg (v 2)]
  exact ((loewner_one_le_iff_le_mul_minEigenvalue (isHermitian_relativeInfoMatrix 1
    (simCorrMatrix_isHermitian 3 (2 / 5))) zero_le_one (1 / 2 : ℝ)).mp hloew).trans_eq (one_mul _)

/-- **Joint intended-domain non-vacuity witness** verifying every stage of the ROD pipeline
simultaneously on a replicated 9-observation $2 \times 3$ lattice: orthogonality, pure error,
`(1, 1) ↦ 3` completion, off-vertex Freudenthal rounding and nonsingular non-identity $4 \times 4$
Mincer calibration (`IsUnit rodWitnessC.det ∧ rodWitnessC ≠ 1`), five positive shares summing to
`1`, and correlated Loewner feasibility on `simCorrMatrix 3 (2 / 5)`. -/
theorem rod_joint_intended_domain_nonvacuity :
    let B := linearFirstContrastBasis1D_three
    let yTilde := mincerColumnwiseCompletion rodWitnessObsCell (fun _ ↦ 1) rodWitnessYObs
    let M_Sigma := simCorrMatrix 3 (2 / 5)
    let hSigma := simCorrMatrix_isHermitian 3 (2 / 5)
    let lamMin := (isHermitian_relativeInfoMatrix (1 : Matrix (Fin 3) (Fin 3) ℝ)
      hSigma).minEigenvalue
    Fintype.card (LatticeCell 2 3) = 9 ∧ Fintype.card (NonInterceptContrast 2 3) = 8 ∧
    IsLinearTrendFirst (by decide : 2 ≤ 3) B ∧ IsAdmissibleOrthogonalLattice
      (rodContrastMatrix (k := 2) B) (rodWeightMatrix 2 3 1) (rodGramScalar 2 3 1) ∧
    (ProbabilityTheory.gramMatrix (rodContrastMatrix (k := 2) B)).PosDef ∧
    (ProbabilityTheory.gramMatrix (rodContrastMatrix (k := 2) B)).l2CondNumber = 1 ∧
    (∀ c, (Finset.univ.filter fun i ↦ rodWitnessObsCell i = c).card = rodWitnessNObs c) ∧
    pureErrorDF rodWitnessNObs = 1 ∧ 0 < pureErrorDF rodWitnessNObs ∧
    0 < pureErrorSS rodWitnessNObs rodWitnessYGrouped ∧
    pureErrorMS rodWitnessNObs rodWitnessYGrouped = 2 ∧
    cell2D (1 : Fin 3) 1 ∉ occupiedCells rodWitnessObsCell ∧ yTilde (cell2D 1 1) = 3 ∧
    (∀ a : Fin 2, nearestGridLevel defaultProbScale (by decide : 1 ≤ 3) (rodWitnessZProj 0 a) = 0
      ∧ nearestGridLevel defaultProbScale (by decide : 1 ≤ 3) (rodWitnessZProj 1 a) = 0 ∧
      ∀ ℓ : Fin 3, rodWitnessZProj 0 a ≠ gridPoint defaultProbScale 3 ℓ ∧
        rodWitnessZProj 1 a ≠ gridPoint defaultProbScale 3 ℓ) ∧
    IsUnit rodWitnessC.det ∧ rodWitnessC ≠ 1 ∧ (∀ f : MincerEffectFamily,
      0 < rodEffectFamilyShare B 1 Finset.univ (mincerEffectFamilyBlocks Finset.univ) yTilde f) ∧
    (∑ f : MincerEffectFamily,
      rodEffectFamilyShare B 1 Finset.univ (mincerEffectFamilyBlocks Finset.univ) yTilde f) = 1 ∧
    M_Sigma.PosDef ∧ dependenceAdjustedSampleSize (raoLowerBound 2 3) lamMin ≤ 22 ∧
    (raoLowerBound 2 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) ≤ (22 : ℝ) • M_Sigma ∧
    dependenceAdjustedSampleSize (raoLowerBound 3 3) lamMin ≤ 38 ∧
    (raoLowerBound 3 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) ≤ (38 : ℝ) • M_Sigma := by
  intro B yTilde M_Sigma hSigma lamMin
  have horth :=
    rod_reference_lattice_orthogonality (k := 2) B 1 (by decide) (by decide) zero_lt_one
  have hgram_eq : ProbabilityTheory.gramMatrix (rodContrastMatrix (k := 2) B) =
      (rodContrastMatrix (k := 2) B).transpose * rodWeightMatrix 2 3 1 *
        rodContrastMatrix (k := 2) B := by
    rw [ProbabilityTheory.gramMatrix_def, rodWeightMatrix_eq_smul_one, one_smul, Matrix.mul_one]
  have hcard (c : LatticeCell 2 3) : (Finset.univ.filter fun i ↦ rodWitnessObsCell i = c).card =
      rodWitnessNObs c := by
    rw [← cell2D_self c, Finset.card_filter]; simp_rw [Fin.sum_univ_succ, Fin.sum_univ_zero]
    generalize c 0 = a; generalize c 1 = b; fin_cases a <;> fin_cases b <;>
      simp [rodWitnessObsCell_def, rodWitnessNObs_def, cell2D_eq_iff]
  have hDF : pureErrorDF rodWitnessNObs = 1 := by
    rw [pureErrorDF_eq_sum_univ, Finset.sum_eq_single (cell2D 0 0) (fun c _ _ ↦ by
      rw [rodWitnessNObs_def]; split_ifs <;> simp_all) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [rodWitnessNObs_def]
  have hSS_pe : pureErrorSS rodWitnessNObs rodWitnessYGrouped = 2 := by
    have hn0 : rodWitnessNObs (cell2D 0 0) = 2 := by simp [rodWitnessNObs_def]
    rw [pureErrorSS_eq_sum_univ, Finset.sum_eq_single (cell2D 0 0) (fun c _ _ ↦
        (cellWithinSS_of_le_one _ _ (by rw [rodWitnessNObs_def]; split_ifs <;> simp_all)).1)
      (fun h ↦ absurd (Finset.mem_univ _) h), cellWithinSS_def, cellSampleMean_def,
      ← Equiv.sum_comp (finCongr hn0).symm, ← Equiv.sum_comp (finCongr hn0).symm]
    simp [rodWitnessYGrouped_def, hn0, Fin.sum_univ_two]; norm_num
  have hC_eq : rodWitnessC = (ProbabilityTheory.gramMatrix rodWitnessPhi)⁻¹ * rodWitnessH := by
    have hpipe := pipe_mul_phi_eq_psi; simp only [rodWitnessMPipe, Matrix.mul_assoc] at hpipe
    rw [rodWitnessC_def, calibrationMatrix_def, rodWitnessR_def, rodRawRecoveryMatrix_def,
      rawProjectionMatrix_def, reconCellMatrix_univ_eq_one B (by decide) one_ne_zero,
      Matrix.mul_one]; simp only [Matrix.mul_assoc]; rw [hpipe, phi_transpose_mul_psi_eq_H]
  have hC_unit : IsUnit rodWitnessC.det := by
    rw [hC_eq, Matrix.det_mul]; exact (Matrix.isUnit_nonsing_inv_det_iff.mpr
      isUnit_det_gramMatrix_rodWitnessPhi).mul isUnit_det_rodWitnessH
  have hC_ne_one : rodWitnessC ≠ 1 := fun h1 ↦ by
    have hmul := congrArg (fun M ↦ ProbabilityTheory.gramMatrix rodWitnessPhi * M) h1
    rw [hC_eq, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ isUnit_det_gramMatrix_rodWitnessPhi,
      Matrix.one_mul, Matrix.mul_one] at hmul
    have h01 := congrFun (congrFun hmul 0) 1
    simp [ProbabilityTheory.gramMatrix_apply, Fin.sum_univ_succ, rodWitnessPhi_def,
      rodWitnessZProj_def, rodWitnessH] at h01; norm_num at h01
  have hproj (a j : Fin 2) : nearestGridLevel defaultProbScale (by decide : 1 ≤ 3)
      (rodWitnessZProj (j.castLE (by decide)) a) = 0 ∧
      ∀ ℓ : Fin 3, rodWitnessZProj (j.castLE (by decide)) a ≠ gridPoint defaultProbScale 3 ℓ := by
    have hp : ∀ ℓ : Fin 3, |rodWitnessZProj (j.castLE (by decide)) a -
        gridPoint defaultProbScale 3 0| ≤ |rodWitnessZProj (j.castLE (by decide)) a -
        gridPoint defaultProbScale 3 ℓ| ∧ rodWitnessZProj (j.castLE (by decide)) a ≠
        gridPoint defaultProbScale 3 ℓ := fun ℓ ↦ by
      fin_cases j <;> fin_cases a <;> fin_cases ℓ <;>
        simp [rodWitnessZProj_def, gridPoint_apply, defaultProbScale_def] <;> norm_num
    exact ⟨Fin.ext (Nat.le_zero.mp (nearestGridLevel_le_of_dist_eq defaultProbScale
      (by decide : 1 ≤ 3) _ (hp _).1)), fun ℓ ↦ (hp ℓ).2⟩
  have hshares := mincer_witness_all_shares_pos
  have hlam_pos : 0 < lamMin :=
    lt_of_lt_of_le (by norm_num) simCorrMatrix_three_two_fifths_minEigenvalue
  have hadj {N n : ℕ} (hN : (N : ℝ) ≤ (1 / 2 : ℝ) * n) :
      dependenceAdjustedSampleSize N lamMin ≤ n ∧
        (N : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) ≤ (n : ℝ) • M_Sigma := by
    have hle := (dependenceAdjustedSampleSize_le_iff N n hlam_pos).mpr
      (by nlinarith [simCorrMatrix_three_two_fifths_minEigenvalue])
    exact ⟨hle, (dependenceAdjustedSampleSize_le_iff_loewner Matrix.PosDef.one
      (hSigma := hSigma) hlam_pos N n).mp hle⟩
  have h22 := hadj (N := raoLowerBound 2 3) (n := 22) (by rw [raoLowerBound_def]; norm_num)
  have h38 := hadj (N := raoLowerBound 3 3) (n := 38) (by rw [raoLowerBound_def]; norm_num)
  refine ⟨by rw [card_latticeCell]; decide, by rw [card_nonInterceptContrast]; decide,
    linearFirstContrastBasis1D_three_isLinearTrendFirst,
    isAdmissibleOrthogonalLattice_rodContrastMatrix B (by decide) zero_lt_one,
    hgram_eq ▸ horth.2.2.2.1, hgram_eq ▸ horth.2.2.2.2, hcard, hDF, by rw [hDF]; decide,
    by rw [hSS_pe]; norm_num, by rw [pureErrorMS_def, hDF, hSS_pe]; norm_num,
    cell2D_11_notMem_occupied, (rodWitness_completed_table (cell2D 1 1)).trans (by
      simp [cell2D_eq_iff]), fun a ↦ ⟨(hproj a 0).1, (hproj a 1).1,
      fun ℓ ↦ ⟨(hproj a 0).2 ℓ, (hproj a 1).2 ℓ⟩⟩, hC_unit, hC_ne_one, hshares.2,
    sum_mincerEffectFamilyShare_eq_one B (by decide) zero_lt_one Finset.univ yTilde hshares.1,
    simCorrMatrix_posDef_grid 3 (by decide) (2 / 5) (by simp), h22.1, h22.2, h38.1, h38.2⟩

end FullRetentionAndWitness

end Papers.arxiv_2607_26219
