module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Adam Kaminer, Thomas Kriecherbauer, Lars Grüne, and Michael Margaliot, "A turnpike property in an
eigenvalue optimization problem", arXiv:2601.13756 (v1), https://arxiv.org/abs/2601.13756.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2601_13756.MatrixFormulas

import PaperLib.Dynamics.ThermodynamicFormalism.LocalPressureDuality
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Optimality, Symmetry, Sensitivities, and Boundary Comparisons for the RFM Eigenvalue Problem

Formalizes existence, uniqueness, saturation, reflection symmetry, first-order eigenvalue and
production-rate sensitivities, the Lagrange optimality condition, non-optimality of the uniform
and boundary-halved comparison vectors, the `n = 1` exact solution, and the cyclic minimizer
benchmark for the constrained Perron-root optimization problem on `B(λ)`.

## Main declarations

- **Feasibility, convexity, existence, and uniqueness**: `IsFeasibleLambda`,
  `isFeasibleLambda_def`, `isFeasibleLambda_allOnes`, `isFeasibleLambda_tildeLambda`,
  `IsOptimalLambda`, `isOptimalLambda_def`, `strictConvexOn_inv_sqrt`,
  `dotProduct_rfmMatrix_mulVec`, `strictConvexOn_perronRoot_rfmMatrix`,
  `exists_isOptimalLambda`, `eq_of_isOptimalLambda`, `existsUnique_isOptimalLambda`.
- **Canonical optimal objects and spectral equation**: `optLambda`, `optLambda_spec`,
  `optLambda_eq`, `optLambda_pos`, `sum_optLambda_le`, `perronRoot_optLambda_le`, `optSigma`,
  `optSigma_def`, `optSigma_pos`, `optSigma_le`, `optPerronVec`, `optPerronVec_def`,
  `optPerronVec_pos`, `optPerronVec_dotProduct_self`, `mulVec_rfmMatrix_optLambda`,
  `sum_optLambda_eq`, `mulVec_rfmMatrix_optLambda_apply`,
  `mulVec_rfmMatrix_optLambda_apply_zero`, `mulVec_rfmMatrix_optLambda_apply_interior`,
  `mulVec_rfmMatrix_optLambda_apply_last`.
- **Reflection symmetry**: `rfmMatrix_submatrix_rev`, `perronRoot_rfmMatrix_comp_rev`,
  `optLambda_rev`, `optLambda_sub`, `optPerronVec_rev`, `optPerronVec_sub`.
- **Sensitivities and Lagrange condition**: `rfmRate`, `rfmRate_def`, `rfmRate_pos`,
  `rfmRateSensitivity`, `rfmRateSensitivity_def`, `rfmRateSensitivity_pos`,
  `hasDerivAt_perronRoot_rfmMatrix_line`, `hasDerivAt_rfmRate_line`, `hasDerivAt_rfmRate_coord`,
  `deriv_rfmRate_coord_eq_sensitivity`, `rfmRateSensitivity_optLambda_eq`.
- **Non-optimality, `n = 1` example, and cyclic minimizer**: `allOnes_not_isOptimalLambda`,
  `tildeLambda_not_isOptimalLambda`, `optSigma_lt_tildeSigma`, `optSigma_lt_allOnes`,
  `tildeRate_lt_optRate`, `perronRoot_rfmMatrix_one`, `optLambda_one_eq`, `optSigma_one_eq`,
  `rfmRate_optLambda_one_eq`, `perronRoot_cyclicRfmMatrix_allOnes`,
  `le_perronRoot_cyclicRfmMatrix`, `eq_allOnes_of_perronRoot_cyclicRfmMatrix_le`,
  `existsUnique_cyclicRfmMatrix_min`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2601.13756v1`):
- `\label{prob:main_prob}`, and `\label{rem:uniq}`:
  `IsFeasibleLambda`, `IsOptimalLambda`, `strictConvexOn_perronRoot_rfmMatrix`,
  `exists_isOptimalLambda`, `eq_of_isOptimalLambda`, `existsUnique_isOptimalLambda`,
  `optLambda`, `optSigma`, `optPerronVec`, and `sum_optLambda_eq`.
- `\label{exa:n1}`: `perronRoot_rfmMatrix_one`, `optLambda_one_eq`, `optSigma_one_eq`, and
  `rfmRate_optLambda_one_eq`.
- `\label{rem:anot_not_opt}`, and `\label{lem:allonesnonopt}`:
  `allOnes_not_isOptimalLambda`, `tildeLambda_not_isOptimalLambda`, `optSigma_lt_tildeSigma`,
  `optSigma_lt_allOnes`, and `tildeRate_lt_optRate`.
- `\label{eq:desf_sense}`, and `\label{eqT:Lagrange}`:
  `rfmRate`, `rfmRateSensitivity`, `hasDerivAt_perronRoot_rfmMatrix_line`,
  `hasDerivAt_rfmRate_coord`, `deriv_rfmRate_coord_eq_sensitivity`, and
  `rfmRateSensitivity_optLambda_eq`.
- `\label{eq:symm}` and `\label{eq:symm_in_v}`:
  `rfmMatrix_submatrix_rev`, `perronRoot_rfmMatrix_comp_rev`, `optLambda_rev`, `optLambda_sub`,
  `optPerronVec_rev`, and `optPerronVec_sub`.
- `\label{eq:sps}` and `\label{eq:av}`:
  `mulVec_rfmMatrix_optLambda` and `mulVec_rfmMatrix_optLambda_apply*`.
- `\label{eq:C_spec}`: `perronRoot_cyclicRfmMatrix_allOnes`, `le_perronRoot_cyclicRfmMatrix`,
  `eq_allOnes_of_perronRoot_cyclicRfmMatrix_le`, and `existsUnique_cyclicRfmMatrix_min`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_13756

open scoped BigOperators Matrix RealInnerProductSpace Topology
open Matrix

/-! ### 1. Feasibility, Strict Convexity, Existence, and Uniqueness -/

section ExistenceAndUniqueness

/-- Feasibility predicate for the RFM eigenvalue optimization problem: all transition rates are
strictly positive and their average `(n + 1)⁻¹ * ∑ i, λ i` is at most `1`. -/
def IsFeasibleLambda (n : ℕ) (lam : Fin (n + 1) → ℝ) : Prop :=
  (∀ i, 0 < lam i) ∧ (1 / ((n : ℝ) + 1)) * ∑ i : Fin (n + 1), lam i ≤ 1

/-- Definitional expansion of `IsFeasibleLambda`. -/
theorem isFeasibleLambda_def (n : ℕ) (lam : Fin (n + 1) → ℝ) :
    IsFeasibleLambda n lam ↔
      (∀ i, 0 < lam i) ∧ (1 / ((n : ℝ) + 1)) * ∑ i : Fin (n + 1), lam i ≤ 1 :=
  Iff.rfl

/-- Every coordinate of a feasible vector is strictly positive. -/
theorem IsFeasibleLambda.pos {n : ℕ} {lam : Fin (n + 1) → ℝ} (h : IsFeasibleLambda n lam)
    (i : Fin (n + 1)) : 0 < lam i :=
  h.1 i

/-- The coordinate sum of a feasible vector is at most `n + 1`. -/
theorem IsFeasibleLambda.sum_le {n : ℕ} {lam : Fin (n + 1) → ℝ} (h : IsFeasibleLambda n lam) :
    ∑ i : Fin (n + 1), lam i ≤ (n : ℝ) + 1 := by
  have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hle := h.2
  rwa [one_div, inv_mul_le_iff₀ hden, mul_one] at hle

/-- The all-ones vector `allOnesVec (n + 1)` is feasible. -/
theorem isFeasibleLambda_allOnes (n : ℕ) : IsFeasibleLambda n (allOnesVec (n + 1)) := by
  refine ⟨fun _ ↦ zero_lt_one, ?_⟩
  rw [sum_allOnesVec_eq]
  have hden : (n : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  rw [one_div, inv_mul_cancel₀ hden]

/-- For `1 ≤ n`, the boundary-halved comparison vector `tildeLambda n` is feasible. -/
theorem isFeasibleLambda_tildeLambda {n : ℕ} (hn : 1 ≤ n) :
    IsFeasibleLambda n (tildeLambda n) := by
  refine ⟨tildeLambda_pos hn, ?_⟩
  rw [sum_tildeLambda_eq hn]
  have hden : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [one_div, inv_mul_cancel₀ hden]

/-- Optimality predicate for the RFM eigenvalue optimization problem: `lam` is feasible and
minimizes `Matrix.perronRoot (rfmMatrix n ·)` over all feasible vectors. -/
def IsOptimalLambda (n : ℕ) (lam : Fin (n + 1) → ℝ) : Prop :=
  IsFeasibleLambda n lam ∧
    ∀ μ, IsFeasibleLambda n μ →
      Matrix.perronRoot (rfmMatrix n lam) ≤ Matrix.perronRoot (rfmMatrix n μ)

/-- Definitional expansion of `IsOptimalLambda`. -/
theorem isOptimalLambda_def (n : ℕ) (lam : Fin (n + 1) → ℝ) :
    IsOptimalLambda n lam ↔
      IsFeasibleLambda n lam ∧
        ∀ μ, IsFeasibleLambda n μ →
          Matrix.perronRoot (rfmMatrix n lam) ≤ Matrix.perronRoot (rfmMatrix n μ) :=
  Iff.rfl

/-- Strict convexity of `x ↦ (Real.sqrt x)⁻¹` on `(0, ∞)`. -/
theorem strictConvexOn_inv_sqrt :
    StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun x ↦ (Real.sqrt x)⁻¹) := by
  have himg : Real.sqrt '' Set.Ioi (0 : ℝ) = Set.Ioi 0 := by
    ext y
    refine ⟨?_, fun hy ↦ ⟨y ^ 2, sq_pos_of_pos hy, Real.sqrt_sq hy.le⟩⟩
    rintro ⟨x, hx, rfl⟩
    exact Real.sqrt_pos.mpr hx
  have hinv_conv : ConvexOn ℝ (Real.sqrt '' Set.Ioi (0 : ℝ)) (fun u : ℝ ↦ u⁻¹) := by
    rw [himg]
    exact (convexOn_zpow (-1)).congr fun u _ ↦ zpow_neg_one u
  have hinv_anti : StrictAntiOn (fun u : ℝ ↦ u⁻¹) (Real.sqrt '' Set.Ioi (0 : ℝ)) := by
    rw [himg]
    exact fun _ hx _ _ hxy ↦ inv_strictAnti₀ hx hxy
  exact hinv_conv.comp_strictConcaveOn
    (Real.strictConcaveOn_sqrt.subset Set.Ioi_subset_Ici_self (convex_Ioi 0)) hinv_anti

private lemma omegaMatrix_mulVec_apply (n : ℕ) (ω : Fin (n + 1) → ℝ) (v : Fin (n + 2) → ℝ)
    (i : Fin (n + 2)) :
    (omegaMatrix n ω *ᵥ v) i =
      (if h : 0 < i.1 then ω ⟨i.1 - 1, by omega⟩ * v ⟨i.1 - 1, by omega⟩ else 0) +
      (if h : i.1 + 1 < n + 2 then ω ⟨i.1, by omega⟩ * v ⟨i.1 + 1, h⟩ else 0) := by
  simp only [Matrix.mulVec, dotProduct]
  have hsplit : ∑ j : Fin (n + 2), omegaMatrix n ω i j * v j =
      (∑ j : Fin (n + 2), if j.1 + 1 = i.1 then omegaMatrix n ω i j * v j else 0) +
      (∑ j : Fin (n + 2), if i.1 + 1 = j.1 then omegaMatrix n ω i j * v j else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h1 : j.1 + 1 = i.1
    · simp [h1, show i.1 + 1 ≠ j.1 by omega]
    · by_cases h2 : i.1 + 1 = j.1
      · simp [h1, h2]
      · by_cases hij : i = j
        · subst hij; simp
        · have hzero : omegaMatrix n ω i j = 0 := by
            rw [omegaMatrix_def]; exact Matrix.symTridiag_eq_zero_of_dist_gt_one 0 ω hij h2 h1
          simp [h1, h2, hzero]
  rw [hsplit]
  congr 1
  · split_ifs with hi0
    · rw [Finset.sum_eq_single ⟨i.1 - 1, by omega⟩]
      · have hp := omegaMatrix_pred n ω ⟨i.1 - 1, by omega⟩
        rw [show (⟨i.1 - 1 + 1, by omega⟩ : Fin (n + 2)) = i from Fin.ext (by dsimp; omega)] at hp
        simp [show (i.1 - 1) + 1 = i.1 by omega, hp]
      · intro j _ hj; simp [show j.1 + 1 ≠ i.1 from fun h ↦ hj (Fin.ext (by dsimp; omega))]
      · intro hnm; exact absurd (Finset.mem_univ _) hnm
    · exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
  · split_ifs with hi1
    · rw [Finset.sum_eq_single ⟨i.1 + 1, hi1⟩]
      · have hs := omegaMatrix_succ n ω ⟨i.1, by omega⟩
        rw [show (⟨i.1, by omega⟩ : Fin (n + 2)) = i from rfl] at hs
        simp [hs]
      · intro j _ hj; simp [show i.1 + 1 ≠ j.1 from fun h ↦ hj (Fin.ext h.symm)]
      · intro hnm; exact absurd (Finset.mem_univ _) hnm
    · exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega

private lemma dotProduct_omegaMatrix_mulVec (n : ℕ) (ω : Fin (n + 1) → ℝ)
    (v : Fin (n + 2) → ℝ) :
    v ⬝ᵥ (omegaMatrix n ω *ᵥ v) =
      ∑ i : Fin (n + 1), 2 * v ⟨i.1, by omega⟩ * v ⟨i.1 + 1, by omega⟩ * ω i := by
  simp_rw [dotProduct, omegaMatrix_mulVec_apply, mul_add, Finset.sum_add_distrib]
  have hs1 : ∑ j : Fin (n + 2),
      v j * (if h : 0 < j.1 then ω ⟨j.1 - 1, by omega⟩ * v ⟨j.1 - 1, by omega⟩ else 0) =
      ∑ i : Fin (n + 1), v ⟨i.1, by omega⟩ * v ⟨i.1 + 1, by omega⟩ * ω i := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : 0 < i.succ.1 := by simp
    simp only [hi, ↓reduceDIte]
    have h1 : (⟨i.succ.1 - 1, by omega⟩ : Fin (n + 1)) = i := Fin.ext (by simp)
    have h2 : (⟨i.succ.1 - 1, by omega⟩ : Fin (n + 2)) = ⟨i.1, by omega⟩ := Fin.ext (by simp)
    have h3 : i.succ = ⟨i.1 + 1, by omega⟩ := Fin.ext (by simp)
    rw [h1, h2, h3]; ring
  have hs2 : ∑ j : Fin (n + 2),
      v j * (if h : j.1 + 1 < n + 2 then ω ⟨j.1, by omega⟩ * v ⟨j.1 + 1, h⟩ else 0) =
      ∑ i : Fin (n + 1), v ⟨i.1, by omega⟩ * v ⟨i.1 + 1, by omega⟩ * ω i := by
    rw [Fin.sum_univ_castSucc]
    have hlast : ¬ ((Fin.last (n + 1)).1 + 1 < n + 2) := by simp
    simp only [hlast, ↓reduceDIte, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : i.castSucc.1 + 1 < n + 2 := by simp; omega
    simp only [hi, ↓reduceDIte]
    have h1 : (⟨i.castSucc.1, by omega⟩ : Fin (n + 1)) = i := Fin.ext (by simp)
    have h2 : i.castSucc = ⟨i.1, by omega⟩ := Fin.ext (by simp)
    have h3 : (⟨i.castSucc.1 + 1, hi⟩ : Fin (n + 2)) = ⟨i.1 + 1, by omega⟩ := Fin.ext (by simp)
    rw [h1, h3, h2]; ring
  rw [hs1, hs2, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Quadratic-form identity for `rfmMatrix n lam`:
`v ⬝ᵥ (rfmMatrix n lam *ᵥ v) = ∑ i, 2 * v i * v (i + 1) * (Real.sqrt (lam i))⁻¹`. -/
theorem dotProduct_rfmMatrix_mulVec (n : ℕ) (lam : Fin (n + 1) → ℝ) (v : Fin (n + 2) → ℝ) :
    v ⬝ᵥ (rfmMatrix n lam *ᵥ v) =
      ∑ i : Fin (n + 1),
        2 * v ⟨i.1, by omega⟩ * v ⟨i.1 + 1, by omega⟩ * (Real.sqrt (lam i))⁻¹ := by
  rw [rfmMatrix_eq_omegaMatrix]; exact dotProduct_omegaMatrix_mulVec n _ v

private lemma convex_positive_orthant (m : ℕ) :
    Convex ℝ {lam : Fin m → ℝ | ∀ i, 0 < lam i} := by
  intro lam hlam μ hμ a b ha hb hab i
  simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hlam hμ ⊢
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [zero_add] at hab; rw [zero_mul, zero_add, hab, one_mul]; exact hμ i
  · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hlam i)) (mul_nonneg hb (hμ i).le)

/-- Strict convexity of `lam ↦ Matrix.perronRoot (rfmMatrix n lam)` on the positive orthant. -/
theorem strictConvexOn_perronRoot_rfmMatrix (n : ℕ) :
    StrictConvexOn ℝ {lam : Fin (n + 1) → ℝ | ∀ i, 0 < lam i}
      (fun lam ↦ Matrix.perronRoot (rfmMatrix n lam)) := by
  refine ⟨convex_positive_orthant (n + 1), fun lam hlam μ hμ hne a b ha hb hab ↦ ?_⟩
  set ν : Fin (n + 1) → ℝ := a • lam + b • μ
  have hν : ∀ i, 0 < ν i := convex_positive_orthant (n + 1) hlam hμ ha.le hb.le hab
  have hirr : (rfmMatrix n ν).IsIrreducible := isIrreducible_rfmMatrix hν
  set v : Fin (n + 2) → ℝ := Matrix.perronVec (rfmMatrix n ν)
  have hv_pos : ∀ j, 0 < v j := Matrix.perronVec_pos hirr
  have hv_dot : v ⬝ᵥ v = 1 := Matrix.perronVec_dotProduct_self hirr
  have hroot_ν : Matrix.perronRoot (rfmMatrix n ν) = v ⬝ᵥ (rfmMatrix n ν *ᵥ v) := by
    rw [Matrix.mulVec_perronVec hirr, dotProduct_smul, smul_eq_mul, hv_dot, mul_one]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
  have hterm_le : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))),
      2 * v ⟨i.1, by omega⟩ * v ⟨i.1 + 1, by omega⟩ * (Real.sqrt (ν i))⁻¹ ≤
        2 * v ⟨i.1, by omega⟩ * v ⟨i.1 + 1, by omega⟩ *
          (a * (Real.sqrt (lam i))⁻¹ + b * (Real.sqrt (μ i))⁻¹) := fun i _ ↦ by
    have hcoeff : 0 < 2 * v ⟨i.1, by omega⟩ * v ⟨i.1 + 1, by omega⟩ :=
      mul_pos (mul_pos two_pos (hv_pos _)) (hv_pos _)
    refine mul_le_mul_of_nonneg_left ?_ hcoeff.le
    simpa [ν, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      strictConvexOn_inv_sqrt.convexOn.2 (hlam i) (hμ i) ha.le hb.le hab
  have hterm_lt :
      2 * v ⟨i₀.1, by omega⟩ * v ⟨i₀.1 + 1, by omega⟩ * (Real.sqrt (ν i₀))⁻¹ <
        2 * v ⟨i₀.1, by omega⟩ * v ⟨i₀.1 + 1, by omega⟩ *
          (a * (Real.sqrt (lam i₀))⁻¹ + b * (Real.sqrt (μ i₀))⁻¹) := by
    refine mul_lt_mul_of_pos_left ?_ (mul_pos (mul_pos two_pos (hv_pos _)) (hv_pos _))
    simpa [ν, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      strictConvexOn_inv_sqrt.2 (hlam i₀) (hμ i₀) hi₀ ha hb hab
  have hsum_lt :
      v ⬝ᵥ (rfmMatrix n ν *ᵥ v) <
        a * (v ⬝ᵥ (rfmMatrix n lam *ᵥ v)) + b * (v ⬝ᵥ (rfmMatrix n μ *ᵥ v)) := by
    rw [dotProduct_rfmMatrix_mulVec, dotProduct_rfmMatrix_mulVec, dotProduct_rfmMatrix_mulVec]
    calc ∑ i : Fin (n + 1),
          2 * v ⟨i.1, by omega⟩ * v ⟨i.1 + 1, by omega⟩ * (Real.sqrt (ν i))⁻¹
        < ∑ i : Fin (n + 1),
          2 * v ⟨i.1, by omega⟩ * v ⟨i.1 + 1, by omega⟩ *
            (a * (Real.sqrt (lam i))⁻¹ + b * (Real.sqrt (μ i))⁻¹) :=
          Finset.sum_lt_sum hterm_le ⟨i₀, Finset.mem_univ i₀, hterm_lt⟩
      _ = a * (∑ i : Fin (n + 1),
            2 * v ⟨i.1, by omega⟩ * v ⟨i.1 + 1, by omega⟩ * (Real.sqrt (lam i))⁻¹) +
          b * (∑ i : Fin (n + 1),
            2 * v ⟨i.1, by omega⟩ * v ⟨i.1 + 1, by omega⟩ * (Real.sqrt (μ i))⁻¹) := by
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hray_lam : v ⬝ᵥ (rfmMatrix n lam *ᵥ v) ≤ Matrix.perronRoot (rfmMatrix n lam) := by
    simpa [hv_dot] using
      (isHermitian_rfmMatrix n lam).dotProduct_mulVec_le_perronRoot_mul_dotProduct v
  have hray_μ : v ⬝ᵥ (rfmMatrix n μ *ᵥ v) ≤ Matrix.perronRoot (rfmMatrix n μ) := by
    simpa [hv_dot] using
      (isHermitian_rfmMatrix n μ).dotProduct_mulVec_le_perronRoot_mul_dotProduct v
  calc Matrix.perronRoot (rfmMatrix n ν) = v ⬝ᵥ (rfmMatrix n ν *ᵥ v) := hroot_ν
    _ < a * (v ⬝ᵥ (rfmMatrix n lam *ᵥ v)) + b * (v ⬝ᵥ (rfmMatrix n μ *ᵥ v)) := hsum_lt
    _ ≤ a * Matrix.perronRoot (rfmMatrix n lam) + b * Matrix.perronRoot (rfmMatrix n μ) :=
        add_le_add (mul_le_mul_of_nonneg_left hray_lam ha.le)
          (mul_le_mul_of_nonneg_left hray_μ hb.le)

/-- Existence of an optimal rate vector for the RFM eigenvalue optimization problem. -/
theorem exists_isOptimalLambda (n : ℕ) : ∃ lam, IsOptimalLambda n lam := by
  let S₀ : ℝ := Matrix.perronRoot (rfmMatrix n (allOnesVec (n + 1)))
  let η : ℝ := S₀ ^ (-2 : ℤ)
  have hS₀_pos : 0 < S₀ := perronRoot_rfmMatrix_pos fun _ ↦ zero_lt_one
  have hη_pos : 0 < η := zpow_pos hS₀_pos (-2)
  let K : Set (Fin (n + 1) → ℝ) :=
    {lam | (∀ i, η ≤ lam i) ∧ (1 / ((n : ℝ) + 1)) * ∑ i : Fin (n + 1), lam i ≤ 1}
  have hK_closed : IsClosed K := by
    have h1 : IsClosed {lam : Fin (n + 1) → ℝ | ∀ i, η ≤ lam i} := by
      have heq : {lam : Fin (n + 1) → ℝ | ∀ i, η ≤ lam i} =
          ⋂ i : Fin (n + 1), {lam : Fin (n + 1) → ℝ | η ≤ lam i} := by ext lam; simp
      rw [heq]
      exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed
        {lam : Fin (n + 1) → ℝ | (1 / ((n : ℝ) + 1)) * ∑ i : Fin (n + 1), lam i ≤ 1} :=
      isClosed_le (by fun_prop) continuous_const
    exact h1.inter h2
  have hK_sub : K ⊆ Set.pi Set.univ fun _ ↦ Set.Icc η ((n : ℝ) + 1) := by
    intro lam hlam i _
    refine ⟨hlam.1 i, ?_⟩
    have hsum_le : ∑ j : Fin (n + 1), lam j ≤ (n : ℝ) + 1 := by
      have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h := hlam.2
      rwa [one_div, inv_mul_le_iff₀ hden, mul_one] at h
    exact (Finset.single_le_sum (fun j _ ↦ hη_pos.le.trans (hlam.1 j))
      (Finset.mem_univ i)).trans hsum_le
  have hK_compact : IsCompact K :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hK_closed hK_sub
  have hall_K : allOnesVec (n + 1) ∈ K := by
    refine ⟨fun i ↦ ?_, (isFeasibleLambda_allOnes n).2⟩
    simpa [η, S₀, allOnesVec_apply] using
      perronRoot_rfmMatrix_zpow_neg_two_le (n := n) (lam := allOnesVec (n + 1)) (i := i)
        zero_lt_one
  have hcont : ContinuousOn (fun lam ↦ Matrix.perronRoot (rfmMatrix n lam)) K :=
    (continuousOn_perronRoot_rfmMatrix n).mono fun _ hlam i ↦ hη_pos.trans_le (hlam.1 i)
  obtain ⟨lam₀, hlam₀_K, hmin⟩ := hK_compact.exists_isMinOn ⟨allOnesVec (n + 1), hall_K⟩ hcont
  refine ⟨lam₀, ⟨fun i ↦ hη_pos.trans_le (hlam₀_K.1 i), hlam₀_K.2⟩, fun μ hμ ↦ ?_⟩
  by_cases hle : Matrix.perronRoot (rfmMatrix n μ) ≤ S₀
  · have hμ_K : μ ∈ K := by
      refine ⟨fun i ↦ ?_, hμ.2⟩
      have hμ_pos : 0 < Matrix.perronRoot (rfmMatrix n μ) := perronRoot_rfmMatrix_pos hμ.1
      have hsq : Matrix.perronRoot (rfmMatrix n μ) ^ 2 ≤ S₀ ^ 2 :=
        sq_le_sq' (by linarith) hle
      have hinv : η ≤ Matrix.perronRoot (rfmMatrix n μ) ^ (-2 : ℤ) := by
        rw [show η = (S₀ ^ 2)⁻¹ by simp [η, _root_.zpow_neg],
          show Matrix.perronRoot (rfmMatrix n μ) ^ (-2 : ℤ) =
            (Matrix.perronRoot (rfmMatrix n μ) ^ 2)⁻¹ by simp [_root_.zpow_neg]]
        exact inv_anti₀ (sq_pos_of_pos hμ_pos) hsq
      exact hinv.trans (perronRoot_rfmMatrix_zpow_neg_two_le (hμ.1 i))
    exact hmin hμ_K
  · exact (hmin hall_K).trans (lt_of_not_ge hle).le

/-- Uniqueness of the optimal rate vector: any two optimal vectors are equal. -/
theorem eq_of_isOptimalLambda {n : ℕ} {lam μ : Fin (n + 1) → ℝ}
    (hlam : IsOptimalLambda n lam) (hμ : IsOptimalLambda n μ) : lam = μ := by
  by_contra hne
  have heq : Matrix.perronRoot (rfmMatrix n lam) = Matrix.perronRoot (rfmMatrix n μ) :=
    le_antisymm (hlam.2 μ hμ.1) (hμ.2 lam hlam.1)
  let mid : Fin (n + 1) → ℝ := (1 / 2 : ℝ) • lam + (1 / 2 : ℝ) • μ
  have hmid_feas : IsFeasibleLambda n mid := by
    refine ⟨convex_positive_orthant (n + 1) hlam.1.1 hμ.1.1 (by norm_num) (by norm_num)
      (by norm_num), ?_⟩
    have hsum_mid : (1 / ((n : ℝ) + 1)) * ∑ i : Fin (n + 1), mid i =
        (1 / 2 : ℝ) * ((1 / ((n : ℝ) + 1)) * ∑ i : Fin (n + 1), lam i) +
          (1 / 2 : ℝ) * ((1 / ((n : ℝ) + 1)) * ∑ i : Fin (n + 1), μ i) := by
      simp only [mid, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      ring
    rw [hsum_mid]
    linarith [hlam.1.2, hμ.1.2]
  have hstrict : Matrix.perronRoot (rfmMatrix n mid) <
      (1 / 2 : ℝ) * Matrix.perronRoot (rfmMatrix n lam) +
        (1 / 2 : ℝ) * Matrix.perronRoot (rfmMatrix n μ) :=
    (strictConvexOn_perronRoot_rfmMatrix n).2 hlam.1.1 hμ.1.1 hne
      (by norm_num) (by norm_num) (by norm_num)
  have hopt_mid := hlam.2 mid hmid_feas
  linarith

/-- Existence and uniqueness of the optimal rate vector for the RFM eigenvalue problem. -/
theorem existsUnique_isOptimalLambda (n : ℕ) : ∃! lam, IsOptimalLambda n lam :=
  let ⟨lam, hlam⟩ := exists_isOptimalLambda n
  ⟨lam, hlam, fun _ hμ ↦ eq_of_isOptimalLambda hμ hlam⟩

/-- The unique optimal rate vector `λ̄(n) : Fin (n + 1) → ℝ` minimizing `perronRoot (rfmMatrix n ·)`
subject to feasibility. -/
noncomputable def optLambda (n : ℕ) : Fin (n + 1) → ℝ :=
  (exists_isOptimalLambda n).choose

/-- `optLambda n` satisfies `IsOptimalLambda n`. -/
theorem optLambda_spec (n : ℕ) : IsOptimalLambda n (optLambda n) :=
  (exists_isOptimalLambda n).choose_spec

/-- Any optimal rate vector equals `optLambda n`. -/
theorem optLambda_eq {n : ℕ} {lam : Fin (n + 1) → ℝ} (h : IsOptimalLambda n lam) :
    lam = optLambda n :=
  eq_of_isOptimalLambda h (optLambda_spec n)

/-- Every entry of `optLambda n` is strictly positive. -/
theorem optLambda_pos (n : ℕ) (i : Fin (n + 1)) : 0 < optLambda n i :=
  (optLambda_spec n).1.pos i

/-- The coordinate sum of `optLambda n` is at most `n + 1`. -/
theorem sum_optLambda_le (n : ℕ) : ∑ i : Fin (n + 1), optLambda n i ≤ (n : ℝ) + 1 :=
  (optLambda_spec n).1.sum_le

/-- Optimality inequality `perronRoot (rfmMatrix n (optLambda n)) ≤ perronRoot (rfmMatrix n lam)`
for any feasible `lam`. -/
theorem perronRoot_optLambda_le {n : ℕ} {lam : Fin (n + 1) → ℝ} (h : IsFeasibleLambda n lam) :
    Matrix.perronRoot (rfmMatrix n (optLambda n)) ≤ Matrix.perronRoot (rfmMatrix n lam) :=
  (optLambda_spec n).2 lam h

/-- The minimal Perron root `σ̄(n) := perronRoot (rfmMatrix n (optLambda n))`. -/
noncomputable def optSigma (n : ℕ) : ℝ :=
  Matrix.perronRoot (rfmMatrix n (optLambda n))

/-- Definitional expansion of `optSigma`. -/
theorem optSigma_def (n : ℕ) : optSigma n = Matrix.perronRoot (rfmMatrix n (optLambda n)) := rfl

/-- The minimal Perron root `optSigma n` is strictly positive. -/
theorem optSigma_pos (n : ℕ) : 0 < optSigma n :=
  perronRoot_rfmMatrix_pos (optLambda_pos n)

/-- Upper bound `optSigma n ≤ perronRoot (rfmMatrix n lam)` for any feasible `lam`. -/
theorem optSigma_le {n : ℕ} {lam : Fin (n + 1) → ℝ} (h : IsFeasibleLambda n lam) :
    optSigma n ≤ Matrix.perronRoot (rfmMatrix n lam) :=
  perronRoot_optLambda_le h

/-- The canonical L2-unit strictly positive Perron eigenvector `v̄(n)` of
`rfmMatrix n (optLambda n)`. -/
noncomputable def optPerronVec (n : ℕ) : Fin (n + 2) → ℝ :=
  Matrix.perronVec (rfmMatrix n (optLambda n))

/-- Definitional expansion of `optPerronVec`. -/
theorem optPerronVec_def (n : ℕ) :
    optPerronVec n = Matrix.perronVec (rfmMatrix n (optLambda n)) := rfl

/-- Every coordinate of `optPerronVec n` is strictly positive. -/
theorem optPerronVec_pos (n : ℕ) (i : Fin (n + 2)) : 0 < optPerronVec n i :=
  Matrix.perronVec_pos (isIrreducible_rfmMatrix (optLambda_pos n)) i

/-- Unit Euclidean norm `optPerronVec n ⬝ᵥ optPerronVec n = 1`. -/
@[simp] theorem optPerronVec_dotProduct_self (n : ℕ) :
    optPerronVec n ⬝ᵥ optPerronVec n = 1 :=
  Matrix.perronVec_dotProduct_self (isIrreducible_rfmMatrix (optLambda_pos n))

/-- Spectral equation `rfmMatrix n (optLambda n) *ᵥ optPerronVec n = optSigma n • optPerronVec n`.
-/
theorem mulVec_rfmMatrix_optLambda (n : ℕ) :
    rfmMatrix n (optLambda n) *ᵥ optPerronVec n = optSigma n • optPerronVec n :=
  Matrix.mulVec_perronVec (isIrreducible_rfmMatrix (optLambda_pos n))

/-- Saturation of the budget constraint at the unique optimizer:
`∑ i, optLambda n i = n + 1`. -/
theorem sum_optLambda_eq (n : ℕ) : ∑ i : Fin (n + 1), optLambda n i = (n : ℝ) + 1 := by
  refine le_antisymm (sum_optLambda_le n) ?_
  by_contra hlt
  push Not at hlt
  set s : ℝ := ∑ i : Fin (n + 1), optLambda n i
  have hs_pos : 0 < s := Finset.sum_pos (fun i _ ↦ optLambda_pos n i) Finset.univ_nonempty
  set c : ℝ := ((n : ℝ) + 1) / s
  have hc_gt : 1 < c := (one_lt_div hs_pos).mpr hlt
  have hc_pos : 0 < c := zero_lt_one.trans hc_gt
  have hμ_feas : IsFeasibleLambda n (c • optLambda n) := by
    refine ⟨fun i ↦ mul_pos hc_pos (optLambda_pos n i), ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    have hsum : c * s = (n : ℝ) + 1 := by dsimp [c]; field_simp [hs_pos.ne']
    rw [hsum]
    have hden : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [one_div, inv_mul_cancel₀ hden]
  have hinv_lt : (Real.sqrt c)⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hc_gt)
  have hlt_root : Matrix.perronRoot (rfmMatrix n (c • optLambda n)) <
      Matrix.perronRoot (rfmMatrix n (optLambda n)) := by
    rw [perronRoot_rfmMatrix_smul hc_pos (optLambda n)]
    exact mul_lt_of_lt_one_left (optSigma_pos n) hinv_lt
  linarith [perronRoot_optLambda_le hμ_feas]

/-- Explicit componentwise spectral equation for `rfmMatrix n (optLambda n) *ᵥ optPerronVec n`
at row `i : Fin (n + 2)`. -/
theorem mulVec_rfmMatrix_optLambda_apply (n : ℕ) (i : Fin (n + 2)) :
    (if h : 0 < i.1 then
      (Real.sqrt (optLambda n ⟨i.1 - 1, by omega⟩))⁻¹ * optPerronVec n ⟨i.1 - 1, by omega⟩
      else 0) +
    (if h : i.1 + 1 < n + 2 then
      (Real.sqrt (optLambda n ⟨i.1, by omega⟩))⁻¹ * optPerronVec n ⟨i.1 + 1, h⟩
      else 0) =
    optSigma n * optPerronVec n i := by
  have hrow := congrFun (mulVec_rfmMatrix_optLambda n) i
  rwa [rfmMatrix_eq_omegaMatrix, omegaMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at hrow

/-- Boundary spectral equation at row `0`. -/
theorem mulVec_rfmMatrix_optLambda_apply_zero (n : ℕ) :
    (Real.sqrt (optLambda n 0))⁻¹ * optPerronVec n ⟨1, by omega⟩ =
      optSigma n * optPerronVec n 0 := by
  simpa using mulVec_rfmMatrix_optLambda_apply n 0

/-- Interior spectral equation at row `i : Fin (n + 2)` (`0 < i.1` and `i.1 < n + 1`). -/
theorem mulVec_rfmMatrix_optLambda_apply_interior {n : ℕ} {i : Fin (n + 2)}
    (hi0 : 0 < i.1) (hi1 : i.1 < n + 1) :
    (Real.sqrt (optLambda n ⟨i.1 - 1, by omega⟩))⁻¹ * optPerronVec n ⟨i.1 - 1, by omega⟩ +
      (Real.sqrt (optLambda n ⟨i.1, by omega⟩))⁻¹ * optPerronVec n ⟨i.1 + 1, by omega⟩ =
      optSigma n * optPerronVec n i := by
  have hi_lt : i.1 + 1 < n + 2 := by omega
  simpa [hi0, hi_lt] using mulVec_rfmMatrix_optLambda_apply n i

/-- Boundary spectral equation at row `n + 1`. -/
theorem mulVec_rfmMatrix_optLambda_apply_last (n : ℕ) :
    (Real.sqrt (optLambda n ⟨n, Nat.lt_succ_self n⟩))⁻¹ * optPerronVec n ⟨n, by omega⟩ =
      optSigma n * optPerronVec n ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ := by
  have h0 : 0 < (⟨n + 1, Nat.lt_succ_self (n + 1)⟩ : Fin (n + 2)).1 := by dsimp; omega
  have hnot : ¬ ((⟨n + 1, Nat.lt_succ_self (n + 1)⟩ : Fin (n + 2)).1 + 1 < n + 2) := by
    dsimp; omega
  simpa [h0, hnot] using mulVec_rfmMatrix_optLambda_apply n ⟨n + 1, Nat.lt_succ_self (n + 1)⟩

end ExistenceAndUniqueness

/-! ### 2. Reflection Symmetry of `optLambda` and `optPerronVec` -/

section ReflectionSymmetry

/-- Reindexing `rfmMatrix n lam` by `Fin.rev` reverses the rate vector `lam`. -/
theorem rfmMatrix_submatrix_rev (n : ℕ) (lam : Fin (n + 1) → ℝ) :
    (rfmMatrix n lam).submatrix Fin.rev Fin.rev = rfmMatrix n (lam ∘ Fin.rev) := by
  ext i j
  rw [Matrix.submatrix_apply]
  by_cases hij : i = j
  · subst hij; simp
  · by_cases h1 : i.1 + 1 = j.1
    · have hs := rfmMatrix_succ n (lam ∘ Fin.rev) ⟨i.1, by omega⟩
      rw [show (⟨i.1, by omega⟩ : Fin (n + 2)) = i from rfl,
        show (⟨i.1 + 1, by omega⟩ : Fin (n + 2)) = j from Fin.ext h1] at hs
      have hp := rfmMatrix_pred n lam (Fin.rev ⟨i.1, by omega⟩)
      rw [show (⟨(Fin.rev (⟨i.1, by omega⟩ : Fin (n + 1))).1 + 1, by omega⟩ : Fin (n + 2)) =
          Fin.rev i from Fin.ext (by simp; omega),
        show (⟨(Fin.rev (⟨i.1, by omega⟩ : Fin (n + 1))).1, by omega⟩ : Fin (n + 2)) =
          Fin.rev j from Fin.ext (by simp; omega)] at hp
      rw [hp, hs]; rfl
    · by_cases h2 : j.1 + 1 = i.1
      · have hp := rfmMatrix_pred n (lam ∘ Fin.rev) ⟨j.1, by omega⟩
        rw [show (⟨j.1 + 1, by omega⟩ : Fin (n + 2)) = i from Fin.ext h2,
          show (⟨j.1, by omega⟩ : Fin (n + 2)) = j from rfl] at hp
        have hs := rfmMatrix_succ n lam (Fin.rev ⟨j.1, by omega⟩)
        rw [show (⟨(Fin.rev (⟨j.1, by omega⟩ : Fin (n + 1))).1 + 1, by omega⟩ : Fin (n + 2)) =
            Fin.rev j from Fin.ext (by simp; omega),
          show (⟨(Fin.rev (⟨j.1, by omega⟩ : Fin (n + 1))).1, by omega⟩ : Fin (n + 2)) =
            Fin.rev i from Fin.ext (by simp; omega)] at hs
        rw [hs, hp]; rfl
      · have hrev_ne : Fin.rev i ≠ Fin.rev j := fun h ↦ hij (Fin.rev_injective h)
        have hrev1 : (Fin.rev i).1 + 1 ≠ (Fin.rev j).1 := by simp; omega
        have hrev2 : (Fin.rev j).1 + 1 ≠ (Fin.rev i).1 := by simp; omega
        rw [rfmMatrix_eq_zero_of_dist_gt_one n lam hrev_ne hrev1 hrev2,
          rfmMatrix_eq_zero_of_dist_gt_one n (lam ∘ Fin.rev) hij h1 h2]

private lemma mulVec_rfmMatrix_comp_rev (n : ℕ) (lam : Fin (n + 1) → ℝ) (v : Fin (n + 2) → ℝ) :
    rfmMatrix n (lam ∘ Fin.rev) *ᵥ (v ∘ Fin.rev) = (rfmMatrix n lam *ᵥ v) ∘ Fin.rev := by
  ext i
  rw [Function.comp_apply, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
  conv_rhs => rw [← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsub := congrArg (fun M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ ↦ M i j)
    (rfmMatrix_submatrix_rev n lam).symm
  rw [Matrix.submatrix_apply] at hsub
  simp [Fin.revPerm_apply, hsub]

/-- Invariance of `perronRoot (rfmMatrix n lam)` under reversing `lam`. -/
theorem perronRoot_rfmMatrix_comp_rev (n : ℕ) (lam : Fin (n + 1) → ℝ) (hlam : ∀ i, 0 < lam i) :
    Matrix.perronRoot (rfmMatrix n (lam ∘ Fin.rev)) = Matrix.perronRoot (rfmMatrix n lam) := by
  have hirr : (rfmMatrix n lam).IsIrreducible := isIrreducible_rfmMatrix hlam
  have hirr_rev : (rfmMatrix n (lam ∘ Fin.rev)).IsIrreducible :=
    isIrreducible_rfmMatrix fun i ↦ hlam i.rev
  let v := Matrix.perronVec (rfmMatrix n lam)
  have heig : rfmMatrix n (lam ∘ Fin.rev) *ᵥ (v ∘ Fin.rev) =
      Matrix.perronRoot (rfmMatrix n lam) • (v ∘ Fin.rev) := by
    rw [mulVec_rfmMatrix_comp_rev, Matrix.mulVec_perronVec hirr]; ext i; rfl
  exact Matrix.perronRoot_eq_of_isIrreducible_mulVec hirr_rev
    (perronRoot_rfmMatrix_pos hlam).le (fun j ↦ Matrix.perronVec_pos hirr j.rev) heig

/-- Reflection symmetry of the optimal rates: `optLambda n i.rev = optLambda n i`. -/
theorem optLambda_rev (n : ℕ) (i : Fin (n + 1)) : optLambda n i.rev = optLambda n i := by
  have hrev_feas : IsFeasibleLambda n (optLambda n ∘ Fin.rev) := by
    refine ⟨fun k ↦ optLambda_pos n k.rev, ?_⟩
    rw [← Equiv.sum_comp Fin.revPerm]
    simpa [Fin.revPerm_apply] using (optLambda_spec n).1.2
  have hrev_opt : IsOptimalLambda n (optLambda n ∘ Fin.rev) := by
    refine ⟨hrev_feas, fun μ hμ ↦ ?_⟩
    rw [perronRoot_rfmMatrix_comp_rev n (optLambda n) (optLambda_pos n)]
    exact perronRoot_optLambda_le hμ
  exact congrFun (optLambda_eq hrev_opt) i

/-- Index-subtraction form of reflection symmetry: `optLambda n ⟨n - i.1, _⟩ = optLambda n i`. -/
theorem optLambda_sub (n : ℕ) (i : Fin (n + 1)) :
    optLambda n ⟨n - i.1, by omega⟩ = optLambda n i := by
  rw [show (⟨n - i.1, by omega⟩ : Fin (n + 1)) = i.rev from Fin.ext (by simp [Fin.val_rev])]
  exact optLambda_rev n i

/-- Reflection symmetry of the normalized optimal Perron eigenvector:
`optPerronVec n i.rev = optPerronVec n i`. -/
theorem optPerronVec_rev (n : ℕ) (i : Fin (n + 2)) : optPerronVec n i.rev = optPerronVec n i := by
  have heig : rfmMatrix n (optLambda n) *ᵥ (optPerronVec n ∘ Fin.rev) =
      optSigma n • (optPerronVec n ∘ Fin.rev) := by
    have h := mulVec_rfmMatrix_comp_rev n (optLambda n) (optPerronVec n)
    rw [show optLambda n ∘ Fin.rev = optLambda n from funext (optLambda_rev n),
      mulVec_rfmMatrix_optLambda] at h
    rw [h]; ext k; rfl
  have hdot : (optPerronVec n ∘ Fin.rev) ⬝ᵥ (optPerronVec n ∘ Fin.rev) = 1 := by
    have h1 := optPerronVec_dotProduct_self n
    simp only [dotProduct] at h1 ⊢
    rw [← Equiv.sum_comp Fin.revPerm] at h1
    simpa [Fin.revPerm_apply] using h1
  have heq := Matrix.eq_perronVec_of_mulVec_eq_of_nonneg_norm
    (isIrreducible_rfmMatrix (optLambda_pos n)) (fun k ↦ (optPerronVec_pos n k.rev).le) hdot heig
  exact congrFun heq i

/-- Index-subtraction form of reflection symmetry for the Perron eigenvector:
`optPerronVec n ⟨n + 1 - i.1, _⟩ = optPerronVec n i`. -/
theorem optPerronVec_sub (n : ℕ) (i : Fin (n + 2)) :
    optPerronVec n ⟨n + 1 - i.1, by omega⟩ = optPerronVec n i := by
  rw [show (⟨n + 1 - i.1, by omega⟩ : Fin (n + 2)) = i.rev from Fin.ext (by simp [Fin.val_rev])]
  exact optPerronVec_rev n i

end ReflectionSymmetry

/-! ### 3. Sensitivities and the Lagrange Optimality Condition -/

section SensitivitiesAndLagrange

/-- Steady-state RFM production rate `R(λ) := (perronRoot (B(λ))) ^ (-2 : ℤ)`. -/
noncomputable def rfmRate (n : ℕ) (lam : Fin (n + 1) → ℝ) : ℝ :=
  (Matrix.perronRoot (rfmMatrix n lam)) ^ (-2 : ℤ)

/-- Definitional expansion of `rfmRate`. -/
theorem rfmRate_def (n : ℕ) (lam : Fin (n + 1) → ℝ) :
    rfmRate n lam = (Matrix.perronRoot (rfmMatrix n lam)) ^ (-2 : ℤ) := rfl

/-- Positivity of `rfmRate n lam` for strictly positive rate vectors `lam`. -/
theorem rfmRate_pos {n : ℕ} {lam : Fin (n + 1) → ℝ} (hlam : ∀ i, 0 < lam i) :
    0 < rfmRate n lam :=
  zpow_pos (perronRoot_rfmMatrix_pos hlam) (-2)

/-- First-order sensitivity `s_i(λ) = 2 * R(λ)^(3/2) * v_i * v_{i+1} * λ_i^(-3/2)` of the RFM
steady-state production rate with respect to the `i`-th transition rate. -/
noncomputable def rfmRateSensitivity (n : ℕ) (lam : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ :=
  (2 * (rfmRate n lam) ^ ((3 : ℝ) / 2) *
      Matrix.perronVec (rfmMatrix n lam) ⟨i.1, by omega⟩ *
      Matrix.perronVec (rfmMatrix n lam) ⟨i.1 + 1, by omega⟩) *
    (lam i) ^ (-(3 / 2 : ℝ))

/-- Definitional expansion of `rfmRateSensitivity`. -/
theorem rfmRateSensitivity_def (n : ℕ) (lam : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    rfmRateSensitivity n lam i =
      (2 * (rfmRate n lam) ^ ((3 : ℝ) / 2) *
          Matrix.perronVec (rfmMatrix n lam) ⟨i.1, by omega⟩ *
          Matrix.perronVec (rfmMatrix n lam) ⟨i.1 + 1, by omega⟩) *
        (lam i) ^ (-(3 / 2 : ℝ)) := rfl

/-- Positivity of `rfmRateSensitivity n lam i` for strictly positive rate vectors `lam`. -/
theorem rfmRateSensitivity_pos {n : ℕ} {lam : Fin (n + 1) → ℝ} (hlam : ∀ k, 0 < lam k)
    (i : Fin (n + 1)) : 0 < rfmRateSensitivity n lam i := by
  rw [rfmRateSensitivity_def]
  have hirr := isIrreducible_rfmMatrix hlam
  have hr := rfmRate_pos hlam
  have hv1 := Matrix.perronVec_pos hirr ⟨i.1, by omega⟩
  have hv2 := Matrix.perronVec_pos hirr ⟨i.1 + 1, by omega⟩
  have hrpow1 : 0 < (rfmRate n lam) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hr _
  have hrpow2 : 0 < (lam i) ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos (hlam i) _
  positivity

private lemma hasDerivAt_inv_sqrt_affine {a b : ℝ} (ha : 0 < a) :
    HasDerivAt (fun t : ℝ ↦ (Real.sqrt (a + t * b))⁻¹)
      (-(1 / 2 : ℝ) * b * a ^ (-(3 / 2 : ℝ))) 0 := by
  have hlin : HasDerivAt (fun t : ℝ ↦ a + t * b) b 0 := by
    simpa using ((hasDerivAt_id 0).mul_const b).const_add a
  have hsqrt0 : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (a + 0 * b))) (a + 0 * b) :=
    Real.hasDerivAt_sqrt (by simpa using ha.ne')
  have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (a + t * b))
      ((1 / (2 * Real.sqrt a)) * b) 0 := by
    have hcomp := hsqrt0.comp 0 hlin
    rw [zero_mul, add_zero] at hcomp
    exact hcomp
  have hinv := hsqrt.inv (by simpa using (Real.sqrt_pos.mpr ha).ne')
  have hval : (-((1 / (2 * Real.sqrt a)) * b)) / (Real.sqrt (a + 0 * b)) ^ 2 =
      -(1 / 2 : ℝ) * b * a ^ (-(3 / 2 : ℝ)) := by
    have hrpow : a ^ (-(3 / 2 : ℝ)) = (a * Real.sqrt a)⁻¹ := by
      rw [Real.rpow_neg ha.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add ha,
        Real.rpow_one, Real.sqrt_eq_rpow]
    have hs_ne : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
    have ha_ne : a ≠ 0 := ha.ne'
    rw [zero_mul, add_zero, hrpow, Real.sq_sqrt ha.le]
    field_simp
  rwa [hval] at hinv

private lemma contDiffAt_inv_sqrt_affine {a b : ℝ} (ha : 0 < a) :
    ContDiffAt ℝ 2 (fun t : ℝ ↦ (Real.sqrt (a + t * b))⁻¹) 0 := by
  have hlin : ContDiff ℝ 2 (fun t : ℝ ↦ a + t * b) :=
    contDiff_const.add (contDiff_id.mul contDiff_const)
  exact (hlin.contDiffAt.sqrt (by simpa using ha.ne')).inv
    (by simpa using (Real.sqrt_pos.mpr ha).ne')

/-- Directional derivative of `lam ↦ perronRoot (rfmMatrix n lam)` along `lam + t • d` at `0`. -/
theorem hasDerivAt_perronRoot_rfmMatrix_line {n : ℕ} {lam d : Fin (n + 1) → ℝ}
    (hlam : ∀ i, 0 < lam i) :
    HasDerivAt (fun t : ℝ ↦ Matrix.perronRoot (rfmMatrix n (lam + t • d)))
      (- ∑ i : Fin (n + 1), d i * Matrix.perronVec (rfmMatrix n lam) ⟨i.1, by omega⟩ *
        Matrix.perronVec (rfmMatrix n lam) ⟨i.1 + 1, by omega⟩ * (lam i) ^ (-(3 / 2 : ℝ))) 0 := by
  let E := EuclideanSpace ℝ (Fin (n + 2))
  let C : Fin (n + 1) → (E →L[ℝ] E) := fun i ↦
    Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin (n + 2)) (elementarySymTridiag n i)
  let L : ℝ → (E →L[ℝ] E) := fun t ↦
    Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin (n + 2)) (rfmMatrix n (lam + t • d))
  have hL_eq : ∀ t : ℝ, L t = ∑ i : Fin (n + 1), (Real.sqrt (lam i + t * d i))⁻¹ • C i := fun t ↦ by
    dsimp [L, C]
    rw [rfmMatrix_eq_omegaMatrix, omegaMatrix_eq_sum_smul, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul]; rfl
  let L' : E →L[ℝ] E :=
    ∑ i : Fin (n + 1), (-(1 / 2 : ℝ) * d i * (lam i) ^ (-(3 / 2 : ℝ))) • C i
  have hL_cd : ContDiffAt ℝ 2 L 0 := by
    rw [show L = fun t ↦ ∑ i : Fin (n + 1), (Real.sqrt (lam i + t * d i))⁻¹ • C i from
      funext hL_eq]
    exact ContDiffAt.sum fun i _ ↦ (contDiffAt_inv_sqrt_affine (hlam i)).smul contDiffAt_const
  have hL_deriv : HasDerivAt L L' 0 := by
    rw [show L = fun t ↦ ∑ i : Fin (n + 1), (Real.sqrt (lam i + t * d i))⁻¹ • C i from
      funext hL_eq]
    exact HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_inv_sqrt_affine (hlam i)).smul_const (C i)
  let hirr := isIrreducible_rfmMatrix hlam
  let lam₀ : ℝ := Matrix.perronRoot (rfmMatrix n lam)
  let v₀ : Fin (n + 2) → ℝ := Matrix.perronVec (rfmMatrix n lam)
  let h₀ : E := WithLp.toLp 2 v₀
  let ν₀ : E →L[ℝ] ℝ := innerSL ℝ h₀
  have hlam₀ : 0 < lam₀ := perronRoot_rfmMatrix_pos hlam
  have hL₀ : L 0 h₀ = lam₀ • h₀ := by
    change (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin (n + 2))
        (rfmMatrix n (lam + (0 : ℝ) • d))) (WithLp.toLp 2 v₀) = _
    rw [zero_smul, add_zero, Matrix.toEuclideanCLM_toLp, Matrix.mulVec_perronVec hirr]
    rfl
  have hνh : ν₀ h₀ = 1 := by
    change ⟪h₀, h₀⟫ = 1
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simpa [h₀] using Matrix.perronVec_dotProduct_self hirr
  have hνL : ν₀.comp (L 0) = lam₀ • ν₀ := by
    ext x
    change ⟪h₀, (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin (n + 2))
        (rfmMatrix n (lam + (0 : ℝ) • d))) x⟫ = lam₀ * ⟪h₀, x⟫
    rw [zero_smul, add_zero, Matrix.inner_toEuclideanCLM, Matrix.dotProduct_mulVec,
      Matrix.vecMul_perronVec hirr (isSymm_rfmMatrix n lam), smul_dotProduct, smul_eq_mul,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm x.ofLp]
    rfl
  let U : E →L[ℝ] E := lam₀⁻¹ • L 0 - ContinuousLinearMap.smulRight ν₀ h₀
  have hker : LinearMap.ker (1 - U).toLinearMap = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    change (1 - U) x = 0 at hx
    rw [sub_apply, one_apply_eq_self, sub_eq_zero] at hx
    have hx_eq : x = lam₀⁻¹ • L 0 x - (ν₀ x) • h₀ := by
      conv_lhs => rw [hx]
      rfl
    have hνx : ν₀ x = 0 := by
      have h1 := congrArg ν₀ hx_eq
      have hcomp : ν₀ (L 0 x) = lam₀ * ν₀ x := by
        simpa [ContinuousLinearMap.comp_apply, smul_eq_mul] using DFunLike.congr_fun hνL x
      rw [map_sub, map_smul, map_smul, hcomp, hνh, smul_eq_mul, smul_eq_mul, mul_one,
        ← mul_assoc, inv_mul_cancel₀ hlam₀.ne', one_mul, sub_self] at h1
      exact h1
    rw [hνx, zero_smul, sub_zero] at hx_eq
    have heig_x : rfmMatrix n lam *ᵥ x.ofLp = lam₀ • x.ofLp := by
      have hL0x : L 0 x = lam₀ • x := by
        have h1 := congrArg (fun y : E ↦ lam₀ • y) hx_eq
        simpa [smul_smul, mul_inv_cancel₀ hlam₀.ne'] using h1.symm
      have hof : (L 0 x).ofLp = rfmMatrix n lam *ᵥ x.ofLp := by
        change ((Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin (n + 2))
            (rfmMatrix n (lam + (0 : ℝ) • d))) x).ofLp = _
        rw [zero_smul, add_zero, Matrix.ofLp_toEuclideanCLM]
      rw [← hof, hL0x]; rfl
    obtain ⟨c, hc⟩ := Matrix.eq_smul_perronVec_of_mulVec_eq hirr heig_x
    have hx_smul : x = c • h₀ :=
      WithLp.ofLp_injective 2 (by rw [WithLp.ofLp_smul]; exact hc)
    have hc0 : c = 0 := by
      have h1 := congrArg ν₀ hx_smul
      rw [hνx, map_smul, hνh, smul_eq_mul, mul_one] at h1
      exact h1.symm
    rw [hx_smul, hc0, zero_smul]
  let e : E ≃ₗ[ℝ] E := LinearEquiv.ofInjectiveEndo (1 - U).toLinearMap
    (LinearMap.ker_eq_bot.mp hker)
  let Q : E →L[ℝ] E := e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hQr : (1 - U) * Q = 1 := ContinuousLinearMap.ext fun x ↦ e.apply_symm_apply x
  have hQl : Q * (1 - U) = 1 := ContinuousLinearMap.ext fun x ↦ e.symm_apply_apply x
  obtain ⟨h_br, lam_br, hh_cd, hlam_cd, hh_0, hlam_0, h_ev, _, _, hp'0, _⟩ :=
    Dynamics.exists_contDiffAt_simpleEigenvalue (n := 2) (le_refl 2) hL_cd hlam₀ hL₀ hνh hνL
      hQr hQl
  have hlam_diff : DifferentiableAt ℝ lam_br 0 := hlam_cd.differentiableAt (by norm_num)
  have hlam_deriv : HasDerivAt lam_br (ν₀ (L' h₀)) 0 := by
    have hlog_d : HasDerivAt (fun t ↦ Real.log (lam_br t)) (lam₀⁻¹ * deriv lam_br 0) 0 := by
      have hcomp := (Real.hasDerivAt_log (by rw [hlam_0]; exact hlam₀.ne')).comp 0
        hlam_diff.hasDerivAt
      rw [hlam_0] at hcomp
      exact hcomp
    have heq : lam₀⁻¹ * deriv lam_br 0 = lam₀⁻¹ * ν₀ ((deriv L 0) h₀) := by
      rw [← hlog_d.deriv, hp'0]
    have hd_eq : deriv lam_br 0 = ν₀ (L' h₀) := by
      rw [← hL_deriv.deriv]; exact mul_left_cancel₀ (inv_ne_zero hlam₀.ne') heq
    rw [← hd_eq]; exact hlam_diff.hasDerivAt
  have h_pos_ev : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ∀ j : Fin (n + 2), 0 < (h_br t).ofLp j := by
    rw [Filter.eventually_all]
    intro j
    exact ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) j).continuousAt.comp hh_cd.continuousAt).eventually
      (Ioi_mem_nhds (by simpa [hh_0, h₀] using Matrix.perronVec_pos hirr j))
  have hlam_pos_ev : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ∀ i : Fin (n + 1), 0 < (lam + t • d) i := by
    rw [Filter.eventually_all]
    intro i
    exact (continuousAt_const.add (continuousAt_id.mul continuousAt_const)).eventually
      (Ioi_mem_nhds (by simpa using hlam i))
  have hroot_ev : (fun t ↦ Matrix.perronRoot (rfmMatrix n (lam + t • d))) =ᶠ[𝓝 0] lam_br := by
    filter_upwards [h_ev, h_pos_ev, hlam_pos_ev] with t ⟨htL, _, htlam⟩ htv htp
    have ht_eig : rfmMatrix n (lam + t • d) *ᵥ (h_br t).ofLp = lam_br t • (h_br t).ofLp := by
      have h1 := congrArg WithLp.ofLp htL
      change ((Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin (n + 2))
          (rfmMatrix n (lam + t • d))) (h_br t)).ofLp = (lam_br t • h_br t).ofLp at h1
      rwa [Matrix.ofLp_toEuclideanCLM, WithLp.ofLp_smul] at h1
    exact Matrix.perronRoot_eq_of_isIrreducible_mulVec (isIrreducible_rfmMatrix htp)
      htlam.le htv ht_eig
  have hval : ν₀ (L' h₀) = - ∑ i : Fin (n + 1), d i * v₀ ⟨i.1, by omega⟩ *
      v₀ ⟨i.1 + 1, by omega⟩ * (lam i) ^ (-(3 / 2 : ℝ)) := by
    have hinner_C : ∀ i : Fin (n + 1),
        ⟪h₀, C i h₀⟫ = 2 * v₀ ⟨i.1, by omega⟩ * v₀ ⟨i.1 + 1, by omega⟩ := fun i ↦ by
      change ⟪h₀, (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin (n + 2))
          (elementarySymTridiag n i)) h₀⟫ = _
      rw [Matrix.inner_toEuclideanCLM]
      change v₀ ⬝ᵥ (elementarySymTridiag n i *ᵥ v₀) = _
      rw [show elementarySymTridiag n i = omegaMatrix n (Pi.single i 1) from rfl,
        dotProduct_omegaMatrix_mulVec, Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [hki]
      · intro hnm; exact absurd (Finset.mem_univ i) hnm
    change ⟪h₀, L' h₀⟫ = _
    dsimp [L']
    simp only [sum_apply, FunLike.coe_smul, Pi.smul_apply, inner_sum,
      inner_smul_right, hinner_C]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [← hval]
  exact hlam_deriv.congr_of_eventuallyEq hroot_ev

/-- Directional derivative of `lam ↦ rfmRate n lam` along `lam + t • d` at `0`. -/
theorem hasDerivAt_rfmRate_line {n : ℕ} {lam d : Fin (n + 1) → ℝ} (hlam : ∀ i, 0 < lam i) :
    HasDerivAt (fun t : ℝ ↦ rfmRate n (lam + t • d))
      (∑ i : Fin (n + 1), d i * rfmRateSensitivity n lam i) 0 := by
  have hroot := hasDerivAt_perronRoot_rfmMatrix_line (d := d) hlam
  set σ₀ : ℝ := Matrix.perronRoot (rfmMatrix n lam)
  have hσ₀ : 0 < σ₀ := perronRoot_rfmMatrix_pos hlam
  have hroot0 : Matrix.perronRoot (rfmMatrix n (lam + (0 : ℝ) • d)) = σ₀ := by simp [σ₀]
  have hzpow : HasDerivAt (fun x : ℝ ↦ x ^ (-2 : ℤ))
      ((-2 : ℝ) * σ₀ ^ (-2 - 1 : ℤ)) (Matrix.perronRoot (rfmMatrix n (lam + (0 : ℝ) • d))) := by
    rw [hroot0]; simpa using hasDerivAt_zpow (-2) σ₀ (Or.inl hσ₀.ne')
  have hcomp := hzpow.comp 0 hroot
  have hpow_eq : σ₀ ^ (-2 - 1 : ℤ) = (rfmRate n lam) ^ ((3 : ℝ) / 2) := by
    rw [rfmRate_def, show (-2 - 1 : ℤ) = (-3 : ℤ) by norm_num,
      ← Real.rpow_intCast σ₀ (-3), ← Real.rpow_intCast σ₀ (-2), ← Real.rpow_mul hσ₀.le]
    norm_num
  have hval : ((-2 : ℝ) * σ₀ ^ (-2 - 1 : ℤ)) * (- ∑ i : Fin (n + 1), d i *
        Matrix.perronVec (rfmMatrix n lam) ⟨i.1, by omega⟩ *
        Matrix.perronVec (rfmMatrix n lam) ⟨i.1 + 1, by omega⟩ * (lam i) ^ (-(3 / 2 : ℝ))) =
      ∑ i : Fin (n + 1), d i * rfmRateSensitivity n lam i := by
    rw [hpow_eq, show (-2 : ℝ) * (rfmRate n lam) ^ ((3 : ℝ) / 2) * (- ∑ i : Fin (n + 1),
          d i * Matrix.perronVec (rfmMatrix n lam) ⟨i.1, by omega⟩ *
            Matrix.perronVec (rfmMatrix n lam) ⟨i.1 + 1, by omega⟩ * (lam i) ^ (-(3 / 2 : ℝ))) =
        (2 * (rfmRate n lam) ^ ((3 : ℝ) / 2)) * ∑ i : Fin (n + 1),
          d i * Matrix.perronVec (rfmMatrix n lam) ⟨i.1, by omega⟩ *
            Matrix.perronVec (rfmMatrix n lam) ⟨i.1 + 1, by omega⟩ *
            (lam i) ^ (-(3 / 2 : ℝ)) by ring,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [rfmRateSensitivity_def]
    ring
  rw [hval] at hcomp
  rw [show (fun t : ℝ ↦ rfmRate n (lam + t • d)) =
      (fun x : ℝ ↦ x ^ (-2 : ℤ)) ∘ (fun t : ℝ ↦ Matrix.perronRoot (rfmMatrix n (lam + t • d)))
      from rfl]
  exact hcomp

/-- Coordinate partial derivative of `rfmRate n` at `lam` in direction `Pi.single i 1`. -/
theorem hasDerivAt_rfmRate_coord {n : ℕ} {lam : Fin (n + 1) → ℝ} (hlam : ∀ k, 0 < lam k)
    (i : Fin (n + 1)) :
    HasDerivAt (fun t : ℝ ↦ rfmRate n (lam + t • Pi.single i (1 : ℝ)))
      (rfmRateSensitivity n lam i) 0 := by
  have h := hasDerivAt_rfmRate_line (d := Pi.single i (1 : ℝ)) hlam
  have hsum : (∑ k : Fin (n + 1), (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ) k *
      rfmRateSensitivity n lam k) = rfmRateSensitivity n lam i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [hki]
    · intro hnm; exact absurd (Finset.mem_univ i) hnm
  rwa [hsum] at h

/-- Derivative formula
`deriv (fun t ↦ rfmRate n (lam + t • Pi.single i 1)) 0 = rfmRateSensitivity n lam i`. -/
theorem deriv_rfmRate_coord_eq_sensitivity {n : ℕ} {lam : Fin (n + 1) → ℝ} (hlam : ∀ k, 0 < lam k)
    (i : Fin (n + 1)) :
    deriv (fun t : ℝ ↦ rfmRate n (lam + t • Pi.single i (1 : ℝ))) 0 =
      rfmRateSensitivity n lam i :=
  (hasDerivAt_rfmRate_coord hlam i).deriv

/-- Lagrange optimality condition: at the optimal rate vector `optLambda n`, all sensitivities
`rfmRateSensitivity n (optLambda n) i` are equal. -/
theorem rfmRateSensitivity_optLambda_eq (n : ℕ) (i j : Fin (n + 1)) :
    rfmRateSensitivity n (optLambda n) i = rfmRateSensitivity n (optLambda n) j := by
  let d : Fin (n + 1) → ℝ := Pi.single i 1 - Pi.single j 1
  have hpos_ev : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ∀ k : Fin (n + 1), 0 < (optLambda n + t • d) k := by
    rw [Filter.eventually_all]
    intro k
    exact (continuousAt_const.add (continuousAt_id.mul continuousAt_const)).eventually
      (Ioi_mem_nhds (by simpa using optLambda_pos n k))
  have hsum_d : ∑ k : Fin (n + 1), d k = 0 := by
    simp [d, Pi.sub_apply, Finset.sum_sub_distrib, Pi.single_apply]
  have hmin : IsLocalMin (fun t : ℝ ↦ Matrix.perronRoot (rfmMatrix n (optLambda n + t • d))) 0 := by
    rw [IsLocalMin]
    change ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
      Matrix.perronRoot (rfmMatrix n (optLambda n + (0 : ℝ) • d)) ≤
        Matrix.perronRoot (rfmMatrix n (optLambda n + t • d))
    rw [zero_smul, add_zero]
    filter_upwards [hpos_ev] with t ht
    refine perronRoot_optLambda_le ⟨ht, ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hsum_d, mul_zero, add_zero]
    exact (optLambda_spec n).1.2
  have h0 := hmin.hasDerivAt_eq_zero
    (hasDerivAt_perronRoot_rfmMatrix_line (d := d) (optLambda_pos n))
  let g : Fin (n + 1) → ℝ := fun k ↦
    Matrix.perronVec (rfmMatrix n (optLambda n)) ⟨k.1, by omega⟩ *
      Matrix.perronVec (rfmMatrix n (optLambda n)) ⟨k.1 + 1, by omega⟩ *
      (optLambda n k) ^ (-(3 / 2 : ℝ))
  have hsum_g : (- ∑ k : Fin (n + 1), d k * Matrix.perronVec (rfmMatrix n (optLambda n))
        ⟨k.1, by omega⟩ * Matrix.perronVec (rfmMatrix n (optLambda n)) ⟨k.1 + 1, by omega⟩ *
        (optLambda n k) ^ (-(3 / 2 : ℝ))) = -(g i - g j) := by
    have hterm : ∀ k : Fin (n + 1),
        d k * Matrix.perronVec (rfmMatrix n (optLambda n)) ⟨k.1, by omega⟩ *
            Matrix.perronVec (rfmMatrix n (optLambda n)) ⟨k.1 + 1, by omega⟩ *
            (optLambda n k) ^ (-(3 / 2 : ℝ)) =
          (if k = i then g k else 0) - (if k = j then g k else 0) := fun k ↦ by
      simp only [d, g, Pi.sub_apply, Pi.single_apply]
      split_ifs <;> ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ]
    simp
  have hmul_eq : g i = g j := sub_eq_zero.mp (neg_eq_zero.mp (hsum_g ▸ h0))
  simp only [rfmRateSensitivity_def]
  calc (2 * rfmRate n (optLambda n) ^ ((3 : ℝ) / 2) *
          Matrix.perronVec (rfmMatrix n (optLambda n)) ⟨i.1, by omega⟩ *
          Matrix.perronVec (rfmMatrix n (optLambda n)) ⟨i.1 + 1, by omega⟩) *
        (optLambda n i) ^ (-(3 / 2 : ℝ))
      = (2 * rfmRate n (optLambda n) ^ ((3 : ℝ) / 2)) * g i := by dsimp [g]; ring
    _ = (2 * rfmRate n (optLambda n) ^ ((3 : ℝ) / 2)) * g j := by rw [hmul_eq]
    _ = (2 * rfmRate n (optLambda n) ^ ((3 : ℝ) / 2) *
          Matrix.perronVec (rfmMatrix n (optLambda n)) ⟨j.1, by omega⟩ *
          Matrix.perronVec (rfmMatrix n (optLambda n)) ⟨j.1 + 1, by omega⟩) *
        (optLambda n j) ^ (-(3 / 2 : ℝ)) := by dsimp [g]; ring

end SensitivitiesAndLagrange

/-! ### 4. Non-Optimality of `1_{n+1}` and `tildeLambda`, `n = 1`, and Cyclic Minimizer -/

section NonOptimalityAndBenchmarks

/-- For `2 ≤ n`, the uniform all-ones vector `allOnesVec (n + 1)` is not optimal. -/
theorem allOnes_not_isOptimalLambda {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsOptimalLambda n (allOnesVec (n + 1)) := by
  intro hopt
  have hlag := rfmRateSensitivity_optLambda_eq n 0 ⟨1, by omega⟩
  rw [← optLambda_eq hopt] at hlag
  let lam := allOnesVec (n + 1)
  let v := Matrix.perronVec (rfmMatrix n lam)
  let θ : ℝ := Real.pi / ((n : ℝ) + 3)
  have hθ_pos : 0 < θ := by dsimp [θ]; positivity
  have hθ_lt_quarter : θ < Real.pi / 4 := by
    dsimp [θ]
    refine div_lt_div_of_pos_left Real.pi_pos (by norm_num) ?_
    have hn_r : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])
  have hcos_pos : 0 < Real.cos (2 * θ) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsin3_eq : Real.sin (3 * θ) = Real.sin θ * (1 + 2 * Real.cos (2 * θ)) := by
    rw [show 3 * θ = 2 * θ + θ by ring, Real.sin_add, Real.sin_two_mul]
    have hsc : Real.cos θ ^ 2 = (Real.cos (2 * θ) + 1) / 2 := by rw [Real.cos_two_mul]; ring
    nlinarith
  have hsin_lt : Real.sin θ < Real.sin (3 * θ) := by rw [hsin3_eq]; nlinarith
  have hv0 : v ⟨0, by omega⟩ = Real.sqrt (2 / ((n : ℝ) + 3)) * Real.sin θ := by
    simpa [v, lam, θ] using perronVec_rfmMatrix_allOnes n ⟨0, by omega⟩
  have hv2 : v ⟨2, by omega⟩ = Real.sqrt (2 / ((n : ℝ) + 3)) * Real.sin (3 * θ) := by
    have h := perronVec_rfmMatrix_allOnes n ⟨2, by omega⟩
    rw [show (((⟨2, by omega⟩ : Fin (n + 2)).1 + 1 : ℝ) * Real.pi / ((n : ℝ) + 3)) = 3 * θ by
      dsimp [θ]; ring] at h
    exact h
  have hv1_pos : 0 < v ⟨1, by omega⟩ :=
    Matrix.perronVec_pos (isIrreducible_rfmMatrix fun _ ↦ zero_lt_one) ⟨1, by omega⟩
  have hv0_lt_hv2 : v ⟨0, by omega⟩ < v ⟨2, by omega⟩ := by
    rw [hv0, hv2]; exact mul_lt_mul_of_pos_left hsin_lt (by positivity)
  have hr_pos : 0 < 2 * (rfmRate n lam) ^ ((3 : ℝ) / 2) :=
    mul_pos two_pos (Real.rpow_pos_of_pos (rfmRate_pos fun _ ↦ zero_lt_one) _)
  have hs0_lt_hs1 : rfmRateSensitivity n lam 0 < rfmRateSensitivity n lam ⟨1, by omega⟩ := by
    rw [rfmRateSensitivity_def, rfmRateSensitivity_def]
    have hlam0 : (lam 0) ^ (-(3 / 2 : ℝ)) = 1 := by simp [lam, allOnesVec_apply]
    have hlam1 : (lam ⟨1, by omega⟩) ^ (-(3 / 2 : ℝ)) = 1 := by simp [lam, allOnesVec_apply]
    rw [hlam0, hlam1, mul_one, mul_one]
    change 2 * rfmRate n lam ^ ((3 : ℝ) / 2) * v ⟨0, by omega⟩ * v ⟨1, by omega⟩ <
      2 * rfmRate n lam ^ ((3 : ℝ) / 2) * v ⟨1, by omega⟩ * v ⟨2, by omega⟩
    have hprod1 : v ⟨0, by omega⟩ * v ⟨1, by omega⟩ < v ⟨1, by omega⟩ * v ⟨2, by omega⟩ := by
      rw [mul_comm (v ⟨1, by omega⟩) (v ⟨2, by omega⟩)]
      exact mul_lt_mul_of_pos_right hv0_lt_hv2 hv1_pos
    simpa [mul_assoc] using mul_lt_mul_of_pos_left hprod1 hr_pos
  exact hs0_lt_hs1.ne hlag

private lemma rfmRateSensitivity_tildeLambda_zero_eq_two_mul_one {n : ℕ} (hn : 2 ≤ n) :
    rfmRateSensitivity n (tildeLambda n) 0 =
      2 * rfmRateSensitivity n (tildeLambda n) ⟨1, by omega⟩ := by
  have hvec : Matrix.perronVec (rfmMatrix n (tildeLambda n)) = tildePerronVec n :=
    perronVec_rfmMatrix_tildeLambda (by omega)
  let S : ℝ := (Real.sqrt (2 * ((n : ℝ) + 1)))⁻¹
  let c : ℝ := ((n : ℝ) + 1) / n
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hv0 : tildePerronVec n ⟨0, by omega⟩ = S := by simp [tildePerronVec_apply, S]
  have hv1 : tildePerronVec n ⟨1, by omega⟩ = S * Real.sqrt 2 := by
    rw [tildePerronVec_apply, ite_eq_right_iff.mpr fun h ↦ absurd h
      (not_or.mpr ⟨by simp, by simp; omega⟩)]
  have hv2 : tildePerronVec n ⟨2, by omega⟩ = S * Real.sqrt 2 := by
    rw [tildePerronVec_apply, ite_eq_right_iff.mpr fun h ↦ absurd h
      (not_or.mpr ⟨by simp, by simp; omega⟩)]
  have hlam0 : tildeLambda n 0 = c * (1 / 2) := by simp [tildeLambda_apply, c]
  have hlam1 : tildeLambda n ⟨1, by omega⟩ = c := by
    rw [tildeLambda_apply, ite_eq_right_iff.mpr fun h ↦ absurd h
      (not_or.mpr ⟨by simp, by simp; omega⟩), mul_one]
  have hrpow0 : (c * (1 / 2 : ℝ)) ^ (-(3 / 2 : ℝ)) = c ^ (-(3 / 2 : ℝ)) * (2 * Real.sqrt 2) := by
    rw [Real.mul_rpow hc_pos.le (by norm_num)]
    have hhalf : (1 / 2 : ℝ) ^ (-(3 / 2 : ℝ)) = 2 * Real.sqrt 2 := by
      rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv,
        show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
        Real.rpow_one, Real.sqrt_eq_rpow]
    rw [hhalf]
  rw [rfmRateSensitivity_def, rfmRateSensitivity_def, hvec]
  change (2 * rfmRate n (tildeLambda n) ^ ((3 : ℝ) / 2) *
      tildePerronVec n ⟨0, by omega⟩ * tildePerronVec n ⟨1, by omega⟩) *
      (tildeLambda n 0) ^ (-(3 / 2 : ℝ)) =
    2 * ((2 * rfmRate n (tildeLambda n) ^ ((3 : ℝ) / 2) *
      tildePerronVec n ⟨1, by omega⟩ * tildePerronVec n ⟨2, by omega⟩) *
      (tildeLambda n ⟨1, by omega⟩) ^ (-(3 / 2 : ℝ)))
  rw [hv0, hv1, hv2, hlam0, hlam1, hrpow0]
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  calc (2 * rfmRate n (tildeLambda n) ^ ((3 : ℝ) / 2) * S * (S * Real.sqrt 2)) *
        (c ^ (-(3 / 2 : ℝ)) * (2 * Real.sqrt 2))
      = 2 * (2 * rfmRate n (tildeLambda n) ^ ((3 : ℝ) / 2) * S * S * c ^ (-(3 / 2 : ℝ))) *
          (Real.sqrt 2 * Real.sqrt 2) := by ring
    _ = 2 * ((2 * rfmRate n (tildeLambda n) ^ ((3 : ℝ) / 2) * S * S * c ^ (-(3 / 2 : ℝ))) *
          (Real.sqrt 2 * Real.sqrt 2)) := by rw [hsq2]; ring
    _ = _ := by ring

/-- For `2 ≤ n`, the boundary-halved vector `tildeLambda n` is not optimal. -/
theorem tildeLambda_not_isOptimalLambda {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsOptimalLambda n (tildeLambda n) := by
  intro hopt
  have hlag := rfmRateSensitivity_optLambda_eq n 0 ⟨1, by omega⟩
  rw [← optLambda_eq hopt, rfmRateSensitivity_tildeLambda_zero_eq_two_mul_one hn] at hlag
  have hs1 : 0 < rfmRateSensitivity n (tildeLambda n) ⟨1, by omega⟩ :=
    rfmRateSensitivity_pos (tildeLambda_pos (by omega)) ⟨1, by omega⟩
  linarith

/-- Strict upper bound `optSigma n < 2 * √(n / (n + 1))` for `2 ≤ n`. -/
theorem optSigma_lt_tildeSigma {n : ℕ} (hn : 2 ≤ n) :
    optSigma n < 2 * Real.sqrt ((n : ℝ) / (n + 1)) := by
  have hn1 : 1 ≤ n := by omega
  have hfeas : IsFeasibleLambda n (tildeLambda n) := isFeasibleLambda_tildeLambda hn1
  have hle : optSigma n ≤ 2 * Real.sqrt ((n : ℝ) / (n + 1)) := by
    simpa [perronRoot_rfmMatrix_tildeLambda hn1] using optSigma_le hfeas
  refine hle.lt_of_ne fun heq ↦ tildeLambda_not_isOptimalLambda hn ?_
  refine ⟨hfeas, fun μ hμ ↦ ?_⟩
  rw [perronRoot_rfmMatrix_tildeLambda hn1, ← heq, optSigma_def]
  exact perronRoot_optLambda_le hμ

/-- Strict upper bound `optSigma n < 2 * cos (π / (n + 3))` for `2 ≤ n`. -/
theorem optSigma_lt_allOnes {n : ℕ} (hn : 2 ≤ n) :
    optSigma n < 2 * Real.cos (Real.pi / (n + 3)) := by
  have hfeas : IsFeasibleLambda n (allOnesVec (n + 1)) := isFeasibleLambda_allOnes n
  have hle : optSigma n ≤ 2 * Real.cos (Real.pi / (n + 3)) := by
    simpa [perronRoot_rfmMatrix_allOnes n] using optSigma_le hfeas
  refine hle.lt_of_ne fun heq ↦ allOnes_not_isOptimalLambda hn ?_
  refine ⟨hfeas, fun μ hμ ↦ ?_⟩
  rw [perronRoot_rfmMatrix_allOnes n, ← heq, optSigma_def]
  exact perronRoot_optLambda_le hμ

/-- Strict lower bound `(n + 1) / (4 * n) < rfmRate n (optLambda n)` on the optimal production
rate for `2 ≤ n`. -/
theorem tildeRate_lt_optRate {n : ℕ} (hn : 2 ≤ n) :
    ((n : ℝ) + 1) / (4 * n) < rfmRate n (optLambda n) := by
  have hnn : 0 ≤ 2 * Real.sqrt ((n : ℝ) / (n + 1)) := by positivity
  have hsq : optSigma n ^ 2 < (2 * Real.sqrt ((n : ℝ) / (n + 1))) ^ 2 :=
    sq_lt_sq' (by linarith [optSigma_pos n]) (optSigma_lt_tildeSigma hn)
  have hval : (2 * Real.sqrt ((n : ℝ) / (n + 1))) ^ 2 = (4 * (n : ℝ)) / ((n : ℝ) + 1) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  rw [hval] at hsq
  have hinv := inv_strictAnti₀ (sq_pos_of_pos (optSigma_pos n)) hsq
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hleft : ((4 * (n : ℝ)) / ((n : ℝ) + 1))⁻¹ = ((n : ℝ) + 1) / (4 * n) := by field_simp
  have hright : (optSigma n ^ 2)⁻¹ = rfmRate n (optLambda n) := by
    rw [rfmRate_def, optSigma_def, _root_.zpow_neg, show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast]
  rwa [hleft, hright] at hinv

/-- Exact Perron root formula for `n = 1`:
`perronRoot (rfmMatrix 1 lam) = √((lam 0)⁻¹ + (lam 1)⁻¹)` when `∀ i, 0 < lam i`. -/
theorem perronRoot_rfmMatrix_one {lam : Fin 2 → ℝ} (hlam : ∀ i, 0 < lam i) :
    Matrix.perronRoot (rfmMatrix 1 lam) = Real.sqrt ((lam 0)⁻¹ + (lam 1)⁻¹) := by
  let a : ℝ := (Real.sqrt (lam 0))⁻¹
  let b : ℝ := (Real.sqrt (lam 1))⁻¹
  let r : ℝ := Real.sqrt ((lam 0)⁻¹ + (lam 1)⁻¹)
  have hab_sq : a ^ 2 + b ^ 2 = (lam 0)⁻¹ + (lam 1)⁻¹ := by
    dsimp [a, b]; rw [inv_pow, inv_pow, Real.sq_sqrt (hlam 0).le, Real.sq_sqrt (hlam 1).le]
  let v : Fin 3 → ℝ := fun i ↦ if i = 0 then a else if i = 1 then r else b
  have hv_pos : ∀ i : Fin 3, 0 < v i := fun i ↦ by
    fin_cases i
    · exact inv_pos.mpr (Real.sqrt_pos.mpr (hlam 0))
    · exact Real.sqrt_pos.mpr (add_pos (inv_pos.mpr (hlam 0)) (inv_pos.mpr (hlam 1)))
    · exact inv_pos.mpr (Real.sqrt_pos.mpr (hlam 1))
  have heig : rfmMatrix 1 lam *ᵥ v = r • v := by
    ext i
    rw [rfmMatrix_eq_omegaMatrix, omegaMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]
    fin_cases i
    · change 0 + (Real.sqrt (lam 0))⁻¹ * v 1 = r * v 0; simp [v, a, mul_comm]
    · have hsq_r : r * r = (lam 0)⁻¹ + (lam 1)⁻¹ :=
        Real.mul_self_sqrt (add_pos (inv_pos.mpr (hlam 0)) (inv_pos.mpr (hlam 1))).le
      change (Real.sqrt (lam 0))⁻¹ * v 0 + (Real.sqrt (lam 1))⁻¹ * v 2 = r * v 1
      simp only [v, Fin.reduceEq, ↓reduceIte]
      change a * a + b * b = r * r
      rw [← sq, ← sq, hab_sq, hsq_r]
    · change (Real.sqrt (lam 1))⁻¹ * v 1 + 0 = r * v 2; simp [v, b, mul_comm]
  exact Matrix.perronRoot_eq_of_isIrreducible_mulVec (isIrreducible_rfmMatrix hlam)
    (Real.sqrt_nonneg _) hv_pos heig

/-- Exact optimal rate vector for `n = 1`: `optLambda 1 = allOnesVec 2`. -/
theorem optLambda_one_eq : optLambda 1 = allOnesVec 2 := by
  have hopt : IsOptimalLambda 1 (allOnesVec 2) := by
    refine ⟨isFeasibleLambda_allOnes 1, fun μ hμ ↦ ?_⟩
    have h1 := perronRoot_rfmMatrix_one (lam := allOnesVec 2) fun _ ↦ zero_lt_one
    have h2 := perronRoot_rfmMatrix_one (lam := μ) hμ.1
    rw [h1, h2]
    refine Real.sqrt_le_sqrt ?_
    have h0 : 0 < μ 0 := hμ.1 0
    have h1' : 0 < μ 1 := hμ.1 1
    have hsum : μ 0 + μ 1 ≤ 2 := by
      have h : μ 0 + μ 1 ≤ 1 + 1 := by simpa [Fin.sum_univ_two] using hμ.sum_le
      linarith
    have hsq : 0 ≤ (μ 0 - μ 1) ^ 2 := sq_nonneg _
    have hprod : 0 < μ 0 * μ 1 := mul_pos h0 h1'
    have hle_div : 2 ≤ (μ 0)⁻¹ + (μ 1)⁻¹ := by
      rw [show (μ 0)⁻¹ + (μ 1)⁻¹ = (μ 0 + μ 1) / (μ 0 * μ 1) by field_simp; ring,
        le_div_iff₀ hprod]
      nlinarith
    simpa [allOnesVec_apply, one_add_one_eq_two] using hle_div
  exact (optLambda_eq hopt).symm

/-- Exact minimal Perron root for `n = 1`: `optSigma 1 = √2`. -/
theorem optSigma_one_eq : optSigma 1 = Real.sqrt 2 := by
  have h1 := perronRoot_rfmMatrix_one (lam := allOnesVec 2) fun _ ↦ zero_lt_one
  rw [optSigma_def, optLambda_one_eq, h1]
  norm_num [allOnesVec_apply]

/-- Exact optimal RFM production rate for `n = 1`: `rfmRate 1 (optLambda 1) = 1 / 2`. -/
theorem rfmRate_optLambda_one_eq : rfmRate 1 (optLambda 1) = 1 / 2 := by
  rw [rfmRate_def, ← optSigma_def, optSigma_one_eq, _root_.zpow_neg, zpow_two,
    Real.mul_self_sqrt (by norm_num)]
  norm_num

private lemma cyclicRfmMatrix_mulVec_allOnes {n : ℕ} (hn : 1 ≤ n) (lam : Fin (n + 2) → ℝ)
    (i : Fin (n + 2)) :
    (cyclicRfmMatrix n lam *ᵥ allOnesVec (n + 2)) i =
      (Real.sqrt (lam ⟨(i.1 + (n + 2) - 1) % (n + 2), Nat.mod_lt _ (by omega)⟩))⁻¹ +
        (Real.sqrt (lam i))⁻¹ := by
  let N := n + 2
  let prv : Fin (n + 2) → Fin (n + 2) :=
    fun k ↦ ⟨(k.1 + (n + 2) - 1) % (n + 2), Nat.mod_lt _ (by omega)⟩
  let nxt : Fin (n + 2) → Fin (n + 2) :=
    fun k ↦ ⟨(k.1 + 1) % (n + 2), Nat.mod_lt _ (by omega)⟩
  have hprv_succ : ((prv i).1 + 1) % (n + 2) = i.1 := by
    dsimp [prv]
    rw [Nat.mod_add_mod, show i.1 + (n + 1) + 1 = i.1 + (n + 2) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt i.2]
  have hne_pn : prv i ≠ nxt i := by
    intro h
    have hv : (i.1 + (n + 1)) % (n + 2) = (i.1 + 1) % (n + 2) := by
      simpa [prv, nxt, show i.1 + (n + 2) - 1 = i.1 + (n + 1) by omega] using congrArg Fin.val h
    by_cases hi0 : i.1 = 0
    · rw [hi0, zero_add, zero_add, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at hv
      omega
    · by_cases hi1 : i.1 + 1 < n + 2
      · rw [show i.1 + (n + 1) = (n + 2) + (i.1 - 1) by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hi1] at hv
        omega
      · rw [show i.1 + 1 = n + 2 by omega, Nat.mod_self,
          show i.1 + (n + 1) = (n + 2) + (i.1 - 1) by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega)] at hv
        omega
  rw [Matrix.mulVec, dotProduct]
  have hsplit : ∑ j : Fin (n + 2), cyclicRfmMatrix n lam i j * allOnesVec (n + 2) j =
      ∑ j ∈ ({prv i, nxt i} : Finset (Fin (n + 2))),
        cyclicRfmMatrix n lam i j * allOnesVec (n + 2) j := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
    have hjp : j ≠ prv i := fun h ↦ hj (by simp [h])
    have hjn : j ≠ nxt i := fun h ↦ hj (by simp [h])
    by_cases hij : i = j
    · subst hij
      change cyclicRfmMatrix n lam i i * allOnesVec (n + 2) i = 0
      rw [cyclicRfmMatrix_apply_self, zero_mul]
    · have h1 : (i.1 + 1) % (n + 2) ≠ j.1 := fun h ↦ hjn (Fin.ext h.symm)
      have h2 : (j.1 + 1) % (n + 2) ≠ i.1 := fun h ↦ hjp <| by
        apply Fin.ext; dsimp [prv]
        have hmod := congrArg (fun x ↦ (x + (n + 1)) % (n + 2)) h
        rw [Nat.mod_add_mod, show j.1 + 1 + (n + 1) = j.1 + (n + 2) by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt j.2, show i.1 + (n + 1) = i.1 + (n + 2) - 1 by omega] at hmod
        exact hmod
      have hzero : cyclicRfmMatrix n lam i j = 0 := by
        rw [cyclicRfmMatrix_def]
        exact Matrix.periodicSymTridiag_eq_zero_of_not_adj 0 _ hij h1 h2
      rw [hzero, zero_mul]
  rw [hsplit, Finset.sum_pair hne_pn, allOnesVec_apply, allOnesVec_apply, mul_one, mul_one]
  have hp_entry : cyclicRfmMatrix n lam i (prv i) = (Real.sqrt (lam (prv i)))⁻¹ := by
    have h := cyclicRfmMatrix_apply_pred_mod hn lam (prv i)
    rwa [show (⟨((prv i).1 + 1) % (n + 2), Nat.mod_lt _ (by omega)⟩ : Fin (n + 2)) = i from
      Fin.ext hprv_succ] at h
  have hn_entry : cyclicRfmMatrix n lam i (nxt i) = (Real.sqrt (lam i))⁻¹ := by
    simpa [nxt] using cyclicRfmMatrix_apply_succ_mod hn lam i
  rw [hp_entry, hn_entry]

/-- For `1 ≤ n`, the Perron root of the cyclic all-ones matrix
`cyclicRfmMatrix n (allOnesVec (n + 2))` equals `2`. -/
theorem perronRoot_cyclicRfmMatrix_allOnes {n : ℕ} (hn : 1 ≤ n) :
    Matrix.perronRoot (cyclicRfmMatrix n (allOnesVec (n + 2))) = 2 := by
  have hirr : (cyclicRfmMatrix n (allOnesVec (n + 2))).IsIrreducible :=
    isIrreducible_cyclicRfmMatrix hn fun _ ↦ zero_lt_one
  have heig : cyclicRfmMatrix n (allOnesVec (n + 2)) *ᵥ allOnesVec (n + 2) =
      (2 : ℝ) • allOnesVec (n + 2) := by
    ext i
    rw [cyclicRfmMatrix_mulVec_allOnes hn, Pi.smul_apply, smul_eq_mul]
    simp [allOnesVec_apply]
    norm_num
  exact Matrix.perronRoot_eq_of_isIrreducible_mulVec hirr (by norm_num) (fun _ ↦ zero_lt_one) heig

private lemma allOnes_dotProduct_cyclicRfmMatrix_mulVec {n : ℕ} (hn : 1 ≤ n)
    (lam : Fin (n + 2) → ℝ) :
    allOnesVec (n + 2) ⬝ᵥ (cyclicRfmMatrix n lam *ᵥ allOnesVec (n + 2)) =
      2 * ∑ i : Fin (n + 2), (Real.sqrt (lam i))⁻¹ := by
  let N := n + 2
  let prv : Fin N → Fin N := fun i ↦ ⟨(i.1 + N - 1) % N, Nat.mod_lt _ (by omega)⟩
  let nxt : Fin N → Fin N := fun i ↦ ⟨(i.1 + 1) % N, Nat.mod_lt _ (by omega)⟩
  have hpn : ∀ i : Fin N, nxt (prv i) = i := fun i ↦ Fin.ext <| by
    dsimp [prv, nxt]
    rw [Nat.mod_add_mod, show i.1 + N - 1 + 1 = i.1 + N by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt i.2]
  have hnp : ∀ i : Fin N, prv (nxt i) = i := fun i ↦ Fin.ext <| by
    dsimp [prv, nxt]
    rw [show (i.1 + 1) % N + N - 1 = (i.1 + 1) % N + (N - 1) by omega, Nat.mod_add_mod,
      show i.1 + 1 + (N - 1) = i.1 + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
  simp only [dotProduct, cyclicRfmMatrix_mulVec_allOnes hn, allOnesVec_apply, one_mul,
    Finset.sum_add_distrib]
  have hperm : (∑ i : Fin N, (Real.sqrt (lam (prv i)))⁻¹) =
      ∑ i : Fin N, (Real.sqrt (lam i))⁻¹ :=
    Finset.sum_nbij' prv nxt (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
      (fun i _ ↦ hpn i) (fun i _ ↦ hnp i) (fun _ _ ↦ rfl)
  rw [hperm]; ring

private lemma three_sub_le_two_mul_inv_sqrt {y : ℝ} (hy : 0 < y) :
    3 - y ≤ 2 * (Real.sqrt y)⁻¹ := by
  let t : ℝ := Real.sqrt y
  have ht : 0 < t := Real.sqrt_pos.mpr hy
  have hsq : t ^ 2 = y := Real.sq_sqrt hy.le
  have hdiff : 0 ≤ (t - 1) ^ 2 * (t + 2) := by positivity
  have hineq : 3 * t - t ^ 3 ≤ 2 := by nlinarith
  have hle : 3 - t ^ 2 ≤ 2 / t := by
    calc 3 - t ^ 2 = (3 * t - t ^ 3) / t := by field_simp [ht.ne']
      _ ≤ 2 / t := (div_le_div_iff_of_pos_right ht).mpr hineq
  rw [hsq, div_eq_mul_inv] at hle
  exact hle

/-- Lower bound `2 ≤ Matrix.perronRoot (cyclicRfmMatrix n lam)` for `1 ≤ n`, `lam > 0`, and
`∑ i, lam i ≤ n + 2`. -/
theorem le_perronRoot_cyclicRfmMatrix {n : ℕ} (hn : 1 ≤ n) {lam : Fin (n + 2) → ℝ}
    (hlam : ∀ i, 0 < lam i) (hsum : ∑ i : Fin (n + 2), lam i ≤ (n : ℝ) + 2) :
    2 ≤ Matrix.perronRoot (cyclicRfmMatrix n lam) := by
  let u : Fin (n + 2) → ℝ := allOnesVec (n + 2)
  have hu_dot : u ⬝ᵥ u = (n : ℝ) + 2 := by
    simp [u, dotProduct, allOnesVec_apply]
  have hlower : 2 * ((n : ℝ) + 2) ≤ u ⬝ᵥ (cyclicRfmMatrix n lam *ᵥ u) := by
    rw [allOnes_dotProduct_cyclicRfmMatrix_mulVec hn]
    have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      three_sub_le_two_mul_inv_sqrt (hlam i)
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum] at hsum_le
    push_cast at hsum_le
    linarith
  have hray := (isHermitian_cyclicRfmMatrix n lam).dotProduct_mulVec_le_perronRoot_mul_dotProduct u
  rw [hu_dot] at hray
  exact le_of_mul_le_mul_right (hlower.trans hray) (by positivity)

/-- Uniqueness of the cyclic minimizer: if `1 ≤ n`, `lam > 0`, `∑ i, lam i ≤ n + 2`, and
`perronRoot (cyclicRfmMatrix n lam) ≤ 2`, then `lam = allOnesVec (n + 2)`. -/
theorem eq_allOnes_of_perronRoot_cyclicRfmMatrix_le {n : ℕ} (hn : 1 ≤ n) {lam : Fin (n + 2) → ℝ}
    (hlam : ∀ i, 0 < lam i) (hsum : ∑ i : Fin (n + 2), lam i ≤ (n : ℝ) + 2)
    (hle : Matrix.perronRoot (cyclicRfmMatrix n lam) ≤ 2) :
    lam = allOnesVec (n + 2) := by
  let u : Fin (n + 2) → ℝ := allOnesVec (n + 2)
  have hu_dot : u ⬝ᵥ u = (n : ℝ) + 2 := by
    simp [u, dotProduct, allOnesVec_apply]
  have hray := (isHermitian_cyclicRfmMatrix n lam).dotProduct_mulVec_le_perronRoot_mul_dotProduct u
  rw [hu_dot, allOnes_dotProduct_cyclicRfmMatrix_mulVec hn] at hray
  have hupper : 2 * ∑ i : Fin (n + 2), (Real.sqrt (lam i))⁻¹ ≤ 2 * ((n : ℝ) + 2) :=
    hray.trans (mul_le_mul_of_nonneg_right hle (by positivity))
  have hdiff_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin (n + 2))),
      0 ≤ 2 * (Real.sqrt (lam i))⁻¹ - (3 - lam i) := fun i _ ↦
    sub_nonneg.mpr (three_sub_le_two_mul_inv_sqrt (hlam i))
  have hdiff_sum : ∑ i : Fin (n + 2), (2 * (Real.sqrt (lam i))⁻¹ - (3 - lam i)) = 0 := by
    have hnonneg : 0 ≤ ∑ i : Fin (n + 2), (2 * (Real.sqrt (lam i))⁻¹ - (3 - lam i)) :=
      Finset.sum_nonneg hdiff_nonneg
    have hsum_eq : ∑ i : Fin (n + 2), (2 * (Real.sqrt (lam i))⁻¹ - (3 - lam i)) =
        2 * ∑ i : Fin (n + 2), (Real.sqrt (lam i))⁻¹ -
          (3 * ((n : ℝ) + 2) - ∑ i : Fin (n + 2), lam i) := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum]
      push_cast; ring
    rw [hsum_eq] at hnonneg ⊢
    linarith
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hdiff_nonneg).mp hdiff_sum
  ext i
  rw [allOnesVec_apply]
  have hi := hzero i (Finset.mem_univ i)
  let t : ℝ := Real.sqrt (lam i)
  have ht : 0 < t := Real.sqrt_pos.mpr (hlam i)
  have hsq : t ^ 2 = lam i := Real.sq_sqrt (hlam i).le
  have hpoly : (t - 1) ^ 2 * (t + 2) = 0 := by
    have heq : 2 * t⁻¹ - (3 - t ^ 2) = 0 := by simpa [t, hsq] using hi
    have hmul := congrArg (· * t) heq
    rw [zero_mul] at hmul
    have hcancel : (2 * t⁻¹ - (3 - t ^ 2)) * t = (t - 1) ^ 2 * (t + 2) := by
      field_simp [ht.ne']; ring
    linarith
  rcases mul_eq_zero.mp hpoly with h1 | h2
  · have ht1 : t = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp h1)
    rw [← hsq, ht1, one_pow]
  · linarith

/-- Existence and uniqueness of the minimizer `allOnesVec (n + 2)` for `cyclicRfmMatrix n`
(`1 ≤ n`) subject to positivity and `∑ i, lam i ≤ n + 2`. -/
theorem existsUnique_cyclicRfmMatrix_min {n : ℕ} (hn : 1 ≤ n) :
    ∃! lam : Fin (n + 2) → ℝ,
      ((∀ i, 0 < lam i) ∧ ∑ i : Fin (n + 2), lam i ≤ (n : ℝ) + 2) ∧
        ∀ μ : Fin (n + 2) → ℝ, (∀ i, 0 < μ i) → ∑ i : Fin (n + 2), μ i ≤ (n : ℝ) + 2 →
          Matrix.perronRoot (cyclicRfmMatrix n lam) ≤ Matrix.perronRoot (cyclicRfmMatrix n μ) := by
  refine ⟨allOnesVec (n + 2), ⟨⟨fun _ ↦ zero_lt_one, ?_⟩, fun μ hμ hsum ↦ ?_⟩, ?_⟩
  · rw [sum_allOnesVec_eq]; push_cast; rfl
  · rw [perronRoot_cyclicRfmMatrix_allOnes hn]
    exact le_perronRoot_cyclicRfmMatrix hn hμ hsum
  · rintro lam ⟨⟨hlam, hsum⟩, hmin⟩
    have hle : Matrix.perronRoot (cyclicRfmMatrix n lam) ≤ 2 := by
      have hall_sum : ∑ i : Fin (n + 2), allOnesVec (n + 2) i ≤ (n : ℝ) + 2 := by
        rw [sum_allOnesVec_eq]; push_cast; rfl
      have h := hmin (allOnesVec (n + 2)) (fun _ ↦ zero_lt_one) hall_sum
      rwa [perronRoot_cyclicRfmMatrix_allOnes hn] at h
    exact eq_allOnes_of_perronRoot_cyclicRfmMatrix_le hn hlam hsum hle

end NonOptimalityAndBenchmarks

end Papers.arxiv_2601_13756
