module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Tsipinakis, Matthias Voigt, "Global
   $\mathcal{O}\left(k^{-2}\right)$ Convergence of Multilevel Gradient-Regularized Newton
   Methods", arXiv:2610.35195, https://arxiv.org/abs/2610.35195. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Interval.Set.Basic
public import Papers.arxiv_2610_35195.MultilevelConditional
public import Papers.arxiv_2610_35195.RowNested
public import Papers.arxiv_2610_35195.TwoLevelConvergence

import PaperLib.Optimization.NonlinearProgramming.SecondOrder
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.FDeriv.Norm

/-!
# Unconditional Global Convergence for Row-Nested Restriction Operators

Formalization under standard Lean axioms of the unconditional global $\mathcal{O}(k^{-2})$
function-value convergence rate for the multilevel gradient-regularized Newton method (MLRN) with
row-nested restriction operators, together with a concrete three-dimensional non-quadratic
intended-domain verification:

1. **Level-dependent weighted gradient contraction and global convergence**: construction of the
   level-weighted gradient measure across $\ell$ coarse levels and the fine level, contraction on
   iterations outside the non-$\rho$-contractive index set $\mathcal{I}_\ell^k(\rho)$, uniform
   growth bounds on $\mathcal{I}_\ell^k(\rho)$, and the unconditional global
   $\mathcal{O}(k^{-2})$ optimality-gap rate `rowNested_multilevel_rate` without fine-iteration
   frequency assumptions.
2. **Intended-domain non-quadratic verification**: explicit three-dimensional non-quadratic smooth
   convex objective $f(x) = \|x\|^2 + \cos(x_0) - 1$ on $\mathbb{R}^3$ (`exampleObj`) equipped
   with two row-nested coordinate restrictions of dimensions $d = (1, 2)$ (`exampleRestrictions`),
   verifying `IsRowNested`, full row rank, unit spectral norm, Lipschitz Hessian ($L = 1$),
   bounded initial sublevel set, active coarse-step eligibility at $x_0 = e_0$, positive gradient
   supremum, and direct instantiation `example_rowNested_multilevel_rate`.

## Main declarations

- `Papers.arxiv_2610_35195.rowNested_multilevel_rate`: unconditional global geometric/sublinear
  maximum bound and asymptotic $\mathcal{O}(k^{-2})$ optimality-gap convergence rate for MLRN with
  row-nested restriction operators.
- `Papers.arxiv_2610_35195.exampleObj`, `Papers.arxiv_2610_35195.exampleRestrictions`,
  `Papers.arxiv_2610_35195.instIsRowNestedExample`,
  `Papers.arxiv_2610_35195.isLevelEligible_exampleInit`,
  `Papers.arxiv_2610_35195.example_rowNested_multilevel_rate`: concrete 3D non-quadratic
  intended-domain witness and rate instantiation.

## Source correspondence

Anchored to `main_article.tex` (`arXiv:2610.35195`):
- Section 3.3: `rowNested_multilevel_rate`.
- Section 3.2 & Section 3.3: `exampleObj`, `exampleRestrictions`, `instIsRowNestedExample`,
  `example_rowNested_multilevel_rate`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_35195

open Filter InnerProductSpace Matrix Optimization Set
open scoped Gradient Matrix.Norms.L2Operator RealInnerProductSpace

/-! ### Level-weighted gradient measure and unconditional global $\mathcal{O}(k^{-2})$ rate -/

section RowNestedRate

private noncomputable def weightedGradMeasure {ℓ n : ℕ} {d : Fin ℓ → ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n))
    (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ) (σ ε r : ℝ) (m : ℕ) : ℝ :=
  @dite _ (∃ i : Fin ℓ, isLowestEligible f R σ ε i (x m)) (Classical.propDecidable _)
    (fun h ↦
      r ^ (Classical.choose h).val * ‖(R (Classical.choose h)).toEuclideanLin (∇ f (x m))‖)
    (fun _ ↦ r ^ ℓ * ‖∇ f (x m)‖)

private lemma weightedGradMeasure_term_congr {ℓ n : ℕ} {d : Fin ℓ → ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n))
    (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ) (r : ℝ) (m : ℕ) {j₁ j₂ : Fin ℓ}
    (h : j₁ = j₂) :
    r ^ (j₁ : ℕ) * ‖(R j₁).toEuclideanLin (∇ f (x m))‖ =
      r ^ (j₂ : ℕ) * ‖(R j₂).toEuclideanLin (∇ f (x m))‖ := by
  subst h
  rfl

private lemma weightedGradMeasure_of_mem_coarse {ℓ n : ℕ} {d : Fin ℓ → ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n))
    (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ) (σ ε r : ℝ) {m : ℕ} {i : Fin ℓ}
    (hm : m ∈ multilevelCoarseSet f x R σ ε i) :
    weightedGradMeasure f x R σ ε r m = r ^ (i : ℕ) * ‖(R i).toEuclideanLin (∇ f (x m))‖ := by
  have hlow : isLowestEligible f R σ ε i (x m) :=
    (mem_multilevelCoarseSet_iff f x R σ ε i m).mp hm
  have hex : ∃ j : Fin ℓ, isLowestEligible f R σ ε j (x m) := ⟨i, hlow⟩
  dsimp only [weightedGradMeasure]
  rw [dite_eq_left hex]
  exact weightedGradMeasure_term_congr f x R r m ((Classical.choose_spec hex).eq hlow)

private lemma weightedGradMeasure_of_mem_fine {ℓ n : ℕ} {d : Fin ℓ → ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n))
    (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ) (σ ε r : ℝ) {m : ℕ}
    (hm : m ∈ multilevelFineSet f x R σ ε) :
    weightedGradMeasure f x R σ ε r m = r ^ ℓ * ‖∇ f (x m)‖ := by
  have hno := (mem_multilevelFineSet_iff_not_eligible f x R σ ε m).mp hm
  have hnex : ¬ ∃ i : Fin ℓ, isLowestEligible f R σ ε i (x m) :=
    fun ⟨i, hi⟩ ↦ hno i ((isLowestEligible_iff f R σ ε i (x m)).mp hi).1
  dsimp only [weightedGradMeasure]
  exact dite_eq_right hnex

private lemma mem_coarse_or_mem_fine {ℓ n : ℕ} {d : Fin ℓ → ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n))
    (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ) (σ ε : ℝ) (m : ℕ) :
    (∃ i : Fin ℓ, m ∈ multilevelCoarseSet f x R σ ε i) ∨
      m ∈ multilevelFineSet f x R σ ε := by
  by_cases h : ∃ i : Fin ℓ, isLowestEligible f R σ ε i (x m)
  · obtain ⟨i, hi⟩ := h
    exact Or.inl ⟨i, (mem_multilevelCoarseSet_iff f x R σ ε i m).mpr hi⟩
  · refine Or.inr ((mem_multilevelFineSet_iff_not_eligible f x R σ ε m).mpr fun i hi ↦ ?_)
    exact h ((exists_isLowestEligible_iff f R σ ε (x m)).mpr ⟨i, hi⟩)

private lemma weightedGradMeasure_nonneg {ℓ n : ℕ} {d : Fin ℓ → ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n))
    (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ) (σ ε : ℝ) {r : ℝ} (hr : 0 < r) (m : ℕ) :
    0 ≤ weightedGradMeasure f x R σ ε r m := by
  rcases mem_coarse_or_mem_fine f x R σ ε m with ⟨i, hi⟩ | hf_m
  · rw [weightedGradMeasure_of_mem_coarse f x R σ ε r hi]; positivity
  · rw [weightedGradMeasure_of_mem_fine f x R σ ε r hf_m]; positivity

private lemma norm_grad_le_mul_weightedGradMeasure {ℓ n : ℕ} {d : Fin ℓ → ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n))
    (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ) {σ ε r : ℝ}
    (hσ0 : 0 < σ) (hr_pos : 0 < r) (hr_lt1 : r < 1) (m : ℕ) :
    ‖∇ f (x m)‖ ≤
      max (1 / (r ^ (ℓ - 1) * σ)) (1 / r ^ ℓ) * weightedGradMeasure f x R σ ε r m := by
  rcases mem_coarse_or_mem_fine f x R σ ε m with ⟨i, hi⟩ | hf_m
  · rw [weightedGradMeasure_of_mem_coarse f x R σ ε r hi]
    have hlow := (mem_multilevelCoarseSet_iff f x R σ ε i m).mp hi
    have hlow' := (isLowestEligible_iff f R σ ε i (x m)).mp hlow
    have hsig := ((isLevelEligible_iff f R σ ε i (x m)).mp hlow'.1).1
    have hpow_le : r ^ (ℓ - 1) ≤ r ^ (i : ℕ) :=
      pow_le_pow_of_le_one hr_pos.le hr_lt1.le (Nat.le_pred_of_lt i.isLt)
    have hr_pow_pos : 0 < r ^ (ℓ - 1) * σ := by positivity
    have h1 : (r ^ (ℓ - 1) * σ) * ‖∇ f (x m)‖ ≤
        r ^ (i : ℕ) * ‖(R i).toEuclideanLin (∇ f (x m))‖ := by
      calc (r ^ (ℓ - 1) * σ) * ‖∇ f (x m)‖
          = r ^ (ℓ - 1) * (σ * ‖∇ f (x m)‖) := by ring
        _ ≤ r ^ (i : ℕ) * ‖(R i).toEuclideanLin (∇ f (x m))‖ :=
            mul_le_mul hpow_le hsig (by positivity) (by positivity)
    have h2 : ‖∇ f (x m)‖ ≤ (1 / (r ^ (ℓ - 1) * σ)) *
        (r ^ (i : ℕ) * ‖(R i).toEuclideanLin (∇ f (x m))‖) := by
      rw [one_div_mul_eq_div, le_div_iff₀ hr_pow_pos, mul_comm]
      exact h1
    exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · rw [weightedGradMeasure_of_mem_fine f x R σ ε r hf_m]
    have hrℓ_pos : 0 < r ^ ℓ := pow_pos hr_pos ℓ
    have h1 : ‖∇ f (x m)‖ ≤ (1 / r ^ ℓ) * (r ^ ℓ * ‖∇ f (x m)‖) := by
      rw [← mul_assoc, one_div_mul_cancel hrℓ_pos.ne', one_mul]
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

private lemma norm_grad_succ_le_of_mem_coarseSet {ℓ n : ℕ} {d : Fin ℓ → ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hℓ : 0 < ℓ) (hf : ContDiff ℝ 2 f)
    (hconv : ConvexOn ℝ Set.univ f) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hbd : Bornology.IsBounded (sublevelSet f x₀)) {L : ℝ} (hL : 0 < L)
    (hlip : ∀ x y, ‖hessianMatrix f x - hessianMatrix f y‖ ≤ L * ‖x - y‖)
    {R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ}
    {σ ε : ℝ} (hσ0 : 0 < σ) (hε : 0 < ε) {m : ℕ} {i : Fin ℓ}
    (hmi : m ∈ multilevelCoarseSet f (multilevelSeq f L R σ ε x₀) R σ ε i) :
    let x := multilevelSeq f L R σ ε x₀
    ‖∇ f (x (m + 1))‖ ≤
      multilevelGradBound hℓ f x₀ L ε R * (‖(R i).toEuclideanLin (∇ f (x m))‖ / σ) := by
  intro x
  have hm_all : m ∈ multilevelAllCoarse f x R σ ε :=
    (mem_multilevelAllCoarse_iff f x R σ ε m).mpr ⟨i, hmi⟩
  have hmc := norm_grad_succ_le_multilevelGradBound hℓ hf hconv hbd hL hlip hε hm_all
  have hlow := (isLowestEligible_iff f R σ ε i (x m)).mp
    ((mem_multilevelCoarseSet_iff f x R σ ε i m).mp hmi)
  have hsig : ‖∇ f (x m)‖ ≤ ‖(R i).toEuclideanLin (∇ f (x m))‖ / σ :=
    (le_div_iff₀ hσ0).mpr (by
      rw [mul_comm]; exact ((isLevelEligible_iff f R σ ε i (x m)).mp hlow.1).1)
  have hM_pos : 0 < multilevelGradBound hℓ f x₀ L ε R :=
    zero_lt_one.trans_le (one_le_multilevelGradBound hℓ f x₀ L ε R)
  exact hmc.trans (mul_le_mul_of_nonneg_left hsig hM_pos.le)

private lemma coarse_to_fine_weighted_bound {ℓ n : ℕ} {d : Fin ℓ → ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hℓ : 0 < ℓ) (hf : ContDiff ℝ 2 f)
    (hconv : ConvexOn ℝ Set.univ f) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hbd : Bornology.IsBounded (sublevelSet f x₀)) {L : ℝ} (hL : 0 < L)
    (hlip : ∀ x y, ‖hessianMatrix f x - hessianMatrix f y‖ ≤ L * ‖x - y‖)
    {R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ}
    {σ ε ω_bar r : ℝ} (hσ0 : 0 < σ) (hε : 0 < ε) (hω_ge1 : 1 ≤ ω_bar)
    (hr_pos : 0 < r) (hr_lt1 : r < 1) {m : ℕ} {i : Fin ℓ}
    (hmi : m ∈ multilevelCoarseSet f (multilevelSeq f L R σ ε x₀) R σ ε i) :
    let x := multilevelSeq f L R σ ε x₀
    let Λ := ω_bar * multilevelGradBound hℓ f x₀ L ε R / σ
    r ^ ℓ * ‖∇ f (x (m + 1))‖ ≤
      (Λ * r) * (r ^ (i : ℕ) * ‖(R i).toEuclideanLin (∇ f (x m))‖) := by
  intro x Λ
  set M := multilevelGradBound hℓ f x₀ L ε R
  have hM_pos : 0 < M := zero_lt_one.trans_le (one_le_multilevelGradBound hℓ f x₀ L ε R)
  have hΛ_pos : 0 < Λ := by dsimp [Λ]; positivity
  have hgrad := norm_grad_succ_le_of_mem_coarseSet hℓ hf hconv hbd hL hlip hσ0 hε hmi
  have hpow_split : r ^ ℓ = r ^ (i : ℕ) * r ^ (ℓ - (i : ℕ)) := by
    rw [← pow_add, Nat.add_sub_cancel' i.isLt.le]
  have hpow_le : r ^ (ℓ - (i : ℕ)) ≤ r :=
    (pow_le_pow_of_le_one hr_pos.le hr_lt1.le (by omega)).trans_eq (pow_one r)
  have hMσ_le : M / σ ≤ Λ := by
    dsimp [Λ]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_left hM_pos.le hω_ge1) hσ0.le
  calc r ^ ℓ * ‖∇ f (x (m + 1))‖
      ≤ r ^ ℓ * (M * (‖(R i).toEuclideanLin (∇ f (x m))‖ / σ)) :=
        mul_le_mul_of_nonneg_left hgrad (by positivity)
    _ = ((M / σ) * r ^ (ℓ - (i : ℕ))) *
          (r ^ (i : ℕ) * ‖(R i).toEuclideanLin (∇ f (x m))‖) := by
        conv_lhs => rw [hpow_split]
        ring
    _ ≤ (Λ * r) * (r ^ (i : ℕ) * ‖(R i).toEuclideanLin (∇ f (x m))‖) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hMσ_le hpow_le (by positivity) hΛ_pos.le)
          (by positivity)

private lemma coarse_to_coarse_outside_bound {ℓ n : ℕ} {d : Fin ℓ → ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hℓ : 0 < ℓ) (hf : ContDiff ℝ 2 f)
    (hconv : ConvexOn ℝ Set.univ f) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hbd : Bornology.IsBounded (sublevelSet f x₀)) {L : ℝ} (hL : 0 < L)
    (hlip : ∀ x y, ‖hessianMatrix f x - hessianMatrix f y‖ ≤ L * ‖x - y‖)
    {R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ} [IsRowNested d R]
    {σ ε ω_bar r ρ : ℝ} (hσ0 : 0 < σ) (hε : 0 < ε) (hω_ge1 : 1 ≤ ω_bar)
    (hRi_le : ∀ j : Fin ℓ, ‖R j‖ ≤ ω_bar) (hr_pos : 0 < r) (hr_lt1 : r < 1)
    (hρ_pos : 0 < ρ)
    (hρ_le : ρ ≤ (ω_bar * multilevelGradBound hℓ f x₀ L ε R / σ / ω_bar) * r ^ (1 + ℓ))
    {m : ℕ} {i j : Fin ℓ}
    (hmi : m ∈ multilevelCoarseSet f (multilevelSeq f L R σ ε x₀) R σ ε i)
    (hR_le : ‖(R i).toEuclideanLin (∇ f (multilevelSeq f L R σ ε x₀ (m + 1)))‖ ≤
      ρ * ‖(R i).toEuclideanLin (∇ f (multilevelSeq f L R σ ε x₀ m))‖) :
    let x := multilevelSeq f L R σ ε x₀
    let Λ := ω_bar * multilevelGradBound hℓ f x₀ L ε R / σ
    r ^ (j : ℕ) * ‖(R j).toEuclideanLin (∇ f (x (m + 1)))‖ ≤
      (Λ * r) * (r ^ (i : ℕ) * ‖(R i).toEuclideanLin (∇ f (x m))‖) := by
  intro x Λ
  set M := multilevelGradBound hℓ f x₀ L ε R
  have hω_pos : 0 < ω_bar := zero_lt_one.trans_le hω_ge1
  have hM_pos : 0 < M := zero_lt_one.trans_le (one_le_multilevelGradBound hℓ f x₀ L ε R)
  have hΛ_pos : 0 < Λ := by dsimp [Λ]; positivity
  rcases lt_trichotomy j i with hji | rfl | hij
  · have hmono := norm_toEuclideanLin_le_of_lt (R := R) hji (∇ f (x (m + 1)))
    have hpow_eq : r ^ (j : ℕ) = r ^ ((j : ℤ) - (i : ℤ)) * r ^ (i : ℕ) := by
      rw [← zpow_natCast r (i : ℕ), ← zpow_add₀ hr_pos.ne', sub_add_cancel, zpow_natCast]
    have hzpow_le : r ^ ((j : ℤ) - (i : ℤ)) ≤ r ^ ((1 : ℤ) - (ℓ : ℤ)) :=
      zpow_le_zpow_right_of_le_one₀ hr_pos hr_lt1.le (by omega)
    have hr_sq : r ^ ((1 : ℤ) - (ℓ : ℤ)) * ρ ≤ Λ * r := by
      have hmul : r ^ ((1 : ℤ) - (ℓ : ℤ)) * r ^ (1 + ℓ) = r ^ 2 := by
        rw [← zpow_natCast r (1 + ℓ), ← zpow_add₀ hr_pos.ne',
          show ((1 : ℤ) - (ℓ : ℤ)) + ((1 + ℓ : ℕ) : ℤ) = (2 : ℕ) by omega, zpow_natCast]
      calc r ^ ((1 : ℤ) - (ℓ : ℤ)) * ρ
          ≤ r ^ ((1 : ℤ) - (ℓ : ℤ)) * ((Λ / ω_bar) * r ^ (1 + ℓ)) :=
            mul_le_mul_of_nonneg_left hρ_le (by positivity)
        _ ≤ r ^ ((1 : ℤ) - (ℓ : ℤ)) * (Λ * r ^ (1 + ℓ)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (div_le_self hΛ_pos.le hω_ge1) (by positivity))
              (by positivity)
        _ = Λ * (r ^ ((1 : ℤ) - (ℓ : ℤ)) * r ^ (1 + ℓ)) := by ring
        _ = Λ * r ^ 2 := by rw [hmul]
        _ ≤ Λ * r := mul_le_mul_of_nonneg_left (sq_le hr_pos.le hr_lt1.le) hΛ_pos.le
    calc r ^ (j : ℕ) * ‖(R j).toEuclideanLin (∇ f (x (m + 1)))‖
        ≤ r ^ (j : ℕ) * ‖(R i).toEuclideanLin (∇ f (x (m + 1)))‖ :=
          mul_le_mul_of_nonneg_left hmono (by positivity)
      _ ≤ r ^ (j : ℕ) * (ρ * ‖(R i).toEuclideanLin (∇ f (x m))‖) :=
          mul_le_mul_of_nonneg_left hR_le (by positivity)
      _ = (r ^ ((j : ℤ) - (i : ℤ)) * ρ) *
            (r ^ (i : ℕ) * ‖(R i).toEuclideanLin (∇ f (x m))‖) := by
          conv_lhs => rw [hpow_eq]
          ring
      _ ≤ (r ^ ((1 : ℤ) - (ℓ : ℤ)) * ρ) *
            (r ^ (i : ℕ) * ‖(R i).toEuclideanLin (∇ f (x m))‖) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hzpow_le hρ_pos.le) (by positivity)
      _ ≤ (Λ * r) * (r ^ (i : ℕ) * ‖(R i).toEuclideanLin (∇ f (x m))‖) :=
          mul_le_mul_of_nonneg_right hr_sq (by positivity)
  · have hρ_le_q : ρ ≤ Λ * r := by
      have h1 : Λ / ω_bar ≤ Λ := div_le_self hΛ_pos.le hω_ge1
      have h2 : r ^ (1 + ℓ) ≤ r :=
        (pow_le_pow_of_le_one hr_pos.le hr_lt1.le (by omega)).trans_eq (pow_one r)
      exact hρ_le.trans (mul_le_mul h1 h2 (by positivity) hΛ_pos.le)
    calc r ^ (j : ℕ) * ‖(R j).toEuclideanLin (∇ f (x (m + 1)))‖
        ≤ r ^ (j : ℕ) * (ρ * ‖(R j).toEuclideanLin (∇ f (x m))‖) :=
          mul_le_mul_of_nonneg_left hR_le (by positivity)
      _ = ρ * (r ^ (j : ℕ) * ‖(R j).toEuclideanLin (∇ f (x m))‖) := by ring
      _ ≤ (Λ * r) * (r ^ (j : ℕ) * ‖(R j).toEuclideanLin (∇ f (x m))‖) :=
          mul_le_mul_of_nonneg_right hρ_le_q (by positivity)
  · have hgrad := norm_grad_succ_le_of_mem_coarseSet hℓ hf hconv hbd hL hlip hσ0 hε hmi
    have hpow_split : r ^ (j : ℕ) = r ^ (i : ℕ) * r ^ ((j : ℕ) - (i : ℕ)) := by
      rw [← pow_add, Nat.add_sub_cancel' hij.le]
    have hpow_le : r ^ ((j : ℕ) - (i : ℕ)) ≤ r :=
      (pow_le_pow_of_le_one hr_pos.le hr_lt1.le (by omega)).trans_eq (pow_one r)
    calc r ^ (j : ℕ) * ‖(R j).toEuclideanLin (∇ f (x (m + 1)))‖
        ≤ r ^ (j : ℕ) * (‖R j‖ * ‖∇ f (x (m + 1))‖) :=
          mul_le_mul_of_nonneg_left ((R j).l2_opNorm_mulVec _) (by positivity)
      _ ≤ r ^ (j : ℕ) * (ω_bar * (M * (‖(R i).toEuclideanLin (∇ f (x m))‖ / σ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (hRi_le j) hgrad (norm_nonneg _) hω_pos.le) (by positivity)
      _ = (Λ * r ^ ((j : ℕ) - (i : ℕ))) *
            (r ^ (i : ℕ) * ‖(R i).toEuclideanLin (∇ f (x m))‖) := by
          conv_lhs => rw [hpow_split]
          dsimp [Λ, M]; ring
      _ ≤ (Λ * r) * (r ^ (i : ℕ) * ‖(R i).toEuclideanLin (∇ f (x m))‖) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow_le hΛ_pos.le) (by positivity)

private lemma weightedGradMeasure_step_outside {ℓ n : ℕ} {d : Fin ℓ → ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hℓ : 0 < ℓ) (hf : ContDiff ℝ 2 f)
    (hconv : ConvexOn ℝ Set.univ f) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hbd : Bornology.IsBounded (sublevelSet f x₀)) {L : ℝ} (hL : 0 < L)
    (hlip : ∀ x y, ‖hessianMatrix f x - hessianMatrix f y‖ ≤ L * ‖x - y‖)
    {R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ} [IsRowNested d R]
    {σ ε ω_bar r ρ : ℝ} (hσ0 : 0 < σ) (hε : 0 < ε) (hω_ge1 : 1 ≤ ω_bar)
    (hRi_le : ∀ j : Fin ℓ, ‖R j‖ ≤ ω_bar) (hr_pos : 0 < r) (hr_lt1 : r < 1)
    (hρ_pos : 0 < ρ)
    (hρ_le : ρ ≤ (ω_bar * multilevelGradBound hℓ f x₀ L ε R / σ / ω_bar) * r ^ (1 + ℓ))
    {k m : ℕ} (hm_lt : m < k)
    (hm_notin : m ∉ nonContractAllFinset f (multilevelSeq f L R σ ε x₀) R σ ε ρ k) :
    let x := multilevelSeq f L R σ ε x₀
    let Λ := ω_bar * multilevelGradBound hℓ f x₀ L ε R / σ
    weightedGradMeasure f x R σ ε r (m + 1) ≤
      (Λ * r) * weightedGradMeasure f x R σ ε r m := by
  intro x Λ
  set M := multilevelGradBound hℓ f x₀ L ε R
  have hω_pos : 0 < ω_bar := zero_lt_one.trans_le hω_ge1
  have hΛ_pos : 0 < Λ := by
    have : 0 < M := zero_lt_one.trans_le (one_le_multilevelGradBound hℓ f x₀ L ε R)
    dsimp [Λ]; positivity
  rcases mem_coarse_or_mem_fine f x R σ ε m with ⟨i, hmi⟩ | hmf
  · have hm_not_IC : m ∉ nonContractCoarseFinset f x R σ ε i ρ k := fun h ↦
      hm_notin ((mem_nonContractAllFinset_iff f x R σ ε ρ k m).mpr (Or.inl ⟨i, h⟩))
    have hR_le : ‖(R i).toEuclideanLin (∇ f (x (m + 1)))‖ ≤
        ρ * ‖(R i).toEuclideanLin (∇ f (x m))‖ := by
      by_contra hlt
      exact hm_not_IC ((mem_nonContractCoarseFinset_iff f x R σ ε i ρ k m).mpr
        ⟨(mem_multilevelCoarseFinset_iff f x R σ ε i k m).mpr ⟨hm_lt, hmi⟩, lt_of_not_ge hlt⟩)
    rw [weightedGradMeasure_of_mem_coarse f x R σ ε r hmi]
    rcases mem_coarse_or_mem_fine f x R σ ε (m + 1) with ⟨j, hm1j⟩ | hm1f
    · rw [weightedGradMeasure_of_mem_coarse f x R σ ε r hm1j]
      exact coarse_to_coarse_outside_bound hℓ hf hconv hbd hL hlip hσ0 hε hω_ge1 hRi_le
        hr_pos hr_lt1 hρ_pos hρ_le hmi hR_le
    · rw [weightedGradMeasure_of_mem_fine f x R σ ε r hm1f]
      exact coarse_to_fine_weighted_bound hℓ hf hconv hbd hL hlip hσ0 hε hω_ge1
        hr_pos hr_lt1 hmi
  · have hm_not_IF : m ∉ nonContractFineFinset f x R σ ε ρ k := fun h ↦
      hm_notin ((mem_nonContractAllFinset_iff f x R σ ε ρ k m).mpr (Or.inr h))
    have hg_le : ‖∇ f (x (m + 1))‖ ≤ ρ * ‖∇ f (x m)‖ := by
      by_contra hlt
      exact hm_not_IF ((mem_nonContractFineFinset_iff f x R σ ε ρ k m).mpr
        ⟨(mem_multilevelFineFinset_iff f x R σ ε k m).mpr ⟨hm_lt, hmf⟩, lt_of_not_ge hlt⟩)
    rw [weightedGradMeasure_of_mem_fine f x R σ ε r hmf]
    rcases mem_coarse_or_mem_fine f x R σ ε (m + 1) with ⟨i, hm1i⟩ | hm1f
    · rw [weightedGradMeasure_of_mem_coarse f x R σ ε r hm1i]
      have hpow_le : r ^ (i : ℕ) ≤ 1 := pow_le_one₀ hr_pos.le hr_lt1.le
      have hωρ_eq : ω_bar * ((Λ / ω_bar) * r ^ (1 + ℓ)) = (Λ * r) * r ^ ℓ := by
        rw [pow_add, pow_one, ← mul_assoc, mul_div_cancel₀ Λ hω_pos.ne']
        ring
      calc r ^ (i : ℕ) * ‖(R i).toEuclideanLin (∇ f (x (m + 1)))‖
          ≤ 1 * (ω_bar * ‖∇ f (x (m + 1))‖) :=
            mul_le_mul hpow_le
              (((R i).l2_opNorm_mulVec _).trans
                (mul_le_mul_of_nonneg_right (hRi_le i) (norm_nonneg _)))
              (norm_nonneg _) zero_le_one
        _ ≤ ω_bar * (ρ * ‖∇ f (x m)‖) := by
            rw [one_mul]; exact mul_le_mul_of_nonneg_left hg_le hω_pos.le
        _ ≤ ω_bar * (((Λ / ω_bar) * r ^ (1 + ℓ)) * ‖∇ f (x m)‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hρ_le (norm_nonneg _)) hω_pos.le
        _ = (Λ * r) * (r ^ ℓ * ‖∇ f (x m)‖) := by
            rw [← mul_assoc, hωρ_eq, mul_assoc]
    · rw [weightedGradMeasure_of_mem_fine f x R σ ε r hm1f]
      have hρ_le_q : ρ ≤ Λ * r := by
        have h1 : Λ / ω_bar ≤ Λ := div_le_self hΛ_pos.le hω_ge1
        have h2 : r ^ (1 + ℓ) ≤ r :=
          (pow_le_pow_of_le_one hr_pos.le hr_lt1.le (by omega)).trans_eq (pow_one r)
        exact hρ_le.trans (mul_le_mul h1 h2 (by positivity) hΛ_pos.le)
      calc r ^ ℓ * ‖∇ f (x (m + 1))‖
          ≤ r ^ ℓ * (ρ * ‖∇ f (x m)‖) := mul_le_mul_of_nonneg_left hg_le (by positivity)
        _ = ρ * (r ^ ℓ * ‖∇ f (x m)‖) := by ring
        _ ≤ (Λ * r) * (r ^ ℓ * ‖∇ f (x m)‖) :=
            mul_le_mul_of_nonneg_right hρ_le_q (by positivity)

private lemma weightedGradMeasure_step_growth {ℓ n : ℕ} {d : Fin ℓ → ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hℓ : 0 < ℓ) (hf : ContDiff ℝ 2 f)
    (hconv : ConvexOn ℝ Set.univ f) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hbd : Bornology.IsBounded (sublevelSet f x₀)) {L : ℝ} (hL : 0 < L)
    (hlip : ∀ x y, ‖hessianMatrix f x - hessianMatrix f y‖ ≤ L * ‖x - y‖)
    {R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ}
    {σ ε ω_bar r : ℝ} (hσ0 : 0 < σ) (hε : 0 < ε) (hω_ge1 : 1 ≤ ω_bar)
    (hRi_le : ∀ j : Fin ℓ, ‖R j‖ ≤ ω_bar) (hr_pos : 0 < r) (hr_lt1 : r < 1)
    (hΛr_lt1 : (ω_bar * multilevelGradBound hℓ f x₀ L ε R / σ) * r < 1) (m : ℕ) :
    let x := multilevelSeq f L R σ ε x₀
    weightedGradMeasure f x R σ ε r (m + 1) ≤
      (2 * ω_bar * r ^ (-(ℓ : ℤ))) * weightedGradMeasure f x R σ ε r m := by
  intro x
  set M := multilevelGradBound hℓ f x₀ L ε R
  set Λ := ω_bar * M / σ
  set B_V := 2 * ω_bar * r ^ (-(ℓ : ℤ))
  have hω_pos : 0 < ω_bar := zero_lt_one.trans_le hω_ge1
  have hM_pos : 0 < M := zero_lt_one.trans_le (one_le_multilevelGradBound hℓ f x₀ L ε R)
  have hΛ_pos : 0 < Λ := by dsimp [Λ]; positivity
  have hrℓ_ge1 : (1 : ℝ) ≤ r ^ (-(ℓ : ℤ)) := by
    rw [_root_.zpow_neg, zpow_natCast]
    exact (one_le_inv₀ (pow_pos hr_pos ℓ)).mpr (pow_le_one₀ hr_pos.le hr_lt1.le)
  rcases mem_coarse_or_mem_fine f x R σ ε m with ⟨i, hmi⟩ | hmf
  · rw [weightedGradMeasure_of_mem_coarse f x R σ ε r hmi]
    rcases mem_coarse_or_mem_fine f x R σ ε (m + 1) with ⟨j, hm1j⟩ | hm1f
    · rw [weightedGradMeasure_of_mem_coarse f x R σ ε r hm1j]
      have hgrad := norm_grad_succ_le_of_mem_coarseSet hℓ hf hconv hbd hL hlip hσ0 hε hmi
      have hpow_eq : r ^ (j : ℕ) = r ^ ((j : ℤ) - (i : ℤ)) * r ^ (i : ℕ) := by
        rw [← zpow_natCast r (i : ℕ), ← zpow_add₀ hr_pos.ne', sub_add_cancel, zpow_natCast]
      have hzpow_le : r ^ ((j : ℤ) - (i : ℤ)) ≤ r ^ ((1 : ℤ) - (ℓ : ℤ)) :=
        zpow_le_zpow_right_of_le_one₀ hr_pos hr_lt1.le (by omega)
      have hΛ_le : Λ * r ^ ((1 : ℤ) - (ℓ : ℤ)) ≤ B_V := by
        have hsplit : r ^ ((1 : ℤ) - (ℓ : ℤ)) = r * r ^ (-(ℓ : ℤ)) := by
          rw [sub_eq_add_neg, zpow_add₀ hr_pos.ne', zpow_one]
        rw [hsplit, ← mul_assoc]
        have h1 : (Λ * r) * r ^ (-(ℓ : ℤ)) ≤ 1 * r ^ (-(ℓ : ℤ)) :=
          mul_le_mul_of_nonneg_right hΛr_lt1.le (by positivity)
        have h2 : r ^ (-(ℓ : ℤ)) ≤ B_V := by
          dsimp [B_V]
          nlinarith [zpow_pos hr_pos (-(ℓ : ℤ))]
        linarith
      calc r ^ (j : ℕ) * ‖(R j).toEuclideanLin (∇ f (x (m + 1)))‖
          ≤ r ^ (j : ℕ) * (‖R j‖ * ‖∇ f (x (m + 1))‖) :=
            mul_le_mul_of_nonneg_left ((R j).l2_opNorm_mulVec _) (by positivity)
        _ ≤ r ^ (j : ℕ) * (ω_bar * (M * (‖(R i).toEuclideanLin (∇ f (x m))‖ / σ))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (hRi_le j) hgrad (norm_nonneg _) hω_pos.le) (by positivity)
        _ = (Λ * r ^ ((j : ℤ) - (i : ℤ))) *
              (r ^ (i : ℕ) * ‖(R i).toEuclideanLin (∇ f (x m))‖) := by
            conv_lhs => rw [hpow_eq]
            dsimp [Λ]; ring
        _ ≤ (Λ * r ^ ((1 : ℤ) - (ℓ : ℤ))) *
              (r ^ (i : ℕ) * ‖(R i).toEuclideanLin (∇ f (x m))‖) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hzpow_le hΛ_pos.le) (by positivity)
        _ ≤ B_V * (r ^ (i : ℕ) * ‖(R i).toEuclideanLin (∇ f (x m))‖) :=
            mul_le_mul_of_nonneg_right hΛ_le (by positivity)
    · rw [weightedGradMeasure_of_mem_fine f x R σ ε r hm1f]
      have h1_le_BV : (1 : ℝ) ≤ B_V := by dsimp [B_V]; nlinarith
      exact (coarse_to_fine_weighted_bound hℓ hf hconv hbd hL hlip hσ0 hε hω_ge1
        hr_pos hr_lt1 hmi).trans
        (mul_le_mul_of_nonneg_right (hΛr_lt1.le.trans h1_le_BV) (by positivity))
  · rw [weightedGradMeasure_of_mem_fine f x R σ ε r hmf]
    have hmf_grad := multilevel_fine_grad_le hf hconv hL hlip hmf
    rcases mem_coarse_or_mem_fine f x R σ ε (m + 1) with ⟨i, hm1i⟩ | hm1f
    · rw [weightedGradMeasure_of_mem_coarse f x R σ ε r hm1i]
      have hpow_eq : r ^ (i : ℕ) = r ^ ((i : ℤ) - (ℓ : ℤ)) * r ^ ℓ := by
        rw [← zpow_natCast r ℓ, ← zpow_add₀ hr_pos.ne', sub_add_cancel, zpow_natCast]
      have hzpow_le : r ^ ((i : ℤ) - (ℓ : ℤ)) ≤ r ^ (-(ℓ : ℤ)) :=
        zpow_le_zpow_right_of_le_one₀ hr_pos hr_lt1.le (by omega)
      calc r ^ (i : ℕ) * ‖(R i).toEuclideanLin (∇ f (x (m + 1)))‖
          ≤ r ^ (i : ℕ) * (‖R i‖ * ‖∇ f (x (m + 1))‖) :=
            mul_le_mul_of_nonneg_left ((R i).l2_opNorm_mulVec _) (by positivity)
        _ ≤ r ^ (i : ℕ) * (ω_bar * (2 * ‖∇ f (x m)‖)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (hRi_le i) hmf_grad (norm_nonneg _) hω_pos.le) (by positivity)
        _ = (2 * ω_bar * r ^ ((i : ℤ) - (ℓ : ℤ))) * (r ^ ℓ * ‖∇ f (x m)‖) := by
            conv_lhs => rw [hpow_eq]
            ring
        _ ≤ B_V * (r ^ ℓ * ‖∇ f (x m)‖) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hzpow_le (by positivity)) (by positivity)
    · rw [weightedGradMeasure_of_mem_fine f x R σ ε r hm1f]
      have h2_le_BV : (2 : ℝ) ≤ B_V := by dsimp [B_V]; nlinarith
      calc r ^ ℓ * ‖∇ f (x (m + 1))‖
          ≤ r ^ ℓ * (2 * ‖∇ f (x m)‖) := mul_le_mul_of_nonneg_left hmf_grad (by positivity)
        _ = 2 * (r ^ ℓ * ‖∇ f (x m)‖) := by ring
        _ ≤ B_V * (r ^ ℓ * ‖∇ f (x m)‖) :=
            mul_le_mul_of_nonneg_right h2_le_BV (by positivity)

private lemma rowNested_weighted_grad_bounds {ℓ n : ℕ} {d : Fin ℓ → ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hℓ : 0 < ℓ) (hf : ContDiff ℝ 2 f)
    (hconv : ConvexOn ℝ Set.univ f) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hbd : Bornology.IsBounded (sublevelSet f x₀)) {L : ℝ} (hL : 0 < L)
    (hlip : ∀ x y, ‖hessianMatrix f x - hessianMatrix f y‖ ≤ L * ‖x - y‖)
    {R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ} [IsRowNested d R]
    {σ ε : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (hε : 0 < ε) :
    ∃ η ∈ Set.Ioo (0 : ℝ) 1, ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1,
      ∃ A_l ≥ 0, ∃ V : ℕ → ℝ, (∀ m, 0 ≤ V m) ∧
        (∀ m, ‖∇ f (multilevelSeq f L R σ ε x₀ m)‖ ≤ A_l * V m) ∧
        (∀ k : ℕ, (nonContractAllFinset f (multilevelSeq f L R σ ε x₀) R σ ε ρ k).card ≤
          θ * (k : ℝ) → V k ≤ η ^ k * V 0) := by
  set x := multilevelSeq f L R σ ε x₀
  let i_last : Fin ℓ := ⟨ℓ - 1, Nat.sub_lt hℓ zero_lt_one⟩
  set ω_last : ℝ := ‖R i_last‖
  have hζ_eq : maxOpNorm hℓ R = ω_last := maxOpNorm_eq_last hℓ
  set ω_bar : ℝ := max 1 ω_last
  have hω_ge1 : 1 ≤ ω_bar := le_max_left 1 ω_last
  have hω_pos : 0 < ω_bar := zero_lt_one.trans_le hω_ge1
  have hRi_le : ∀ i : Fin ℓ, ‖R i‖ ≤ ω_bar := fun i ↦
    (le_maxOpNorm hℓ R i).trans (hζ_eq ▸ le_max_right 1 ω_last)
  set M : ℝ := multilevelGradBound hℓ f x₀ L ε R
  have hM_ge1 : 1 ≤ M := one_le_multilevelGradBound hℓ f x₀ L ε R
  set Λ : ℝ := ω_bar * M / σ
  have hΛ_ge1 : 1 ≤ Λ :=
    (le_div_iff₀ hσ0).mpr ((one_mul σ).trans_le (hσ1.le.trans
      (one_le_mul_of_one_le_of_one_le hω_ge1 hM_ge1)))
  have hΛ_pos : 0 < Λ := zero_lt_one.trans_le hΛ_ge1
  set θ : ℝ := 1 / (2 * (1 + (ℓ : ℝ)))
  have hℓ_pos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ
  have hθ_pos : 0 < θ := by positivity
  have hθ_lt1 : θ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hp_eq : 1 - (1 + (ℓ : ℝ)) * θ = 1 / 2 := by
    dsimp [θ]
    have hden_ne : (2 : ℝ) * (1 + (ℓ : ℝ)) ≠ 0 := by positivity
    field_simp [hden_ne]
    ring
  have hp_pos : (0 : ℝ) < 1 - (1 + (ℓ : ℝ)) * θ := by rw [hp_eq]; norm_num
  have h2ω_pos : 0 < 2 * ω_bar := by positivity
  have hexp_pos : 0 < (1 - θ) * Real.log Λ + θ * Real.log (2 * ω_bar) := by
    have h1 : 0 ≤ (1 - θ) * Real.log Λ :=
      mul_nonneg (by linarith) (Real.log_nonneg hΛ_ge1)
    have h2 : 0 < θ * Real.log (2 * ω_bar) :=
      mul_pos hθ_pos (Real.log_pos (by linarith))
    linarith
  set B : ℝ := Real.exp (-((1 - θ) * Real.log Λ + θ * Real.log (2 * ω_bar)) /
    (1 - (1 + (ℓ : ℝ)) * θ))
  have hB_pos : 0 < B := Real.exp_pos _
  have hB_lt1 : B < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr hexp_pos) hp_pos)
  set r : ℝ := (1 / 2 : ℝ) * min (1 / Λ) B with hr_def
  have hmin_pos : 0 < min (1 / Λ) B := lt_min (by positivity) hB_pos
  have hr_pos : 0 < r := by positivity
  have hr_lt_min : r < min (1 / Λ) B := by linarith [hr_def]
  have hr_lt_invΛ : r < 1 / Λ := hr_lt_min.trans_le (min_le_left _ _)
  have hr_lt_B : r < B := hr_lt_min.trans_le (min_le_right _ _)
  have hr_lt1 : r < 1 := hr_lt_B.trans hB_lt1
  have hΛr_lt1 : Λ * r < 1 := (lt_div_iff₀' hΛ_pos).mp hr_lt_invΛ
  set ρ : ℝ := (1 / 2 : ℝ) * ((Λ / ω_bar) * r ^ (1 + ℓ)) with hρ_def
  have hρ_pos : 0 < ρ := by positivity
  have hρ_lt_bound : ρ < (Λ / ω_bar) * r ^ (1 + ℓ) := by
    have hpos_b : 0 < (Λ / ω_bar) * r ^ (1 + ℓ) := by positivity
    linarith [hρ_def]
  have hρ_lt1 : ρ < 1 := by
    have h1 : Λ / ω_bar ≤ Λ := div_le_self hΛ_pos.le hω_ge1
    have h2 : r ^ (1 + ℓ) ≤ r :=
      (pow_le_pow_of_le_one hr_pos.le hr_lt1.le (by omega)).trans_eq (pow_one r)
    have h3 : (Λ / ω_bar) * r ^ (1 + ℓ) ≤ Λ * r :=
      mul_le_mul h1 h2 (by positivity) hΛ_pos.le
    linarith
  set η : ℝ := r ^ (1 - (1 + (ℓ : ℝ)) * θ) * Λ ^ (1 - θ) * (2 * ω_bar) ^ θ
  have hη_pos : 0 < η := by positivity
  have hη_lt1 : η < 1 := by
    have hrpow_lt : r ^ (1 - (1 + (ℓ : ℝ)) * θ) < B ^ (1 - (1 + (ℓ : ℝ)) * θ) :=
      Real.rpow_lt_rpow hr_pos.le hr_lt_B hp_pos
    have hB_eq : B ^ (1 - (1 + (ℓ : ℝ)) * θ) =
        Real.exp (-((1 - θ) * Real.log Λ + θ * Real.log (2 * ω_bar))) := by
      dsimp only [B]
      rw [← Real.exp_mul, div_mul_cancel₀ _ hp_pos.ne']
    have hBpow_eq : B ^ (1 - (1 + (ℓ : ℝ)) * θ) * (Λ ^ (1 - θ) * (2 * ω_bar) ^ θ) = 1 := by
      rw [hB_eq, Real.rpow_def_of_pos hΛ_pos, Real.rpow_def_of_pos h2ω_pos, ← Real.exp_add,
        ← Real.exp_add, show -((1 - θ) * Real.log Λ + θ * Real.log (2 * ω_bar)) +
          (Real.log Λ * (1 - θ) + Real.log (2 * ω_bar) * θ) = 0 by ring, Real.exp_zero]
    calc η = r ^ (1 - (1 + (ℓ : ℝ)) * θ) * (Λ ^ (1 - θ) * (2 * ω_bar) ^ θ) := by ring
      _ < B ^ (1 - (1 + (ℓ : ℝ)) * θ) * (Λ ^ (1 - θ) * (2 * ω_bar) ^ θ) :=
          mul_lt_mul_of_pos_right hrpow_lt (by positivity)
      _ = 1 := hBpow_eq
  let V : ℕ → ℝ := weightedGradMeasure f x R σ ε r
  have hV_nonneg : ∀ m, 0 ≤ V m := weightedGradMeasure_nonneg f x R σ ε hr_pos
  set A_l : ℝ := max (1 / (r ^ (ℓ - 1) * σ)) (1 / r ^ ℓ)
  have hA_nn : 0 ≤ A_l := le_max_of_le_left (by positivity)
  set q : ℝ := Λ * r
  have hq_pos : 0 < q := mul_pos hΛ_pos hr_pos
  set B_V : ℝ := 2 * ω_bar * r ^ (-(ℓ : ℤ))
  have hBV_pos : 0 < B_V := by positivity
  have hq_le_BV : q ≤ B_V := by
    have h2 : (1 : ℝ) ≤ r ^ (-(ℓ : ℤ)) := by
      rw [_root_.zpow_neg, zpow_natCast]
      exact (one_le_inv₀ (pow_pos hr_pos ℓ)).mpr (pow_le_one₀ hr_pos.le hr_lt1.le)
    have h3 : (1 : ℝ) ≤ B_V := by dsimp only [B_V]; nlinarith
    linarith
  refine ⟨η, ⟨hη_pos, hη_lt1⟩, θ, ⟨hθ_pos, hθ_lt1⟩, ρ, ⟨hρ_pos, hρ_lt1⟩, A_l, hA_nn, V,
    hV_nonneg, norm_grad_le_mul_weightedGradMeasure f x R hσ0 hr_pos hr_lt1, fun k hcase ↦ ?_⟩
  let Ik : Finset ℕ := nonContractAllFinset f x R σ ε ρ k
  have hIk_sub : Ik ⊆ Finset.range k := nonContractAllFinset_subset_range f x R σ ε ρ k
  have hVk_le : V k ≤ q ^ (k - Ik.card) * B_V ^ Ik.card * V 0 :=
    seq_bound_of_finset hIk_sub hq_pos.le hBV_pos.le
      (fun m hm_lt hm_notin ↦ weightedGradMeasure_step_outside hℓ hf hconv hbd hL hlip
        hσ0 hε hω_ge1 hRi_le hr_pos hr_lt1 hρ_pos hρ_lt_bound.le hm_lt hm_notin)
      (fun m _ _ ↦ weightedGradMeasure_step_growth hℓ hf hconv hbd hL hlip
        hσ0 hε hω_ge1 hRi_le hr_pos hr_lt1 hΛr_lt1 m)
  have hk_card : Ik.card ≤ k := (Finset.card_le_card hIk_sub).trans_eq (Finset.card_range k)
  have hη_eq : η = q ^ (1 - θ) * B_V ^ θ := by
    have hr1 : r ^ (1 - (1 + (ℓ : ℝ)) * θ) = r ^ (1 - θ) * r ^ (-(ℓ : ℝ) * θ) := by
      rw [← Real.rpow_add hr_pos]
      congr 1; ring
    have hr2 : (r ^ (-(ℓ : ℤ))) ^ θ = r ^ (-(ℓ : ℝ) * θ) := by
      rw [← Real.rpow_intCast r (-(ℓ : ℤ)), ← Real.rpow_mul hr_pos.le]
      simp
    dsimp only [η, q, B_V]
    rw [Real.mul_rpow (x := Λ) (y := r) hΛ_pos.le hr_pos.le,
      Real.mul_rpow (x := 2 * ω_bar) (y := r ^ (-(ℓ : ℤ))) (by positivity) (by positivity),
      hr1, hr2]
    ring
  have hpow_eta : q ^ (k - Ik.card) * B_V ^ Ik.card ≤ η ^ k :=
    rpow_sub_mul_rpow_le_eta_pow hq_pos hBV_pos hq_le_BV hη_eq hk_card hcase
  exact hVk_le.trans (mul_le_mul_of_nonneg_right hpow_eta (hV_nonneg 0))

/-- Unconditional global $\mathcal{O}(k^{-2})$ convergence rate for the multilevel
gradient-regularized Newton method with row-nested restriction operators, establishing both an
explicit geometric/sublinear max bound and the asymptotic $\mathcal{O}(k^{-2})$ rate without
assumptions on fine-iteration frequency. -/
theorem rowNested_multilevel_rate {ℓ n : ℕ} {d : Fin ℓ → ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hℓ : 0 < ℓ) (hf : ContDiff ℝ 2 f)
    (hconv : ConvexOn ℝ Set.univ f) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hbd : Bornology.IsBounded (sublevelSet f x₀)) {L : ℝ} (hL : 0 < L)
    (hlip : ∀ x y, ‖hessianMatrix f x - hessianMatrix f y‖ ≤ L * ‖x - y‖)
    {R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ} [IsRowNested d R]
    {σ ε : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hσω : ∀ i : Fin ℓ, σ < ‖R i‖) (hε : 0 < ε)
    {x_star : EuclideanSpace ℝ (Fin n)} (hx_min : IsMinOn f Set.univ x_star) :
    (∃ η ∈ Set.Ioo (0 : ℝ) 1, ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∃ C₀ ≥ 0, ∃ C₁ > 0,
      ∀ k : ℕ, f (multilevelSeq f L R σ ε x₀ k) - f x_star ≤
        max (C₀ * η ^ k) (1 / (C₁ ^ 2 * (1 + θ * (k : ℝ) / 2) ^ 2))) ∧
    ((fun k ↦ f (multilevelSeq f L R σ ε x₀ k) - f x_star) =O[Filter.atTop]
      fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2) := by
  have hmax : ∃ η ∈ Set.Ioo (0 : ℝ) 1, ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∃ C₀ ≥ 0, ∃ C₁ > 0,
      ∀ k : ℕ, f (multilevelSeq f L R σ ε x₀ k) - f x_star ≤
        max (C₀ * η ^ k) (1 / (C₁ ^ 2 * (1 + θ * (k : ℝ) / 2) ^ 2)) := by
    obtain ⟨η, hη, θ, hθ, ρ, hρ, A_l, hA_nn, V, hV_nn, hgrad_le, hVk_bound⟩ :=
      rowNested_weighted_grad_bounds (R := R) hℓ hf hconv hbd hL hlip hσ0 hσ1 hε
    set x := multilevelSeq f L R σ ε x₀
    set D : ℝ := sublevelRadius f x₀ x_star
    have hD_nn : 0 ≤ D := sublevelRadius_nonneg f x₀ x_star
    have hgap_le : ∀ j, f (x j) - f x_star ≤ D * ‖∇ f (x j)‖ := fun j ↦
      sub_le_sublevelRadius_mul_norm_gradient hf hconv hbd x_star
        (multilevelSeq_mem_sublevelSet hf hconv hL hlip R σ ε x₀ j)
    rcases eq_or_lt_of_le hD_nn with hD0 | hD_pos
    · refine ⟨η, hη, θ, hθ, 0, le_rfl, 1, zero_lt_one, fun k ↦ ?_⟩
      have hzero : f (x k) - f x_star ≤ 0 := by
        have h := hgap_le k
        rw [← hD0, zero_mul] at h
        exact h
      exact (hzero.trans_eq (zero_mul (η ^ k)).symm).trans (le_max_left _ _)
    · set C₀ : ℝ := D * A_l * V 0
      have hC₀_nn : 0 ≤ C₀ := mul_nonneg (mul_nonneg hD_nn hA_nn) (hV_nn 0)
      set ζ : ℝ := maxOpNorm hℓ R
      have hζ_pos : 0 < ζ := maxOpNorm_pos hℓ R hσ0 hσω
      let C₁ : ℝ := Real.sqrt (ρ ^ 4 * σ ^ 3 / (32 * L * ζ ^ 3 * D ^ 3))
      have hρ0 : 0 < ρ := hρ.1
      have hC₁_pos : 0 < C₁ := Real.sqrt_pos.mpr (by positivity)
      refine ⟨η, hη, θ, hθ, C₀, hC₀_nn, C₁, hC₁_pos, fun k ↦ ?_⟩
      by_cases hcase :
          ((nonContractAllFinset f x R σ ε ρ k).card : ℝ) ≤ θ * (k : ℝ)
      · have hgap_case1 : f (x k) - f x_star ≤ C₀ * η ^ k := by
          calc f (x k) - f x_star ≤ D * ‖∇ f (x k)‖ := hgap_le k
            _ ≤ D * (A_l * V k) := mul_le_mul_of_nonneg_left (hgrad_le k) hD_nn
            _ ≤ D * (A_l * (η ^ k * V 0)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (hVk_bound k hcase) hA_nn) hD_nn
            _ = C₀ * η ^ k := by dsimp [C₀]; ring
        exact hgap_case1.trans (le_max_left _ _)
      · have hgt : θ * (k : ℝ) < (nonContractAllFinset f x R σ ε ρ k).card :=
          lt_of_not_ge hcase
        have hII := (multilevel_case_II hℓ hf hconv hbd hL hlip hσ0 hσω hρ.1 hθ.1 hx_min hgt).2
        exact hII.trans (le_max_right _ _)
  exact ⟨hmax, isBigO_inv_sq_of_max_bound
    (fun k ↦ sub_nonneg.mpr (hx_min (Set.mem_univ _))) hmax⟩

end RowNestedRate

/-! ### Concrete 3D non-quadratic intended-domain verification -/

section IntendedDomainExample

/-- Three-dimensional non-quadratic smooth convex objective
$f(x) = \|x\|^2 + \cos(x_0) - 1$ on $\mathbb{R}^3$ attaining its unique global minimum at $0$. -/
noncomputable def exampleObj (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ‖x‖ ^ 2 + Real.cos (x 0) - 1

/-- Unfolding equation for `exampleObj`. -/
theorem exampleObj_def (x : EuclideanSpace ℝ (Fin 3)) :
    exampleObj x = ‖x‖ ^ 2 + Real.cos (x 0) - 1 := rfl

/-- Strict monotonicity of the two-level coarse dimension profile `![1, 2]`. -/
theorem exampleDim_strictMono : StrictMono (![1, 2] : Fin 2 → ℕ) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢

/-- Both coarse dimensions in `![1, 2]` are strictly less than the ambient dimension `3`. -/
theorem exampleDim_lt (i : Fin 2) : (![1, 2] : Fin 2 → ℕ) i < 3 := by
  fin_cases i <;> decide

/-- Nested standard-basis index embeddings $S_0 = \{0\}$ and $S_1 = \{0, 1\}$ into `Fin 3`. -/
def exampleRowSelection (i : Fin 2) : Fin ((![1, 2] : Fin 2 → ℕ) i) ↪ Fin 3 :=
  ⟨Fin.castLE (exampleDim_lt i).le, Fin.castLE_injective _⟩

/-- Unfolding equation for `exampleRowSelection`. -/
theorem exampleRowSelection_def (i : Fin 2) :
    exampleRowSelection i = ⟨Fin.castLE (exampleDim_lt i).le, Fin.castLE_injective _⟩ := rfl

/-- Two-level row-nested standard-basis restriction operators on $\mathbb{R}^3$ with coarse
dimensions $d = (1, 2)$ selecting coordinates $S_0 = \{0\}$ and $S_1 = \{0, 1\}$. -/
def exampleRestrictions (i : Fin 2) : Matrix (Fin ((![1, 2] : Fin 2 → ℕ) i)) (Fin 3) ℝ :=
  basisRestriction exampleRowSelection i

/-- Unfolding equation for `exampleRestrictions`. -/
theorem exampleRestrictions_def (i : Fin 2) :
    exampleRestrictions i = basisRestriction exampleRowSelection i := rfl

/-- Initial iterate $x_0 = e_0 = (1, 0, 0)^\top \in \mathbb{R}^3$ for the intended-domain
verification. -/
noncomputable def exampleInit : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single (0 : Fin 3) (1 : ℝ)

/-- Unfolding equation for `exampleInit`. -/
theorem exampleInit_def : exampleInit = EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := rfl

/-- `exampleRestrictions` forms a row-nested restriction hierarchy with coarse dimensions
`![1, 2]` on $\mathbb{R}^3$. -/
instance instIsRowNestedExample : IsRowNested ![1, 2] exampleRestrictions := by
  refine isRowNested_basisRestriction exampleDim_strictMono exampleDim_lt exampleRowSelection ?_
  intro _ _ _ _
  exact Fin.ext rfl

/-- Every level of `exampleRestrictions` has full row rank `![1, 2] i`. -/
theorem rank_exampleRestrictions (i : Fin 2) :
    (exampleRestrictions i).rank = (![1, 2] : Fin 2 → ℕ) i :=
  rank_basisRestriction exampleRowSelection i

/-- Every level of `exampleRestrictions` has unit spectral norm `‖exampleRestrictions i‖ = 1`. -/
theorem opNorm_exampleRestrictions (i : Fin 2) : ‖exampleRestrictions i‖ = 1 :=
  opNorm_basisRestriction exampleRowSelection i (by fin_cases i <;> decide)

private lemma norm_sq_fin3 (x : EuclideanSpace ℝ (Fin 3)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]

/-- `exampleObj` is twice continuously differentiable (`C²`) on $\mathbb{R}^3$. -/
theorem contDiff_exampleObj : ContDiff ℝ 2 exampleObj := by
  let p0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let p2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 2
  have heq : exampleObj = fun x : EuclideanSpace ℝ (Fin 3) ↦
      (p0 x) ^ 2 + (p1 x) ^ 2 + (p2 x) ^ 2 + Real.cos (p0 x) - 1 := by
    ext x
    simp [exampleObj_def, norm_sq_fin3, p0, p1, p2]
  rw [heq]
  exact ((((p0.contDiff.pow 2).add (p1.contDiff.pow 2)).add (p2.contDiff.pow 2)).add
    (Real.contDiff_cos.comp p0.contDiff)).sub contDiff_const

/-- `exampleObj` is convex on $\mathbb{R}^3$. -/
theorem convexOn_exampleObj : ConvexOn ℝ Set.univ exampleObj := by
  let g0 : ℝ → ℝ := fun t ↦ t ^ 2 + Real.cos t - 1
  let gsq : ℝ → ℝ := fun t ↦ t ^ 2
  have hg0_hd : ∀ t : ℝ, HasDerivAt g0 (2 * t - Real.sin t) t := fun t ↦ by
    have h := ((hasDerivAt_pow 2 t).add (Real.hasDerivAt_cos t)).sub_const (1 : ℝ)
    convert h using 1
    ring
  have hg0_conv : ConvexOn ℝ Set.univ g0 := by
    refine Monotone.convexOn_univ_of_deriv (fun t ↦ (hg0_hd t).differentiableAt) ?_
    intro a b hab
    rw [(hg0_hd a).deriv, (hg0_hd b).deriv]
    have hsin : Real.sin b - Real.sin a ≤ b - a :=
      (le_abs_self _).trans ((Real.abs_sin_sub_sin_le b a).trans_eq
        (abs_of_nonneg (sub_nonneg.mpr hab)))
    linarith
  have hgsq_hd : ∀ t : ℝ, HasDerivAt gsq (2 * t) t := fun t ↦ by
    simpa using hasDerivAt_pow 2 t
  have hgsq_conv : ConvexOn ℝ Set.univ gsq := by
    refine Monotone.convexOn_univ_of_deriv (fun t ↦ (hgsq_hd t).differentiableAt) ?_
    intro a b hab
    rw [(hgsq_hd a).deriv, (hgsq_hd b).deriv]
    linarith
  have h0 : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 3) ↦ g0 (x 0)) :=
    hg0_conv.comp_linearMap (EuclideanSpace.projₗ 0)
  have h1 : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 3) ↦ gsq (x 1)) :=
    hgsq_conv.comp_linearMap (EuclideanSpace.projₗ 1)
  have h2 : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 3) ↦ gsq (x 2)) :=
    hgsq_conv.comp_linearMap (EuclideanSpace.projₗ 2)
  have hsum := (h0.add h1).add h2
  have heq : (fun x : EuclideanSpace ℝ (Fin 3) ↦ g0 (x 0) + gsq (x 1) + gsq (x 2)) =
      exampleObj := by
    ext x
    simp only [exampleObj_def, norm_sq_fin3, g0, gsq]
    ring
  simpa [Pi.add_def, heq] using hsum

/-- The initial sublevel set $\mathcal{L}(x_0)$ of `exampleObj` at `exampleInit` is bounded. -/
theorem isBounded_sublevelSet_exampleObj :
    Bornology.IsBounded (sublevelSet exampleObj exampleInit) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt (exampleObj exampleInit + 2), fun x hx ↦ ?_⟩
  have hle : exampleObj x ≤ exampleObj exampleInit := (mem_sublevelSet_iff _ _ _).mp hx
  have hcos : -1 ≤ Real.cos (x 0) := Real.neg_one_le_cos (x 0)
  have hsq : ‖x‖ ^ 2 ≤ exampleObj exampleInit + 2 := by
    rw [exampleObj_def] at hle
    linarith
  exact Real.le_sqrt_of_sq_le hsq

/-- `0` is a global minimizer of `exampleObj` on $\mathbb{R}^3$. -/
theorem isMinOn_exampleObj_zero : IsMinOn exampleObj Set.univ 0 := by
  intro x _
  change exampleObj 0 ≤ exampleObj x
  have h0 : exampleObj 0 = 0 := by simp [exampleObj_def]
  rw [h0, exampleObj_def, norm_sq_fin3]
  have hcos := Real.one_sub_sq_div_two_le_cos (x := x 0)
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]

private lemma hasGradientAt_exampleObj (x : EuclideanSpace ℝ (Fin 3)) :
    HasGradientAt exampleObj
      ((2 : ℝ) • x - Real.sin (x 0) • EuclideanSpace.single (0 : Fin 3) 1) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let p0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hnorm : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ ^ 2)
      ((2 : ℕ) • innerSL ℝ x) x := by
    simpa [sub_zero] using TauCeti.hasFDerivAt_norm_sq_sub (0 : EuclideanSpace ℝ (Fin 3)) x
  have hcos := (Real.hasDerivAt_cos (p0 x)).comp_hasFDerivAt x p0.hasFDerivAt
  have htot : HasFDerivAt exampleObj
      ((2 : ℕ) • innerSL ℝ x + (-Real.sin (p0 x)) • p0) x :=
    ((hnorm.add hcos).sub_const 1).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  refine htot.congr_fderiv ?_
  ext v
  simp only [toDual_apply_apply, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
    add_apply, smul_apply, nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply,
    p0, EuclideanSpace.coe_proj, EuclideanSpace.inner_single_left, one_mul]
  ring

private lemma gradient_exampleObj (x : EuclideanSpace ℝ (Fin 3)) :
    ∇ exampleObj x = (2 : ℝ) • x - Real.sin (x 0) • EuclideanSpace.single (0 : Fin 3) 1 :=
  (hasGradientAt_exampleObj x).gradient

private lemma hessianMatrix_exampleObj (x : EuclideanSpace ℝ (Fin 3)) :
    hessianMatrix exampleObj x =
      Matrix.diagonal (fun j : Fin 3 ↦ if j = 0 then 2 - Real.cos (x 0) else 2) := by
  let p0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (0 : Fin 3) 1
  let L_e0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := (ContinuousLinearMap.id ℝ ℝ).smulRight e0
  have hgrad_fd : HasFDerivAt (∇ exampleObj)
      ((2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) -
        L_e0.comp (Real.cos (p0 x) • p0)) x := by
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ (2 : ℝ) • y)
        ((2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) x :=
      ((2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))).hasFDerivAt
    have hsin := (Real.hasDerivAt_sin (p0 x)).comp_hasFDerivAt x p0.hasFDerivAt
    have h2 := L_e0.hasFDerivAt.comp x hsin
    exact (h1.sub h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
      change ∇ exampleObj y = (2 : ℝ) • y - Real.sin (y 0) • e0
      exact gradient_exampleObj y)
  have hdf : DifferentiableAt ℝ (fderiv ℝ exampleObj) x := by
    let D := (InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin 3))).toContinuousLinearEquiv.toContinuousLinearMap
    have hcomp : DifferentiableAt ℝ (fun y ↦ D (∇ exampleObj y)) x :=
      D.differentiableAt.comp x hgrad_fd.differentiableAt
    exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
      change fderiv ℝ exampleObj y = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3)))
        (∇ exampleObj y)
      rw [(hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_exampleObj y)).fderiv,
        gradient_exampleObj y])
  ext j k
  rw [hessianMatrix_eq_fderiv_gradient hdf j k, hgrad_fd.fderiv]
  fin_cases j <;> fin_cases k <;>
    simp [p0, e0, L_e0]

/-- `hessianMatrix exampleObj` is Lipschitz continuous on $\mathbb{R}^3$ with constant $L = 1$. -/
theorem hessianLip_exampleObj (x y : EuclideanSpace ℝ (Fin 3)) :
    ‖hessianMatrix exampleObj x - hessianMatrix exampleObj y‖ ≤ 1 * ‖x - y‖ := by
  have hsub : hessianMatrix exampleObj x - hessianMatrix exampleObj y =
      Matrix.diagonal (fun j : Fin 3 ↦ if j = 0 then Real.cos (y 0) - Real.cos (x 0) else 0) := by
    ext j k
    simp only [hessianMatrix_exampleObj, Matrix.sub_apply, Matrix.diagonal_apply]
    split_ifs <;> ring
  rw [hsub, Matrix.l2_opNorm_diagonal, one_mul]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg (x - y))).mpr fun j ↦ ?_
  split_ifs with hj
  · rw [Real.norm_eq_abs, abs_sub_comm]
    exact (Real.abs_cos_sub_cos_le (x 0) (y 0)).trans (PiLp.norm_apply_le (x - y) 0)
  · simp [norm_nonneg (x - y)]

private lemma gradient_exampleInit_eq :
    ∇ exampleObj exampleInit = (2 - Real.sin 1) • EuclideanSpace.single (0 : Fin 3) 1 := by
  rw [gradient_exampleObj, exampleInit_def, sub_smul]
  simp

private lemma norm_gradient_exampleInit_eq :
    ‖∇ exampleObj exampleInit‖ = 2 - Real.sin 1 := by
  have hpos : 0 ≤ 2 - Real.sin 1 := by linarith [Real.sin_le_one 1]
  have he0 : ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = 1 := by simp
  rw [gradient_exampleInit_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hpos, he0, mul_one]

/-- Coarsest level `0` is eligible at the initial iterate `exampleInit` for `σ = 1 / 2` and
`ε = 1 / 4`, confirming that iteration `0` genuinely executes a coarse regularized Newton step. -/
theorem isLevelEligible_exampleInit :
    isLevelEligible exampleObj exampleRestrictions (1 / 2) (1 / 4) 0 exampleInit := by
  have hpos : 1 ≤ 2 - Real.sin 1 := by linarith [Real.sin_le_one 1]
  have hnorm_Rg : ‖(exampleRestrictions 0).toEuclideanLin (∇ exampleObj exampleInit)‖ =
      2 - Real.sin 1 := by
    have hsq : ‖(exampleRestrictions 0).toEuclideanLin (∇ exampleObj exampleInit)‖ ^ 2 =
        (2 - Real.sin 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      let r0 : Fin ((![1, 2] : Fin 2 → ℕ) 0) := ⟨0, by decide⟩
      have huniv : (Finset.univ : Finset (Fin ((![1, 2] : Fin 2 → ℕ) 0))) = {r0} := by
        ext r; fin_cases r; rfl
      rw [huniv, Finset.sum_singleton]
      change ‖(exampleRestrictions 0 *ᵥ (∇ exampleObj exampleInit).ofLp) r0‖ ^ 2 = _
      rw [gradient_exampleInit_eq]
      simp only [r0, exampleRestrictions_def, basisRestriction_def, exampleRowSelection_def,
        Matrix.mulVec, dotProduct, Matrix.of_apply, Function.Embedding.coeFn_mk]
      rw [Fin.sum_univ_three]
      simp
    exact (sq_eq_sq₀ (norm_nonneg _) (by linarith)).mp hsq
  rw [isLevelEligible_iff, norm_gradient_exampleInit_eq, hnorm_Rg]
  exact ⟨by linarith, by linarith⟩

/-- The sublevel gradient supremum `gradSup exampleObj exampleInit` is strictly positive. -/
theorem gradSup_exampleInit_pos : 0 < gradSup exampleObj exampleInit := by
  have hpos : 1 ≤ 2 - Real.sin 1 := by linarith [Real.sin_le_one 1]
  have hle := norm_gradient_le_gradSup contDiff_exampleObj isBounded_sublevelSet_exampleObj
    (self_mem_sublevelSet exampleObj exampleInit)
  rw [norm_gradient_exampleInit_eq] at hle
  linarith

/-- Direct instantiation of `rowNested_multilevel_rate` on the 3D non-quadratic objective
`exampleObj` with two row-nested coordinate restrictions `exampleRestrictions` (`d = ![1, 2]`),
initial iterate `exampleInit`, Lipschitz constant `L = 1`, `σ = 1 / 2`, `ε = 1 / 4`, and global
minimizer `0`. -/
theorem example_rowNested_multilevel_rate :
    (∃ η ∈ Set.Ioo (0 : ℝ) 1, ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∃ C₀ ≥ 0, ∃ C₁ > 0,
      ∀ k : ℕ,
        exampleObj (multilevelSeq exampleObj 1 exampleRestrictions (1 / 2) (1 / 4)
          exampleInit k) - exampleObj 0 ≤
          max (C₀ * η ^ k) (1 / (C₁ ^ 2 * (1 + θ * (k : ℝ) / 2) ^ 2))) ∧
    ((fun k ↦
        exampleObj (multilevelSeq exampleObj 1 exampleRestrictions (1 / 2) (1 / 4)
          exampleInit k) - exampleObj 0) =O[Filter.atTop]
      fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2) :=
  rowNested_multilevel_rate (by decide) contDiff_exampleObj convexOn_exampleObj
    isBounded_sublevelSet_exampleObj zero_lt_one hessianLip_exampleObj
    (by norm_num) (by norm_num)
    (fun i ↦ by rw [opNorm_exampleRestrictions i]; norm_num)
    (by norm_num) isMinOn_exampleObj_zero

/-- Direct instantiation of `twoLevel_mixed_rate` on the 3D non-quadratic objective `exampleObj`
with coarse restriction `exampleRestrictions 0` (`d = 1`), initial iterate `exampleInit`,
`L = 1`, `σ = 1 / 2`, `ε = 1 / 4`, and global minimizer `0`. -/
theorem example_twoLevel_mixed_rate :
    (∃ η ∈ Set.Ioo (0 : ℝ) 1, ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∃ C₀ ≥ 0, ∃ C₁ > 0,
      ∀ k : ℕ,
        exampleObj (twoLevelSeq exampleObj 1 (exampleRestrictions 0) (1 / 2) (1 / 4)
          exampleInit k) - exampleObj 0 ≤
          max (C₀ * η ^ k) (1 / (C₁ ^ 2 * (1 + θ * (k : ℝ) / 2) ^ 2))) ∧
    ((fun k ↦
        exampleObj (twoLevelSeq exampleObj 1 (exampleRestrictions 0) (1 / 2) (1 / 4)
          exampleInit k) - exampleObj 0) =O[Filter.atTop]
      fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2) :=
  twoLevel_mixed_rate contDiff_exampleObj convexOn_exampleObj
    isBounded_sublevelSet_exampleObj zero_lt_one hessianLip_exampleObj (exampleRestrictions 0)
    (by norm_num) (by rw [opNorm_exampleRestrictions 0]; norm_num)
    (by norm_num) isMinOn_exampleObj_zero

/-- Direct instantiation of `multilevel_finite_coarse` on `exampleObj` and
`exampleRestrictions`. -/
theorem example_multilevel_finite_coarse :
    (multilevelAllCoarse exampleObj
      (multilevelSeq exampleObj 1 exampleRestrictions (1 / 2) (1 / 4) exampleInit)
      exampleRestrictions (1 / 2) (1 / 4)).Finite :=
  multilevel_finite_coarse (by decide) contDiff_exampleObj convexOn_exampleObj
    isBounded_sublevelSet_exampleObj zero_lt_one hessianLip_exampleObj
    (by norm_num) (fun i ↦ by rw [opNorm_exampleRestrictions i]; norm_num) (by norm_num)

/-- Direct instantiation of `multilevel_unconditional_rate` on `exampleObj` and
`exampleRestrictions`. -/
theorem example_multilevel_unconditional_rate :
    ((fun k ↦
        exampleObj (multilevelSeq exampleObj 1 exampleRestrictions (1 / 2) (1 / 4)
          exampleInit k) - exampleObj 0) =O[Filter.atTop]
      fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2) :=
  multilevel_unconditional_rate (by decide) contDiff_exampleObj convexOn_exampleObj
    isBounded_sublevelSet_exampleObj zero_lt_one hessianLip_exampleObj
    (by norm_num) (fun i ↦ by rw [opNorm_exampleRestrictions i]; norm_num)
    (by norm_num) isMinOn_exampleObj_zero

end IntendedDomainExample

end Papers.arxiv_2610_35195
