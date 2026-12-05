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
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Interval.Set.Basic
public import Papers.arxiv_2610_35195.TwoLevel

import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Cross-Level Gradient Stability and Mixed Two-Level Convergence

Formalization under standard Lean axioms of the cross-level full-gradient stability estimate and
the global $\mathcal{O}(k^{-2})$ convergence rate of the mixed two-level gradient-regularized
Newton method (TLRN) under arbitrary coarse/fine switching:

1. **Cross-level full-gradient stability (Lemma 2.4)**: `norm_grad_succ_le_of_coarse`, bounding the
   full gradient norm $\|\nabla f(x_{k+1})\| \le M_{\mathcal{C}} \|\nabla f(x_k)\|$ across any
   coarse step of `twoLevelSeq` using `coarseGradBound`.
2. **Level-dependent weighted gradient measure**: `twoLevelLyapunov` ($V_m$), gradient comparison
   `norm_grad_le_mul_twoLevelLyapunov`, uniform contraction `twoLevelLyapunov_succ_le_of_notMem`
   outside $\mathcal{I}^k(\rho)$ across all four coarse/fine transitions, and uniform growth bound
   `twoLevelLyapunov_succ_le_of_mem`.
3. **Mixed two-level global convergence (Theorem 2.5)**: unified $3/2$-power objective decrease on
   non-contractive steps and `twoLevel_mixed_rate`, establishing both the explicit
   $\max(C_0 \eta^k, \frac{1}{C_1^2 (1 + \theta k / 2)^2})$ bound and the asymptotic
   $\mathcal{O}(k^{-2})$ optimality-gap rate.

## Main declarations

- `Papers.arxiv_2610_35195.norm_grad_succ_le_of_coarse`: full-gradient stability across coarse
  iterations of `twoLevelSeq` (Lemma 2.4).
- `Papers.arxiv_2610_35195.twoLevelLyapunov`: level-dependent weighted gradient measure $V_m$.
- `Papers.arxiv_2610_35195.twoLevel_mixed_rate`: explicit geometric/sublinear bound and global
  $\mathcal{O}(k^{-2})$ convergence rate for `twoLevelSeq` (Theorem 2.5).

## Source correspondence

Anchored to `main_article.tex` (`arXiv:2610.35195`):
- Section 2.1, Lemma 2.4:
  `norm_grad_succ_le_of_coarse` (stated with `coarseGradBound`).
- Section 2.1, Theorem 2.5: `twoLevelLyapunov`, `norm_grad_le_mul_twoLevelLyapunov`,
  `twoLevelLyapunov_succ_le_of_notMem`, `twoLevelLyapunov_succ_le_of_mem`, `twoLevel_mixed_rate`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_35195

open Filter InnerProductSpace Matrix Optimization Set
open scoped Gradient Matrix.Norms.L2Operator RealInnerProductSpace

/-! ### Cross-level full-gradient stability (Lemma 2.4) -/

section CrossLevelStability

variable {d n : ℕ}

/-- Full-gradient stability $\|\nabla f(x_{k+1})\| \le M_{\mathcal{C}} \|\nabla f(x_k)\|$
across any coarse iteration of `twoLevelSeq`. -/
theorem norm_grad_succ_le_of_coarse {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (hconv : ConvexOn ℝ Set.univ f)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hbd : Bornology.IsBounded (sublevelSet f x₀))
    {L : ℝ} (hL : 0 < L)
    (hlip : ∀ x y, ‖hessianMatrix f x - hessianMatrix f y‖ ≤ L * ‖x - y‖)
    (R : Matrix (Fin d) (Fin n) ℝ) (σ : ℝ) {ε : ℝ} (hε : 0 < ε) {k : ℕ}
    (hk : isTwoLevelCoarse f R σ ε (twoLevelSeq f L R σ ε x₀ k)) :
    ‖∇ f (twoLevelSeq f L R σ ε x₀ (k + 1))‖ ≤
      coarseGradBound f x₀ L ε R * ‖∇ f (twoLevelSeq f L R σ ε x₀ k)‖ := by
  rw [twoLevelSeq_succ, twoLevelStep_of_coarse hk]
  exact norm_grad_coarseStep_le hf hconv hbd hL hlip R hε
    (twoLevelSeq_mem_sublevelSet hf hconv hL hlip R σ ε x₀ k) hk.2

end CrossLevelStability

/-! ### Level-dependent weighted gradient measure -/

section WeightedGradientMeasure

variable {d n : ℕ}

/-- Level-dependent weighted gradient measure along `twoLevelSeq`: equals $\|R \nabla f(x_m)\|$
on coarse iterations and $t \|\nabla f(x_m)\|$ on fine iterations. -/
noncomputable def twoLevelLyapunov (f : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ)
    (R : Matrix (Fin d) (Fin n) ℝ) (σ ε t : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (m : ℕ) : ℝ :=
  @ite _ (isTwoLevelCoarse f R σ ε (twoLevelSeq f L R σ ε x₀ m))
    (Classical.propDecidable _)
    ‖R.toEuclideanLin (∇ f (twoLevelSeq f L R σ ε x₀ m))‖
    (t * ‖∇ f (twoLevelSeq f L R σ ε x₀ m)‖)

theorem twoLevelLyapunov_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ)
    (R : Matrix (Fin d) (Fin n) ℝ) (σ ε t : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (m : ℕ) :
    twoLevelLyapunov f L R σ ε t x₀ m =
      @ite _ (isTwoLevelCoarse f R σ ε (twoLevelSeq f L R σ ε x₀ m))
        (Classical.propDecidable _)
        ‖R.toEuclideanLin (∇ f (twoLevelSeq f L R σ ε x₀ m))‖
        (t * ‖∇ f (twoLevelSeq f L R σ ε x₀ m)‖) := rfl

/-- Value of `twoLevelLyapunov` on a coarse iterate. -/
theorem twoLevelLyapunov_of_coarse {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    {R : Matrix (Fin d) (Fin n) ℝ} {σ ε t : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {m : ℕ}
    (hm : isTwoLevelCoarse f R σ ε (twoLevelSeq f L R σ ε x₀ m)) :
    twoLevelLyapunov f L R σ ε t x₀ m =
      ‖R.toEuclideanLin (∇ f (twoLevelSeq f L R σ ε x₀ m))‖ := by
  rw [twoLevelLyapunov_def]
  exact ite_eq_left_of_eq_true _ _ (eq_true hm)

/-- Value of `twoLevelLyapunov` on a fine iterate. -/
theorem twoLevelLyapunov_of_fine {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    {R : Matrix (Fin d) (Fin n) ℝ} {σ ε t : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {m : ℕ}
    (hm : ¬ isTwoLevelCoarse f R σ ε (twoLevelSeq f L R σ ε x₀ m)) :
    twoLevelLyapunov f L R σ ε t x₀ m =
      t * ‖∇ f (twoLevelSeq f L R σ ε x₀ m)‖ := by
  rw [twoLevelLyapunov_def]
  exact ite_eq_right_of_eq_false _ _ (eq_false hm)

/-- Nonnegativity of `twoLevelLyapunov` when $t \ge 0$. -/
theorem twoLevelLyapunov_nonneg (f : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ)
    (R : Matrix (Fin d) (Fin n) ℝ) (σ ε : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (x₀ : EuclideanSpace ℝ (Fin n)) (m : ℕ) :
    0 ≤ twoLevelLyapunov f L R σ ε t x₀ m := by
  by_cases hm : isTwoLevelCoarse f R σ ε (twoLevelSeq f L R σ ε x₀ m)
  · rw [twoLevelLyapunov_of_coarse hm]; exact norm_nonneg _
  · rw [twoLevelLyapunov_of_fine hm]; exact mul_nonneg ht (norm_nonneg _)

/-- Full-gradient upper bound $\|\nabla f(x_m)\| \le \max(\sigma^{-1}, t^{-1}) V_m$ for all
iterates `m`. -/
theorem norm_grad_le_mul_twoLevelLyapunov (f : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ)
    (R : Matrix (Fin d) (Fin n) ℝ) {σ : ℝ} (hσ : 0 < σ) (ε : ℝ) {t : ℝ} (ht : 0 < t)
    (x₀ : EuclideanSpace ℝ (Fin n)) (m : ℕ) :
    ‖∇ f (twoLevelSeq f L R σ ε x₀ m)‖ ≤
      max (1 / σ) (1 / t) * twoLevelLyapunov f L R σ ε t x₀ m := by
  by_cases hm : isTwoLevelCoarse f R σ ε (twoLevelSeq f L R σ ε x₀ m)
  · rw [twoLevelLyapunov_of_coarse hm]
    have h1 : ‖∇ f (twoLevelSeq f L R σ ε x₀ m)‖ ≤
        (1 / σ) * ‖R.toEuclideanLin (∇ f (twoLevelSeq f L R σ ε x₀ m))‖ := by
      rw [one_div_mul_eq_div, le_div_iff₀ hσ, mul_comm]
      exact hm.1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · rw [twoLevelLyapunov_of_fine hm]
    have h1 : ‖∇ f (twoLevelSeq f L R σ ε x₀ m)‖ =
        (1 / t) * (t * ‖∇ f (twoLevelSeq f L R σ ε x₀ m)‖) := by
      rw [← mul_assoc, one_div_mul_cancel ht.ne', one_mul]
    exact h1.le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (mul_nonneg ht.le (norm_nonneg _)))

/-- One-step contraction $V_{m+1} \le q V_m$ on contractive iterations
$m \in \{0, \ldots, k - 1\} \setminus \mathcal{I}^k(\rho)$ across all four coarse/fine
transitions. -/
theorem twoLevelLyapunov_succ_le_of_notMem {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (hconv : ConvexOn ℝ Set.univ f)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hbd : Bornology.IsBounded (sublevelSet f x₀))
    {L : ℝ} (hL : 0 < L)
    (hlip : ∀ x y, ‖hessianMatrix f x - hessianMatrix f y‖ ≤ L * ‖x - y‖)
    (R : Matrix (Fin d) (Fin n) ℝ) {σ ε t : ℝ} (hσ : 0 < σ) (hε : 0 < ε) (ht : 0 < t)
    (ρ : ℝ) {k m : ℕ} (hm_lt : m < k)
    (hm_notin : m ∉ twoLevelNonContractFinset f L R σ ε x₀ ρ k) :
    twoLevelLyapunov f L R σ ε t x₀ (m + 1) ≤
      max ρ (max (t * coarseGradBound f x₀ L ε R / σ) (‖R‖ * ρ / t)) *
        twoLevelLyapunov f L R σ ε t x₀ m := by
  set x := twoLevelSeq f L R σ ε x₀
  set M_C := coarseGradBound f x₀ L ε R
  have hMC_pos : 0 < M_C := lt_of_lt_of_le zero_lt_one (one_le_coarseGradBound f x₀ L ε R)
  by_cases hmC : isTwoLevelCoarse f R σ ε (x m)
  · rw [twoLevelLyapunov_of_coarse hmC]
    have hm_not_IC : m ∉ twoLevelNonContractCoarseFinset f L R σ ε x₀ ρ k :=
      fun h ↦ hm_notin ((mem_twoLevelNonContractFinset f L R σ ε x₀ ρ k m).mpr (Or.inl h))
    have hR_le : ‖R.toEuclideanLin (∇ f (x (m + 1)))‖ ≤ ρ * ‖R.toEuclideanLin (∇ f (x m))‖ := by
      refine le_of_not_gt fun hlt ↦ hm_not_IC ?_
      exact (mem_twoLevelNonContractCoarseFinset f L R σ ε x₀ ρ k m).mpr
        ⟨(mem_twoLevelCoarseFinset f L R σ ε x₀ k m).mpr ⟨hm_lt, hmC⟩, hlt⟩
    by_cases hm1C : isTwoLevelCoarse f R σ ε (x (m + 1))
    · rw [twoLevelLyapunov_of_coarse hm1C]
      exact hR_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    · rw [twoLevelLyapunov_of_fine hm1C]
      have hmc := norm_grad_succ_le_of_coarse hf hconv hbd hL hlip R σ hε hmC
      have hsig : ‖∇ f (x m)‖ ≤ ‖R.toEuclideanLin (∇ f (x m))‖ / σ :=
        (le_div_iff₀ hσ).mpr (by rw [mul_comm]; exact hmC.1)
      have hbound : t * ‖∇ f (x (m + 1))‖ ≤ (t * M_C / σ) * ‖R.toEuclideanLin (∇ f (x m))‖ := by
        calc t * ‖∇ f (x (m + 1))‖
            ≤ t * (M_C * ‖∇ f (x m)‖) := mul_le_mul_of_nonneg_left hmc ht.le
          _ ≤ t * (M_C * (‖R.toEuclideanLin (∇ f (x m))‖ / σ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsig hMC_pos.le) ht.le
          _ = (t * M_C / σ) * ‖R.toEuclideanLin (∇ f (x m))‖ := by ring
      exact hbound.trans (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg _))
  · rw [twoLevelLyapunov_of_fine hmC]
    have hm_not_IF : m ∉ twoLevelNonContractFineFinset f L R σ ε x₀ ρ k :=
      fun h ↦ hm_notin ((mem_twoLevelNonContractFinset f L R σ ε x₀ ρ k m).mpr (Or.inr h))
    have hg_le : ‖∇ f (x (m + 1))‖ ≤ ρ * ‖∇ f (x m)‖ := by
      refine le_of_not_gt fun hlt ↦ hm_not_IF ?_
      exact (mem_twoLevelNonContractFineFinset f L R σ ε x₀ ρ k m).mpr
        ⟨(mem_twoLevelFineFinset f L R σ ε x₀ k m).mpr ⟨hm_lt, hmC⟩, hlt⟩
    by_cases hm1C : isTwoLevelCoarse f R σ ε (x (m + 1))
    · rw [twoLevelLyapunov_of_coarse hm1C]
      have hbound : ‖R.toEuclideanLin (∇ f (x (m + 1)))‖ ≤
          (‖R‖ * ρ / t) * (t * ‖∇ f (x m)‖) := by
        calc ‖R.toEuclideanLin (∇ f (x (m + 1)))‖
            ≤ ‖R‖ * ‖∇ f (x (m + 1))‖ := R.l2_opNorm_mulVec _
          _ ≤ ‖R‖ * (ρ * ‖∇ f (x m)‖) := mul_le_mul_of_nonneg_left hg_le (norm_nonneg R)
          _ = (‖R‖ * ρ / t) * (t * ‖∇ f (x m)‖) := by field_simp [ht.ne']
      exact hbound.trans (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_right _ _)) (mul_nonneg ht.le (norm_nonneg _)))
    · rw [twoLevelLyapunov_of_fine hm1C]
      calc t * ‖∇ f (x (m + 1))‖
          ≤ t * (ρ * ‖∇ f (x m)‖) := mul_le_mul_of_nonneg_left hg_le ht.le
        _ = ρ * (t * ‖∇ f (x m)‖) := by ring
        _ ≤ max ρ (max (t * M_C / σ) (‖R‖ * ρ / t)) * (t * ‖∇ f (x m)‖) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg ht.le (norm_nonneg _))

/-- Uniform one-step growth bound $V_{m+1} \le B V_m$ across all four coarse/fine transitions. -/
theorem twoLevelLyapunov_succ_le_of_mem {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (hconv : ConvexOn ℝ Set.univ f)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hbd : Bornology.IsBounded (sublevelSet f x₀))
    {L : ℝ} (hL : 0 < L)
    (hlip : ∀ x y, ‖hessianMatrix f x - hessianMatrix f y‖ ≤ L * ‖x - y‖)
    (R : Matrix (Fin d) (Fin n) ℝ) {σ ε t : ℝ} (hσ : 0 < σ) (hε : 0 < ε) (ht : 0 < t)
    (m : ℕ) :
    twoLevelLyapunov f L R σ ε t x₀ (m + 1) ≤
      max 2 (max (2 * ‖R‖ / t) (t * coarseGradBound f x₀ L ε R / σ)) *
        twoLevelLyapunov f L R σ ε t x₀ m := by
  set x := twoLevelSeq f L R σ ε x₀
  set M_C := coarseGradBound f x₀ L ε R
  have hMC_pos : 0 < M_C := lt_of_lt_of_le zero_lt_one (one_le_coarseGradBound f x₀ L ε R)
  by_cases hmC : isTwoLevelCoarse f R σ ε (x m)
  · rw [twoLevelLyapunov_of_coarse hmC]
    by_cases hm1C : isTwoLevelCoarse f R σ ε (x (m + 1))
    · rw [twoLevelLyapunov_of_coarse hm1C]
      exact (twoLevelSeq_coarse_grad_le hf hconv hL hlip R σ ε x₀ hmC).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    · rw [twoLevelLyapunov_of_fine hm1C]
      have hmc := norm_grad_succ_le_of_coarse hf hconv hbd hL hlip R σ hε hmC
      have hsig : ‖∇ f (x m)‖ ≤ ‖R.toEuclideanLin (∇ f (x m))‖ / σ :=
        (le_div_iff₀ hσ).mpr (by rw [mul_comm]; exact hmC.1)
      have hbound : t * ‖∇ f (x (m + 1))‖ ≤ (t * M_C / σ) * ‖R.toEuclideanLin (∇ f (x m))‖ := by
        calc t * ‖∇ f (x (m + 1))‖
            ≤ t * (M_C * ‖∇ f (x m)‖) := mul_le_mul_of_nonneg_left hmc ht.le
          _ ≤ t * (M_C * (‖R.toEuclideanLin (∇ f (x m))‖ / σ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsig hMC_pos.le) ht.le
          _ = (t * M_C / σ) * ‖R.toEuclideanLin (∇ f (x m))‖ := by ring
      exact hbound.trans (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg _))
  · rw [twoLevelLyapunov_of_fine hmC]
    have hmf := twoLevelSeq_fine_grad_le hf hconv hL hlip R σ ε x₀ hmC
    by_cases hm1C : isTwoLevelCoarse f R σ ε (x (m + 1))
    · rw [twoLevelLyapunov_of_coarse hm1C]
      have hbound : ‖R.toEuclideanLin (∇ f (x (m + 1)))‖ ≤
          (2 * ‖R‖ / t) * (t * ‖∇ f (x m)‖) := by
        calc ‖R.toEuclideanLin (∇ f (x (m + 1)))‖
            ≤ ‖R‖ * ‖∇ f (x (m + 1))‖ := R.l2_opNorm_mulVec _
          _ ≤ ‖R‖ * (2 * ‖∇ f (x m)‖) := mul_le_mul_of_nonneg_left hmf (norm_nonneg R)
          _ = (2 * ‖R‖ / t) * (t * ‖∇ f (x m)‖) := by field_simp [ht.ne']
      exact hbound.trans (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_right _ _)) (mul_nonneg ht.le (norm_nonneg _)))
    · rw [twoLevelLyapunov_of_fine hm1C]
      calc t * ‖∇ f (x (m + 1))‖
          ≤ t * (2 * ‖∇ f (x m)‖) := mul_le_mul_of_nonneg_left hmf ht.le
        _ = 2 * (t * ‖∇ f (x m)‖) := by ring
        _ ≤ max 2 (max (2 * ‖R‖ / t) (t * M_C / σ)) * (t * ‖∇ f (x m)‖) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg ht.le (norm_nonneg _))

end WeightedGradientMeasure

/-! ### Mixed two-level global convergence (Theorem 2.5) -/

section MixedTwoLevelConvergence

variable {d n : ℕ}

private lemma twoLevel_mixed_case2_step {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (hconv : ConvexOn ℝ Set.univ f)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hbd : Bornology.IsBounded (sublevelSet f x₀))
    {L : ℝ} (hL : 0 < L)
    (hlip : ∀ x y, ‖hessianMatrix f x - hessianMatrix f y‖ ≤ L * ‖x - y‖)
    (R : Matrix (Fin d) (Fin n) ℝ) {σ ε ρ D C₁ : ℝ}
    (hσ0 : 0 < σ) (hσω : σ < ‖R‖) (hε : 0 < ε) (hρ : 0 < ρ) (hD : 0 < D)
    {x_star : EuclideanSpace ℝ (Fin n)} (hD_eq : D = sublevelRadius f x₀ x_star)
    (hC₁ : C₁ = (Real.sqrt 2 * ρ ^ 2 / (8 * Real.sqrt L)) *
      (σ / (‖R‖ * D)) ^ ((3 : ℝ) / 2))
    (hx_min : IsMinOn f Set.univ x_star) (k : ℕ) :
    ∀ m ∈ twoLevelNonContractFinset f L R σ ε x₀ ρ k,
      C₁ * (f (twoLevelSeq f L R σ ε x₀ m) - f x_star) ^ ((3 : ℝ) / 2) ≤
        (f (twoLevelSeq f L R σ ε x₀ m) - f x_star) -
          (f (twoLevelSeq f L R σ ε x₀ (m + 1)) - f x_star) := by
  intro m hm
  set x : ℕ → EuclideanSpace ℝ (Fin n) := twoLevelSeq f L R σ ε x₀
  set ω : ℝ := ‖R‖
  have hω_pos : 0 < ω := hσ0.trans hσω
  have hgap_nn : 0 ≤ f (x m) - f x_star := sub_nonneg.mpr (hx_min (Set.mem_univ (x m)))
  have hgap_le : f (x m) - f x_star ≤ D * ‖∇ f (x m)‖ := by
    rw [hD_eq]
    exact sub_le_sublevelRadius_mul_norm_gradient hf hconv hbd x_star
      (twoLevelSeq_mem_sublevelSet hf hconv hL hlip R σ ε x₀ m)
  rcases (mem_twoLevelNonContractFinset f L R σ ε x₀ ρ k m).mp hm with hmIC | hmIF
  · obtain ⟨hmC_mem, hm_inc⟩ :=
      (mem_twoLevelNonContractCoarseFinset f L R σ ε x₀ ρ k m).mp hmIC
    have hmC : isTwoLevelCoarse f R σ ε (x m) :=
      (mem_twoLevelCoarseFinset f L R σ ε x₀ k m).mp hmC_mem |>.2
    set u : ℝ := ‖R.toEuclideanLin (∇ f (x m))‖
    have hu_pos : 0 < u := hε.trans_le hmC.2
    have hdesc := twoLevelSeq_coarse_sub_ge hf hconv hL hlip R σ hε x₀ hmC
    have hsq_ge : ρ ^ 2 * u ^ 2 ≤ ‖R.toEuclideanLin (∇ f (x (m + 1)))‖ ^ 2 := by
      have hpow := pow_le_pow_left₀ (mul_nonneg hρ.le hu_pos.le) hm_inc.le 2
      rwa [mul_pow] at hpow
    have hsqrt_split : Real.sqrt (ω ^ 3 * L * u / 2) =
        Real.sqrt (ω ^ 3) * Real.sqrt (L / 2) * Real.sqrt u := by
      rw [show ω ^ 3 * L * u / 2 = (ω ^ 3 * (L / 2)) * u by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
    have hu_rpow : u ^ ((3 : ℝ) / 2) * Real.sqrt u = u ^ 2 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hu_pos,
        show (3 : ℝ) / 2 + 1 / 2 = (2 : ℝ) by norm_num, Real.rpow_two]
    have hω_rpow : Real.sqrt (ω ^ 3) = ω ^ ((3 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ω 3, ← Real.rpow_mul hω_pos.le]
      norm_num
    have hL_eq : Real.sqrt L = Real.sqrt (L / 2) * Real.sqrt 2 := by
      rw [← Real.sqrt_mul (by positivity), div_mul_cancel₀ L two_ne_zero]
    have hu_lower : (σ / D) * (f (x m) - f x_star) ≤ u := by
      have h2 : σ * ‖∇ f (x m)‖ ≤ u := hmC.1
      rw [div_mul_eq_mul_div, div_le_iff₀ hD]
      nlinarith
    have hrpow_lower :
        (σ / D) ^ ((3 : ℝ) / 2) * (f (x m) - f x_star) ^ ((3 : ℝ) / 2) ≤
          u ^ ((3 : ℝ) / 2) := by
      rw [← Real.mul_rpow (by positivity) hgap_nn]
      exact Real.rpow_le_rpow (by positivity) hu_lower (by norm_num)
    have hratio_eq : (ρ ^ 2 * u ^ 2) / (8 * Real.sqrt (ω ^ 3 * L * u / 2)) =
        (Real.sqrt 2 * ρ ^ 2 / (8 * Real.sqrt L)) *
          (u ^ ((3 : ℝ) / 2) / ω ^ ((3 : ℝ) / 2)) := by
      rw [hsqrt_split, hω_rpow, ← hu_rpow, hL_eq]
      have hsqrt_u_ne : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu_pos).ne'
      have hsqrt_L2_ne : Real.sqrt (L / 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hsqrt_2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
      have hω_rpow_ne : ω ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hω_pos _).ne'
      field_simp [hsqrt_u_ne, hsqrt_L2_ne, hsqrt_2_ne, hω_rpow_ne]
    have hC₁_rewrite : C₁ * (f (x m) - f x_star) ^ ((3 : ℝ) / 2) =
        (Real.sqrt 2 * ρ ^ 2 / (8 * Real.sqrt L)) *
          (((σ / D) ^ ((3 : ℝ) / 2) * (f (x m) - f x_star) ^ ((3 : ℝ) / 2)) /
            ω ^ ((3 : ℝ) / 2)) := by
      rw [hC₁, show σ / (ω * D) = (σ / D) / ω by ring,
        Real.div_rpow (by positivity) hω_pos.le]
      ring
    have hfinal_m : C₁ * (f (x m) - f x_star) ^ ((3 : ℝ) / 2) ≤
        f (x m) - f (x (m + 1)) := by
      calc C₁ * (f (x m) - f x_star) ^ ((3 : ℝ) / 2)
          = (Real.sqrt 2 * ρ ^ 2 / (8 * Real.sqrt L)) *
              (((σ / D) ^ ((3 : ℝ) / 2) * (f (x m) - f x_star) ^ ((3 : ℝ) / 2)) /
                ω ^ ((3 : ℝ) / 2)) := hC₁_rewrite
        _ ≤ (Real.sqrt 2 * ρ ^ 2 / (8 * Real.sqrt L)) *
              (u ^ ((3 : ℝ) / 2) / ω ^ ((3 : ℝ) / 2)) := by gcongr
        _ = (ρ ^ 2 * u ^ 2) / (8 * Real.sqrt (ω ^ 3 * L * u / 2)) := hratio_eq.symm
        _ ≤ ‖R.toEuclideanLin (∇ f (x (m + 1)))‖ ^ 2 /
              (8 * Real.sqrt (ω ^ 3 * L * u / 2)) := by gcongr
        _ ≤ f (x m) - f (x (m + 1)) := hdesc
    linarith
  · obtain ⟨hmF_mem, hm_inc⟩ :=
      (mem_twoLevelNonContractFineFinset f L R σ ε x₀ ρ k m).mp hmIF
    have hmF : ¬ isTwoLevelCoarse f R σ ε (x m) :=
      (mem_twoLevelFineFinset f L R σ ε x₀ k m).mp hmF_mem |>.2
    set v : ℝ := ‖∇ f (x m)‖
    have hv_stab : ‖∇ f (x (m + 1))‖ ≤ 2 * v :=
      twoLevelSeq_fine_grad_le hf hconv hL hlip R σ ε x₀ hmF
    have hv_pos : 0 < v := by
      by_contra hle
      have hv0 : v = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
      rw [hv0, mul_zero] at hm_inc hv_stab
      linarith
    have hg_ne : ∇ f (x m) ≠ 0 := norm_pos_iff.mp hv_pos
    have hdesc := twoLevelSeq_fine_sub_ge hf hconv hL hlip R σ ε x₀ hmF hg_ne
    have hsq_ge : ρ ^ 2 * v ^ 2 ≤ ‖∇ f (x (m + 1))‖ ^ 2 := by
      have hpow := pow_le_pow_left₀ (mul_nonneg hρ.le hv_pos.le) hm_inc.le 2
      rwa [mul_pow] at hpow
    have hsqrt_split : Real.sqrt (L * v / 2) = Real.sqrt (L / 2) * Real.sqrt v := by
      rw [show L * v / 2 = (L / 2) * v by ring, Real.sqrt_mul (by positivity)]
    have hv_rpow : v ^ ((3 : ℝ) / 2) * Real.sqrt v = v ^ 2 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hv_pos,
        show (3 : ℝ) / 2 + 1 / 2 = (2 : ℝ) by norm_num, Real.rpow_two]
    have hratio_eq : (ρ ^ 2 * v ^ 2) / (6 * Real.sqrt (L * v / 2)) =
        (Real.sqrt 2 * ρ ^ 2 / (6 * Real.sqrt L)) * v ^ ((3 : ℝ) / 2) := by
      have hL_eq : Real.sqrt L = Real.sqrt (L / 2) * Real.sqrt 2 := by
        rw [← Real.sqrt_mul (by positivity), div_mul_cancel₀ L two_ne_zero]
      rw [hsqrt_split, ← hv_rpow, hL_eq]
      have hsqrt_v_ne : Real.sqrt v ≠ 0 := (Real.sqrt_pos.mpr hv_pos).ne'
      have hsqrt_L2_ne : Real.sqrt (L / 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hsqrt_2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
      field_simp [hsqrt_v_ne, hsqrt_L2_ne, hsqrt_2_ne]
    have hσω_le : (σ / ω) ^ ((3 : ℝ) / 2) ≤ 1 :=
      Real.rpow_le_one (by positivity) ((div_le_one hω_pos).mpr hσω.le) (by norm_num)
    have hcoeff_le : C₁ ≤ (Real.sqrt 2 * ρ ^ 2 / (6 * Real.sqrt L)) / D ^ ((3 : ℝ) / 2) := by
      rw [hC₁, show σ / (ω * D) = (σ / ω) / D by ring, Real.div_rpow (by positivity) hD.le]
      calc (Real.sqrt 2 * ρ ^ 2 / (8 * Real.sqrt L)) *
            ((σ / ω) ^ ((3 : ℝ) / 2) / D ^ ((3 : ℝ) / 2))
          ≤ (Real.sqrt 2 * ρ ^ 2 / (8 * Real.sqrt L)) * (1 / D ^ ((3 : ℝ) / 2)) := by gcongr
        _ ≤ (Real.sqrt 2 * ρ ^ 2 / (6 * Real.sqrt L)) * (1 / D ^ ((3 : ℝ) / 2)) := by
            gcongr; norm_num
        _ = (Real.sqrt 2 * ρ ^ 2 / (6 * Real.sqrt L)) / D ^ ((3 : ℝ) / 2) := by ring
    have hv_lower : (f (x m) - f x_star) / D ≤ v :=
      (div_le_iff₀ hD).mpr (by rw [mul_comm]; exact hgap_le)
    have hrpow_lower : (f (x m) - f x_star) ^ ((3 : ℝ) / 2) / D ^ ((3 : ℝ) / 2) ≤
        v ^ ((3 : ℝ) / 2) := by
      rw [← Real.div_rpow hgap_nn hD.le]
      exact Real.rpow_le_rpow (by positivity) hv_lower (by norm_num)
    have hfinal_m : C₁ * (f (x m) - f x_star) ^ ((3 : ℝ) / 2) ≤
        f (x m) - f (x (m + 1)) := by
      calc C₁ * (f (x m) - f x_star) ^ ((3 : ℝ) / 2)
          ≤ ((Real.sqrt 2 * ρ ^ 2 / (6 * Real.sqrt L)) / D ^ ((3 : ℝ) / 2)) *
              (f (x m) - f x_star) ^ ((3 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right hcoeff_le (Real.rpow_nonneg hgap_nn _)
        _ = (Real.sqrt 2 * ρ ^ 2 / (6 * Real.sqrt L)) *
              ((f (x m) - f x_star) ^ ((3 : ℝ) / 2) / D ^ ((3 : ℝ) / 2)) := by ring
        _ ≤ (Real.sqrt 2 * ρ ^ 2 / (6 * Real.sqrt L)) * v ^ ((3 : ℝ) / 2) := by gcongr
        _ = (ρ ^ 2 * v ^ 2) / (6 * Real.sqrt (L * v / 2)) := hratio_eq.symm
        _ ≤ ‖∇ f (x (m + 1))‖ ^ 2 / (6 * Real.sqrt (L * v / 2)) := by gcongr
        _ ≤ f (x m) - f (x (m + 1)) := hdesc
    linarith

/-- Global convergence of the mixed two-level gradient-regularized Newton method:
both the explicit geometric/sublinear max bound and the asymptotic $\mathcal{O}(k^{-2})$
optimality-gap rate under arbitrary coarse/fine switching. -/
theorem twoLevel_mixed_rate {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (hconv : ConvexOn ℝ Set.univ f)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hbd : Bornology.IsBounded (sublevelSet f x₀))
    {L : ℝ} (hL : 0 < L)
    (hlip : ∀ x y, ‖hessianMatrix f x - hessianMatrix f y‖ ≤ L * ‖x - y‖)
    (R : Matrix (Fin d) (Fin n) ℝ)
    {σ ε : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < min 1 ‖R‖) (hε : 0 < ε)
    {x_star : EuclideanSpace ℝ (Fin n)} (hx_min : IsMinOn f Set.univ x_star) :
    (∃ η ∈ Set.Ioo (0 : ℝ) 1, ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∃ C₀ ≥ 0, ∃ C₁ > 0,
      ∀ k : ℕ, f (twoLevelSeq f L R σ ε x₀ k) - f x_star ≤
        max (C₀ * η ^ k) (1 / (C₁ ^ 2 * (1 + θ * (k : ℝ) / 2) ^ 2))) ∧
    ((fun k ↦ f (twoLevelSeq f L R σ ε x₀ k) - f x_star) =O[Filter.atTop]
      fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2) := by
  classical
  have hmax : ∃ η ∈ Set.Ioo (0 : ℝ) 1, ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∃ C₀ ≥ 0, ∃ C₁ > 0,
      ∀ k : ℕ, f (twoLevelSeq f L R σ ε x₀ k) - f x_star ≤
        max (C₀ * η ^ k) (1 / (C₁ ^ 2 * (1 + θ * (k : ℝ) / 2) ^ 2)) := by
    set x : ℕ → EuclideanSpace ℝ (Fin n) := twoLevelSeq f L R σ ε x₀
    set ω : ℝ := ‖R‖
    have hσ_lt_ω : σ < ω := lt_of_lt_of_le hσ1 (min_le_right _ _)
    have hω_pos : 0 < ω := hσ0.trans hσ_lt_ω
    set M_C : ℝ := coarseGradBound f x₀ L ε R
    have hMC_ge : 1 ≤ M_C := one_le_coarseGradBound f x₀ L ε R
    have hMC_pos : 0 < M_C := lt_of_lt_of_le zero_lt_one hMC_ge
    set ρ : ℝ := σ / (2 * ω * M_C)
    set t : ℝ := (3 * σ) / (4 * M_C)
    have hρ_pos : 0 < ρ := by positivity
    have ht_pos : 0 < t := by positivity
    have hρ_lt_one : ρ < 1 := by
      rw [div_lt_one (by positivity)]
      nlinarith
    have htMC_eq : t * M_C / σ = 3 / 4 := by
      dsimp only [t]
      field_simp [hMC_pos.ne', hσ0.ne']
    have hωρt_eq : ω * ρ / t = 2 / 3 := by
      dsimp only [ρ, t]
      field_simp [hω_pos.ne', hMC_pos.ne', hσ0.ne']
      norm_num
    set q : ℝ := max ρ (max (t * M_C / σ) (ω * ρ / t))
    have hq_pos : 0 < q := lt_of_lt_of_le hρ_pos (le_max_left _ _)
    have hq_lt_one : q < 1 := by
      rw [max_lt_iff, max_lt_iff]
      refine ⟨hρ_lt_one, ?_, ?_⟩
      · rw [htMC_eq]; norm_num
      · rw [hωρt_eq]; norm_num
    set B : ℝ := max 2 (max (2 * ω / t) (t * M_C / σ))
    have hB_ge_two : 2 ≤ B := le_max_left _ _
    have hB_gt_one : 1 < B := by linarith
    have hB_pos : 0 < B := by linarith
    have hq_lt_B : q < B := hq_lt_one.trans hB_gt_one
    have hlog_q_neg : Real.log q < 0 := Real.log_neg hq_pos hq_lt_one
    have hlog_B_pos : 0 < Real.log B := Real.log_pos hB_gt_one
    have hlog_diff_pos : 0 < Real.log B - Real.log q := by linarith
    set θ : ℝ := (-Real.log q) / (2 * (Real.log B - Real.log q))
    have hθ_pos : 0 < θ := div_pos (neg_pos.mpr hlog_q_neg) (mul_pos zero_lt_two hlog_diff_pos)
    have hθ_lt_one : θ < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    set η : ℝ := q ^ (1 - θ) * B ^ θ
    have hη_pos : 0 < η :=
      mul_pos (Real.rpow_pos_of_pos hq_pos _) (Real.rpow_pos_of_pos hB_pos _)
    have hη_lt_one : η < 1 := by
      rw [← Real.exp_log hη_pos, Real.exp_lt_one_iff,
        Real.log_mul (Real.rpow_pos_of_pos hq_pos _).ne'
          (Real.rpow_pos_of_pos hB_pos _).ne',
        Real.log_rpow hq_pos, Real.log_rpow hB_pos]
      have hθ_eq : θ * (Real.log B - Real.log q) = -Real.log q / 2 := by
        simp only [θ]
        field_simp [hlog_diff_pos.ne']
      linarith [show (1 - θ) * Real.log q + θ * Real.log B =
        Real.log q + θ * (Real.log B - Real.log q) by ring]
    set V : ℕ → ℝ := twoLevelLyapunov f L R σ ε t x₀
    set A : ℝ := max (1 / σ) (1 / t)
    have hA_pos : 0 < A := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    set D : ℝ := sublevelRadius f x₀ x_star
    have hD_nn : 0 ≤ D := sublevelRadius_nonneg f x₀ x_star
    have hgap_nn : ∀ j, 0 ≤ f (x j) - f x_star := fun j ↦
      sub_nonneg.mpr (hx_min (Set.mem_univ (x j)))
    have hgap_le : ∀ j, f (x j) - f x_star ≤ D * ‖∇ f (x j)‖ := fun j ↦
      sub_le_sublevelRadius_mul_norm_gradient hf hconv hbd x_star
        (twoLevelSeq_mem_sublevelSet hf hconv hL hlip R σ ε x₀ j)
    rcases eq_or_lt_of_le hD_nn with hD0 | hD_pos
    · refine ⟨η, ⟨hη_pos, hη_lt_one⟩, θ, ⟨hθ_pos, hθ_lt_one⟩, 0, le_rfl, 1, zero_lt_one,
        fun k ↦ ?_⟩
      have hzero : f (x k) - f x_star ≤ 0 := by simpa [← hD0] using hgap_le k
      exact (hzero.trans (by positivity)).trans (le_max_left _ _)
    · set C₀ : ℝ := A * D * V 0
      have hC₀_nn : 0 ≤ C₀ :=
        mul_nonneg (mul_nonneg hA_pos.le hD_nn) (twoLevelLyapunov_nonneg f L R σ ε ht_pos.le x₀ 0)
      set C₁ : ℝ :=
        (Real.sqrt 2 * ρ ^ 2 / (8 * Real.sqrt L)) * (σ / (ω * D)) ^ ((3 : ℝ) / 2)
      have hC₁_pos : 0 < C₁ := by positivity
      refine ⟨η, ⟨hη_pos, hη_lt_one⟩, θ, ⟨hθ_pos, hθ_lt_one⟩, C₀, hC₀_nn, C₁, hC₁_pos,
        fun k ↦ ?_⟩
      let Ik : Finset ℕ := twoLevelNonContractFinset f L R σ ε x₀ ρ k
      have hIk_sub : Ik ⊆ Finset.range k := twoLevelNonContractFinset_subset_range f L R σ ε x₀ ρ k
      by_cases hcase : (Ik.card : ℝ) ≤ θ * (k : ℝ)
      · have hVk_le : V k ≤ q ^ (k - Ik.card) * B ^ Ik.card * V 0 :=
          seq_bound_of_finset hIk_sub hq_pos.le hB_pos.le
            (fun m hm_lt hm_notin ↦
              twoLevelLyapunov_succ_le_of_notMem hf hconv hbd hL hlip R hσ0 hε ht_pos ρ hm_lt
                hm_notin)
            (fun m _ _ ↦ twoLevelLyapunov_succ_le_of_mem hf hconv hbd hL hlip R hσ0 hε ht_pos m)
        have hk_card : Ik.card ≤ k := card_twoLevelNonContractFinset_le f L R σ ε x₀ ρ k
        have hpow_eta : q ^ (k - Ik.card) * B ^ Ik.card ≤ η ^ k :=
          rpow_sub_mul_rpow_le_eta_pow hq_pos hB_pos hq_lt_B.le rfl hk_card hcase
        have hgap_case1 : f (x k) - f x_star ≤ C₀ * η ^ k := by
          calc f (x k) - f x_star
              ≤ D * ‖∇ f (x k)‖ := hgap_le k
            _ ≤ D * (A * V k) :=
                mul_le_mul_of_nonneg_left
                  (norm_grad_le_mul_twoLevelLyapunov f L R hσ0 ε ht_pos x₀ k) hD_nn
            _ ≤ D * (A * (q ^ (k - Ik.card) * B ^ Ik.card * V 0)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hVk_le hA_pos.le) hD_nn
            _ = C₀ * (q ^ (k - Ik.card) * B ^ Ik.card) := by dsimp [C₀]; ring
            _ ≤ C₀ * η ^ k := mul_le_mul_of_nonneg_left hpow_eta hC₀_nn
        exact hgap_case1.trans (le_max_left _ _)
      · have hτ_gt : θ * (k : ℝ) < (Ik.card : ℝ) := lt_of_not_ge hcase
        have hτ_pos : 1 ≤ Ik.card :=
          Nat.cast_pos.mp (lt_of_le_of_lt (mul_nonneg hθ_pos.le (Nat.cast_nonneg k)) hτ_gt)
        have hanti : Antitone fun j ↦ f (x j) - f x_star :=
          fun a b hab ↦ sub_le_sub_right
            (antitone_twoLevelSeq hf hconv hL hlip R σ ε x₀ hab) (f x_star)
        have hstep := twoLevel_mixed_case2_step hf hconv hbd hL hlip R hσ0 hσ_lt_ω hε
          hρ_pos hD_pos rfl rfl hx_min k
        have hrec := recurrence_of_finset hanti hgap_nn hIk_sub hτ_pos hC₁_pos hstep
        have hden_ge : C₁ ^ 2 * (1 + θ * (k : ℝ) / 2) ^ 2 ≤
            C₁ ^ 2 * (1 + (Ik.card : ℝ) / 2) ^ 2 := by
          have hlin : 1 + θ * (k : ℝ) / 2 ≤ 1 + (Ik.card : ℝ) / 2 := by linarith
          have hsq : (1 + θ * (k : ℝ) / 2) ^ 2 ≤ (1 + (Ik.card : ℝ) / 2) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hlin 2
          exact mul_le_mul_of_nonneg_left hsq (sq_nonneg C₁)
        have hgap_case2 : f (x k) - f x_star ≤
            1 / (C₁ ^ 2 * (1 + θ * (k : ℝ) / 2) ^ 2) :=
          hrec.trans (one_div_le_one_div_of_le (by positivity) hden_ge)
        exact hgap_case2.trans (le_max_right _ _)
  exact ⟨hmax, isBigO_inv_sq_of_max_bound (fun k ↦ sub_nonneg.mpr (hx_min (Set.mem_univ _))) hmax⟩

end MixedTwoLevelConvergence

end Papers.arxiv_2610_35195
