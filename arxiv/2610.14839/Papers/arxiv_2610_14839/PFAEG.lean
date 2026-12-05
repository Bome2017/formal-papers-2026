module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaoyang Chu, Hongwei Liu, Yakui Huang,
   "Parameter-Free Adaptive Extragradient Methods for Generalized-Smooth Variational
   Inequalities", arXiv:2610.14839 (v1), https://arxiv.org/abs/2610.14839. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_14839.Basic

import Mathlib.Analysis.PSeries

/-!
# Parameter-Free Adaptive Extragradient Method (PF-AEG)

Formalization of Section 3 (Algorithm 3 through Theorem 3.3 / `\label{th61}`) of Chu–Liu–Huang,
*"Parameter-Free Adaptive Extragradient Methods for Generalized-Smooth Variational Inequalities"*
(`arXiv:2610.14839v1`), under standard Lean axioms (see `PFAEGRates.lean` for Theorem 3.4):

1. **Algorithm 3 (PF-AEG)**: explicit parameter-free adaptive extragradient iteration
   (`pfaegEta`, `pfaegState`, `pfaegZ`, `pfaegStep`, `pfaegT`), feasibility (`pfaegT_mem`,
   `pfaegZ_mem`), strict stepsize positivity (`pfaegStep_pos`), controlled stepsize recovery
   (`pfaegStep_succ_le_mul`), local operator-difference control (`pfaegStep_local_diff_sq_le`),
   and quadratic operator-norm normalization (`pfaegStep_mul_norm_F_sq_le_one`).
2. **Stepsize regularity**: uniform upper bound `pfaegLambdaBar` (`lem31_i_upper`), summable
   positive, negative, and total variation (`lem31_iii_variation`), and stepsize convergence to a
   nonnegative limit (`lem31_ii_converges`).
3. **One-step extragradient estimate and quasi-Fejér descent**: one-step projection estimate
   (`lem32_one_step`), quasi-Fejér descent with constant `pfaegM` (`th61_i_descent`), positive
   stepsize lower bound `pfaegLambdaUnder` (`th61_ii_lower_bound`), and full-sequence convergence of
   both `{z_k}` and `{t_k}` to a common variational inequality solution (`th61_iii_convergence`).

## Main declarations

- `Papers.arxiv_2610_14839.pfaegEta`, `Papers.arxiv_2610_14839.pfaegState`,
  `Papers.arxiv_2610_14839.pfaegZ`, `Papers.arxiv_2610_14839.pfaegStep`,
  `Papers.arxiv_2610_14839.pfaegT`, `Papers.arxiv_2610_14839.pfaegT_mem`,
  `Papers.arxiv_2610_14839.pfaegZ_mem`, `Papers.arxiv_2610_14839.pfaegStep_pos`,
  `Papers.arxiv_2610_14839.pfaegStep_succ_le_mul`,
  `Papers.arxiv_2610_14839.pfaegStep_local_diff_sq_le`,
  `Papers.arxiv_2610_14839.pfaegStep_mul_norm_F_sq_le_one`.
- `Papers.arxiv_2610_14839.pfaegLambdaBar`, `Papers.arxiv_2610_14839.lem31_i_upper`,
  `Papers.arxiv_2610_14839.lem31_iii_variation`,
  `Papers.arxiv_2610_14839.lem31_ii_converges`.
- `Papers.arxiv_2610_14839.lem32_one_step`.
- `Papers.arxiv_2610_14839.pfaegM`, `Papers.arxiv_2610_14839.pfaegLambdaUnder`,
  `Papers.arxiv_2610_14839.th61_i_descent`,
  `Papers.arxiv_2610_14839.th61_ii_lower_bound`,
  `Papers.arxiv_2610_14839.th61_iii_convergence`.

## Source correspondence

Anchored to `AEG-20261004-article.tex` (`arXiv:2610.14839v1`),
Section 3:
- Algorithm 3 (`\label{alg3}`, `\eqref{eq:pf-aeg-stepsize}`,
  `\eqref{eq:local-difference-control}`, `\eqref{eq:operator-norm-control}`):
  `pfaegEta`, `pfaegState`, `pfaegZ`, `pfaegStep`, `pfaegT`, `pfaegT_mem`, `pfaegZ_mem`,
  `pfaegStep_pos`, `pfaegStep_succ_le_mul`, `pfaegStep_local_diff_sq_le`,
  `pfaegStep_mul_norm_F_sq_le_one`.
- Lemma 3.1 (`\label{lem31}`, `\eqref{eq:lambda-upper}`–`\eqref{eq:lambda-total-variation}`):
  `pfaegLambdaBar`, `lem31_i_upper`, `lem31_iii_variation`, `lem31_ii_converges`.
- Lemma 3.2 (`\label{lem32}`, `\eqref{4.1}`): `lem32_one_step`.
- Theorem 3.3 (`\label{th61}`, `\eqref{eq:descent}`, `\eqref{eq:lambda-lower}`):
  `pfaegM`, `pfaegLambdaUnder`, `th61_i_descent`, `th61_ii_lower_bound`,
  `th61_iii_convergence`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset Real Set
open scoped ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2610_14839

section Algorithm3

variable {m : ℕ}

/-- Recovery sequence `η_k = 1 / (k + 1) ^ 2` in PF-AEG. -/
noncomputable def pfaegEta (k : ℕ) : ℝ :=
  1 / ((k : ℝ) + 1) ^ 2

/-- Definitional unfolding of `pfaegEta`. -/
theorem pfaegEta_def (k : ℕ) : pfaegEta k = 1 / ((k : ℝ) + 1) ^ 2 :=
  rfl

/-- Positivity of `pfaegEta k` for every `k : ℕ`. -/
theorem pfaegEta_pos (k : ℕ) : 0 < pfaegEta k := by
  rw [pfaegEta_def]
  positivity

/-- Nonnegativity of `pfaegEta k` for every `k : ℕ`. -/
theorem pfaegEta_nonneg (k : ℕ) : 0 ≤ pfaegEta k :=
  (pfaegEta_pos k).le

/-- Summability of `pfaegEta`. -/
theorem summable_pfaegEta : Summable pfaegEta := by
  have h : Summable (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  refine h.congr fun k ↦ ?_
  simp only [pfaegEta_def, Nat.cast_add, Nat.cast_one]

/-- Coupled state sequence `(z_k, λ_k)` generated by the parameter-free adaptive extragradient
recursion, with zero denominators in the stepsize candidates represented by `⊤ : ℝ≥0∞`. -/
noncomputable def pfaegState (U : Set (EuclideanSpace ℝ (Fin m)))
    (hU_ne : U.Nonempty) (hU_closed : IsClosed U) (hU_conv : Convex ℝ U)
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (z₀ : EuclideanSpace ℝ (Fin m)) (lam₀ : ℝ) :
    ℕ → EuclideanSpace ℝ (Fin m) × ℝ
  | 0 => (z₀, lam₀)
  | k + 1 =>
    let z_k := (pfaegState U hU_ne hU_closed hU_conv F z₀ lam₀ k).1
    let lam_k := (pfaegState U hU_ne hU_closed hU_conv F z₀ lam₀ k).2
    let t_k := projU U hU_ne hU_closed hU_conv (z_k - lam_k • F z_k)
    let z_next := projU U hU_ne hU_closed hU_conv (z_k - lam_k • F t_k)
    let cand₁ : ℝ≥0∞ := ENNReal.ofReal ((1 + pfaegEta k) * lam_k)
    let cand₂ : ℝ≥0∞ :=
      if F z_k = F t_k then ⊤
      else ENNReal.ofReal (‖z_k - t_k‖ ^ 2) /
        ENNReal.ofReal (2 * lam_k * ‖F z_k - F t_k‖ ^ 2)
    let cand₃ : ℝ≥0∞ := (ENNReal.ofReal (‖F z_next‖ ^ 2))⁻¹
    let lam_next := (min cand₁ (min cand₂ cand₃)).toReal
    (z_next, lam_next)

/-- Main iterate sequence `z_k` generated by PF-AEG. -/
noncomputable def pfaegZ (U : Set (EuclideanSpace ℝ (Fin m)))
    (hU_ne : U.Nonempty) (hU_closed : IsClosed U) (hU_conv : Convex ℝ U)
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (z₀ : EuclideanSpace ℝ (Fin m)) (lam₀ : ℝ) (k : ℕ) :
    EuclideanSpace ℝ (Fin m) :=
  (pfaegState U hU_ne hU_closed hU_conv F z₀ lam₀ k).1

/-- Adaptive stepsize sequence `λ_k` generated by PF-AEG. -/
noncomputable def pfaegStep (U : Set (EuclideanSpace ℝ (Fin m)))
    (hU_ne : U.Nonempty) (hU_closed : IsClosed U) (hU_conv : Convex ℝ U)
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (z₀ : EuclideanSpace ℝ (Fin m)) (lam₀ : ℝ) (k : ℕ) : ℝ :=
  (pfaegState U hU_ne hU_closed hU_conv F z₀ lam₀ k).2

/-- Extrapolated midpoint sequence `t_k = P_U(z_k - λ_k F(z_k))` generated by PF-AEG. -/
noncomputable def pfaegT (U : Set (EuclideanSpace ℝ (Fin m)))
    (hU_ne : U.Nonempty) (hU_closed : IsClosed U) (hU_conv : Convex ℝ U)
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (z₀ : EuclideanSpace ℝ (Fin m)) (lam₀ : ℝ) (k : ℕ) :
    EuclideanSpace ℝ (Fin m) :=
  projU U hU_ne hU_closed hU_conv
    (pfaegZ U hU_ne hU_closed hU_conv F z₀ lam₀ k -
      pfaegStep U hU_ne hU_closed hU_conv F z₀ lam₀ k •
        F (pfaegZ U hU_ne hU_closed hU_conv F z₀ lam₀ k))

/-- Initial iterate `pfaegZ ... 0 = z₀`. -/
@[simp]
theorem pfaegZ_zero (U : Set (EuclideanSpace ℝ (Fin m)))
    (hU_ne : U.Nonempty) (hU_closed : IsClosed U) (hU_conv : Convex ℝ U)
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (z₀ : EuclideanSpace ℝ (Fin m)) (lam₀ : ℝ) :
    pfaegZ U hU_ne hU_closed hU_conv F z₀ lam₀ 0 = z₀ :=
  rfl

/-- Initial stepsize `pfaegStep ... 0 = lam₀`. -/
@[simp]
theorem pfaegStep_zero (U : Set (EuclideanSpace ℝ (Fin m)))
    (hU_ne : U.Nonempty) (hU_closed : IsClosed U) (hU_conv : Convex ℝ U)
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (z₀ : EuclideanSpace ℝ (Fin m)) (lam₀ : ℝ) :
    pfaegStep U hU_ne hU_closed hU_conv F z₀ lam₀ 0 = lam₀ :=
  rfl

/-- Definitional unfolding of `pfaegT`. -/
theorem pfaegT_def (U : Set (EuclideanSpace ℝ (Fin m)))
    (hU_ne : U.Nonempty) (hU_closed : IsClosed U) (hU_conv : Convex ℝ U)
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (z₀ : EuclideanSpace ℝ (Fin m)) (lam₀ : ℝ) (k : ℕ) :
    pfaegT U hU_ne hU_closed hU_conv F z₀ lam₀ k =
      projU U hU_ne hU_closed hU_conv
        (pfaegZ U hU_ne hU_closed hU_conv F z₀ lam₀ k -
          pfaegStep U hU_ne hU_closed hU_conv F z₀ lam₀ k •
            F (pfaegZ U hU_ne hU_closed hU_conv F z₀ lam₀ k)) :=
  rfl

/-- Recurrence relation for `pfaegZ`. -/
theorem pfaegZ_succ (U : Set (EuclideanSpace ℝ (Fin m)))
    (hU_ne : U.Nonempty) (hU_closed : IsClosed U) (hU_conv : Convex ℝ U)
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (z₀ : EuclideanSpace ℝ (Fin m)) (lam₀ : ℝ) (k : ℕ) :
    pfaegZ U hU_ne hU_closed hU_conv F z₀ lam₀ (k + 1) =
      projU U hU_ne hU_closed hU_conv
        (pfaegZ U hU_ne hU_closed hU_conv F z₀ lam₀ k -
          pfaegStep U hU_ne hU_closed hU_conv F z₀ lam₀ k •
            F (pfaegT U hU_ne hU_closed hU_conv F z₀ lam₀ k)) :=
  rfl

private noncomputable def pfaegStepENN (U : Set (EuclideanSpace ℝ (Fin m)))
    (hU_ne : U.Nonempty) (hU_closed : IsClosed U) (hU_conv : Convex ℝ U)
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (z₀ : EuclideanSpace ℝ (Fin m)) (lam₀ : ℝ) (k : ℕ) : ℝ≥0∞ :=
  let z_k := pfaegZ U hU_ne hU_closed hU_conv F z₀ lam₀ k
  let lam_k := pfaegStep U hU_ne hU_closed hU_conv F z₀ lam₀ k
  let t_k := pfaegT U hU_ne hU_closed hU_conv F z₀ lam₀ k
  let z_next := pfaegZ U hU_ne hU_closed hU_conv F z₀ lam₀ (k + 1)
  let cand₁ : ℝ≥0∞ := ENNReal.ofReal ((1 + pfaegEta k) * lam_k)
  let cand₂ : ℝ≥0∞ :=
    if F z_k = F t_k then ⊤
    else ENNReal.ofReal (‖z_k - t_k‖ ^ 2) /
      ENNReal.ofReal (2 * lam_k * ‖F z_k - F t_k‖ ^ 2)
  let cand₃ : ℝ≥0∞ := (ENNReal.ofReal (‖F z_next‖ ^ 2))⁻¹
  min cand₁ (min cand₂ cand₃)

private lemma pfaegStep_succ_eq_toReal (U : Set (EuclideanSpace ℝ (Fin m)))
    (hU_ne : U.Nonempty) (hU_closed : IsClosed U) (hU_conv : Convex ℝ U)
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (z₀ : EuclideanSpace ℝ (Fin m)) (lam₀ : ℝ) (k : ℕ) :
    pfaegStep U hU_ne hU_closed hU_conv F z₀ lam₀ (k + 1) =
      (pfaegStepENN U hU_ne hU_closed hU_conv F z₀ lam₀ k).toReal :=
  rfl

private lemma pfaegStepENN_ne_top (U : Set (EuclideanSpace ℝ (Fin m)))
    (hU_ne : U.Nonempty) (hU_closed : IsClosed U) (hU_conv : Convex ℝ U)
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (z₀ : EuclideanSpace ℝ (Fin m)) (lam₀ : ℝ) (k : ℕ) :
    pfaegStepENN U hU_ne hU_closed hU_conv F z₀ lam₀ k ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_left _ _)

private lemma pfaegStepENN_pos (U : Set (EuclideanSpace ℝ (Fin m)))
    (hU_ne : U.Nonempty) (hU_closed : IsClosed U) (hU_conv : Convex ℝ U)
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (z₀ : EuclideanSpace ℝ (Fin m)) (lam₀ : ℝ) (k : ℕ)
    (hlamk : 0 < pfaegStep U hU_ne hU_closed hU_conv F z₀ lam₀ k) :
    0 < pfaegStepENN U hU_ne hU_closed hU_conv F z₀ lam₀ k := by
  dsimp only [pfaegStepENN]
  refine lt_min ?_ (lt_min ?_ ?_)
  · exact ENNReal.ofReal_pos.mpr (mul_pos (by linarith [pfaegEta_pos k]) hlamk)
  · split_ifs with hF
    · simp
    · have hzt : pfaegZ U hU_ne hU_closed hU_conv F z₀ lam₀ k ≠
          pfaegT U hU_ne hU_closed hU_conv F z₀ lam₀ k := fun heq ↦ hF (congrArg F heq)
      have hnum : 0 < ENNReal.ofReal
          (‖pfaegZ U hU_ne hU_closed hU_conv F z₀ lam₀ k -
            pfaegT U hU_ne hU_closed hU_conv F z₀ lam₀ k‖ ^ 2) :=
        ENNReal.ofReal_pos.mpr (sq_pos_of_pos (norm_sub_pos_iff.mpr hzt))
      exact ENNReal.div_pos hnum.ne' ENNReal.ofReal_ne_top
  · exact ENNReal.inv_pos.mpr ENNReal.ofReal_ne_top

/-- Every extrapolated iterate `t_k` belongs to `U`. -/
theorem pfaegT_mem (U : Set (EuclideanSpace ℝ (Fin m)))
    (hU_ne : U.Nonempty) (hU_closed : IsClosed U) (hU_conv : Convex ℝ U)
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (z₀ : EuclideanSpace ℝ (Fin m)) (lam₀ : ℝ) (k : ℕ) :
    pfaegT U hU_ne hU_closed hU_conv F z₀ lam₀ k ∈ U :=
  projU_mem U hU_ne hU_closed hU_conv _

/-- Every positive-index iterate `z_{k+1}` belongs to `U`. -/
theorem pfaegZ_succ_mem (U : Set (EuclideanSpace ℝ (Fin m)))
    (hU_ne : U.Nonempty) (hU_closed : IsClosed U) (hU_conv : Convex ℝ U)
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (z₀ : EuclideanSpace ℝ (Fin m)) (lam₀ : ℝ) (k : ℕ) :
    pfaegZ U hU_ne hU_closed hU_conv F z₀ lam₀ (k + 1) ∈ U :=
  projU_mem U hU_ne hU_closed hU_conv _

/-- Every iterate `z_k` belongs to `U` provided `z₀ ∈ U`. -/
theorem pfaegZ_mem (U : Set (EuclideanSpace ℝ (Fin m)))
    (hU_ne : U.Nonempty) (hU_closed : IsClosed U) (hU_conv : Convex ℝ U)
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (z₀ : EuclideanSpace ℝ (Fin m)) (hz₀ : z₀ ∈ U) (lam₀ : ℝ) (k : ℕ) :
    pfaegZ U hU_ne hU_closed hU_conv F z₀ lam₀ k ∈ U := by
  cases k with
  | zero => exact hz₀
  | succ k => exact pfaegZ_succ_mem U hU_ne hU_closed hU_conv F z₀ lam₀ k

/-- Strict positivity `0 < λ_k` of all PF-AEG stepsizes when `0 < λ₀`. -/
theorem pfaegStep_pos (U : Set (EuclideanSpace ℝ (Fin m)))
    (hU_ne : U.Nonempty) (hU_closed : IsClosed U) (hU_conv : Convex ℝ U)
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (z₀ : EuclideanSpace ℝ (Fin m)) {lam₀ : ℝ} (hlam₀ : 0 < lam₀) (k : ℕ) :
    0 < pfaegStep U hU_ne hU_closed hU_conv F z₀ lam₀ k := by
  induction k with
  | zero => exact hlam₀
  | succ k ih =>
    rw [pfaegStep_succ_eq_toReal]
    exact ENNReal.toReal_pos
      (pfaegStepENN_pos U hU_ne hU_closed hU_conv F z₀ lam₀ k ih).ne'
      (pfaegStepENN_ne_top U hU_ne hU_closed hU_conv F z₀ lam₀ k)

private lemma ofReal_pfaegStep_succ (U : Set (EuclideanSpace ℝ (Fin m)))
    (hU_ne : U.Nonempty) (hU_closed : IsClosed U) (hU_conv : Convex ℝ U)
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (z₀ : EuclideanSpace ℝ (Fin m)) (lam₀ : ℝ) (k : ℕ) :
    ENNReal.ofReal (pfaegStep U hU_ne hU_closed hU_conv F z₀ lam₀ (k + 1)) =
      pfaegStepENN U hU_ne hU_closed hU_conv F z₀ lam₀ k := by
  rw [pfaegStep_succ_eq_toReal]
  exact ENNReal.ofReal_toReal (pfaegStepENN_ne_top U hU_ne hU_closed hU_conv F z₀ lam₀ k)

/-- Controlled stepsize growth `λ_{k+1} ≤ (1 + η_k) * λ_k`. -/
theorem pfaegStep_succ_le_mul (U : Set (EuclideanSpace ℝ (Fin m)))
    (hU_ne : U.Nonempty) (hU_closed : IsClosed U) (hU_conv : Convex ℝ U)
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (z₀ : EuclideanSpace ℝ (Fin m)) {lam₀ : ℝ} (hlam₀ : 0 < lam₀) (k : ℕ) :
    pfaegStep U hU_ne hU_closed hU_conv F z₀ lam₀ (k + 1) ≤
      (1 + pfaegEta k) * pfaegStep U hU_ne hU_closed hU_conv F z₀ lam₀ k := by
  have hlamk := pfaegStep_pos U hU_ne hU_closed hU_conv F z₀ hlam₀ k
  have hle : ENNReal.ofReal (pfaegStep U hU_ne hU_closed hU_conv F z₀ lam₀ (k + 1)) ≤
      ENNReal.ofReal
        ((1 + pfaegEta k) * pfaegStep U hU_ne hU_closed hU_conv F z₀ lam₀ k) := by
    rw [ofReal_pfaegStep_succ]
    exact min_le_left _ _
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (by linarith [pfaegEta_pos k]) hlamk.le)).mp hle

/-- Local operator-difference control:
`λ_{k+1} * λ_k * ‖F z_k - F t_k‖ ^ 2 ≤ (1 / 2) * ‖z_k - t_k‖ ^ 2`. -/
theorem pfaegStep_local_diff_sq_le (U : Set (EuclideanSpace ℝ (Fin m)))
    (hU_ne : U.Nonempty) (hU_closed : IsClosed U) (hU_conv : Convex ℝ U)
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (z₀ : EuclideanSpace ℝ (Fin m)) {lam₀ : ℝ} (hlam₀ : 0 < lam₀) (k : ℕ) :
    pfaegStep U hU_ne hU_closed hU_conv F z₀ lam₀ (k + 1) *
        pfaegStep U hU_ne hU_closed hU_conv F z₀ lam₀ k *
        ‖F (pfaegZ U hU_ne hU_closed hU_conv F z₀ lam₀ k) -
          F (pfaegT U hU_ne hU_closed hU_conv F z₀ lam₀ k)‖ ^ 2 ≤
      (1 / 2 : ℝ) *
        ‖pfaegZ U hU_ne hU_closed hU_conv F z₀ lam₀ k -
          pfaegT U hU_ne hU_closed hU_conv F z₀ lam₀ k‖ ^ 2 := by
  set z_k := pfaegZ U hU_ne hU_closed hU_conv F z₀ lam₀ k
  set t_k := pfaegT U hU_ne hU_closed hU_conv F z₀ lam₀ k
  set lam_k := pfaegStep U hU_ne hU_closed hU_conv F z₀ lam₀ k
  set lam_next := pfaegStep U hU_ne hU_closed hU_conv F z₀ lam₀ (k + 1)
  by_cases hF : F z_k = F t_k
  · rw [hF, sub_self, norm_zero, sq, mul_zero, mul_zero]
    positivity
  · have hlamk : 0 < lam_k := pfaegStep_pos U hU_ne hU_closed hU_conv F z₀ hlam₀ k
    have hlamnext : 0 < lam_next := pfaegStep_pos U hU_ne hU_closed hU_conv F z₀ hlam₀ (k + 1)
    have hden_pos : 0 < 2 * lam_k * ‖F z_k - F t_k‖ ^ 2 :=
      mul_pos (mul_pos two_pos hlamk) (sq_pos_of_pos (norm_sub_pos_iff.mpr hF))
    have hle : ENNReal.ofReal lam_next ≤
        ENNReal.ofReal (‖z_k - t_k‖ ^ 2) / ENNReal.ofReal (2 * lam_k * ‖F z_k - F t_k‖ ^ 2) := by
      have h1 : ENNReal.ofReal lam_next ≤ pfaegStepENN U hU_ne hU_closed hU_conv F z₀ lam₀ k :=
        (ofReal_pfaegStep_succ U hU_ne hU_closed hU_conv F z₀ lam₀ k).le
      have h2 : pfaegStepENN U hU_ne hU_closed hU_conv F z₀ lam₀ k ≤
          if F z_k = F t_k then ⊤
          else ENNReal.ofReal (‖z_k - t_k‖ ^ 2) /
            ENNReal.ofReal (2 * lam_k * ‖F z_k - F t_k‖ ^ 2) :=
        (min_le_right _ _).trans (min_le_left _ _)
      rw [ite_eq_right_iff.mpr fun h ↦ (hF h).elim] at h2
      exact h1.trans h2
    rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hden_pos).ne')
      (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul hlamnext.le,
      ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)] at hle
    linarith

/-- Quadratic operator-norm control: `∀ k ≥ 1, λ_k * ‖F z_k‖ ^ 2 ≤ 1`. -/
theorem pfaegStep_mul_norm_F_sq_le_one (U : Set (EuclideanSpace ℝ (Fin m)))
    (hU_ne : U.Nonempty) (hU_closed : IsClosed U) (hU_conv : Convex ℝ U)
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (z₀ : EuclideanSpace ℝ (Fin m)) {lam₀ : ℝ} (hlam₀ : 0 < lam₀) :
    ∀ k ≥ 1,
      pfaegStep U hU_ne hU_closed hU_conv F z₀ lam₀ k *
        ‖F (pfaegZ U hU_ne hU_closed hU_conv F z₀ lam₀ k)‖ ^ 2 ≤ 1 := by
  intro k hk
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  set z_next := pfaegZ U hU_ne hU_closed hU_conv F z₀ lam₀ (j + 1)
  set lam_next := pfaegStep U hU_ne hU_closed hU_conv F z₀ lam₀ (j + 1)
  have hlamnext : 0 < lam_next := pfaegStep_pos U hU_ne hU_closed hU_conv F z₀ hlam₀ (j + 1)
  have hle : ENNReal.ofReal lam_next ≤ (ENNReal.ofReal (‖F z_next‖ ^ 2))⁻¹ :=
    ((ofReal_pfaegStep_succ U hU_ne hU_closed hU_conv F z₀ lam₀ j).le.trans
      (min_le_right _ _)).trans (min_le_right _ _)
  have hmul : ENNReal.ofReal (lam_next * ‖F z_next‖ ^ 2) ≤ 1 := by
    calc ENNReal.ofReal (lam_next * ‖F z_next‖ ^ 2)
        = ENNReal.ofReal lam_next * ENNReal.ofReal (‖F z_next‖ ^ 2) :=
          ENNReal.ofReal_mul hlamnext.le
      _ ≤ (ENNReal.ofReal (‖F z_next‖ ^ 2))⁻¹ * ENNReal.ofReal (‖F z_next‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hle bot_le
      _ ≤ 1 := ENNReal.inv_mul_le_one (ENNReal.ofReal (‖F z_next‖ ^ 2))
  exact ENNReal.ofReal_le_one.mp hmul

end Algorithm3

section Lemma31

variable {m : ℕ}

/-- Uniform stepsize upper bound `\bar{λ} = λ₀ * exp (∑' j, η_j)`. -/
noncomputable def pfaegLambdaBar (lam₀ : ℝ) : ℝ :=
  lam₀ * Real.exp (∑' j : ℕ, pfaegEta j)

/-- Definitional unfolding of `pfaegLambdaBar`. -/
theorem pfaegLambdaBar_def (lam₀ : ℝ) :
    pfaegLambdaBar lam₀ = lam₀ * Real.exp (∑' j : ℕ, pfaegEta j) :=
  rfl

/-- Positivity of `pfaegLambdaBar lam₀` when `0 < lam₀`. -/
theorem pfaegLambdaBar_pos {lam₀ : ℝ} (hlam₀ : 0 < lam₀) : 0 < pfaegLambdaBar lam₀ :=
  mul_pos hlam₀ (Real.exp_pos _)

/-- Uniform positivity and upper boundedness `0 < λ_k ≤ \bar{λ}` for all `k ≥ 0`. -/
theorem lem31_i_upper (U : Set (EuclideanSpace ℝ (Fin m)))
    (hU_ne : U.Nonempty) (hU_closed : IsClosed U) (hU_conv : Convex ℝ U)
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (z₀ : EuclideanSpace ℝ (Fin m)) {lam₀ : ℝ} (hlam₀ : 0 < lam₀) :
    ∀ k, 0 < pfaegStep U hU_ne hU_closed hU_conv F z₀ lam₀ k ∧
      pfaegStep U hU_ne hU_closed hU_conv F z₀ lam₀ k ≤ pfaegLambdaBar lam₀ := by
  have hpartial : ∀ k : ℕ, pfaegStep U hU_ne hU_closed hU_conv F z₀ lam₀ k ≤
      lam₀ * Real.exp (∑ j ∈ Finset.range k, pfaegEta j) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep := pfaegStep_succ_le_mul U hU_ne hU_closed hU_conv F z₀ hlam₀ k
      have hexp1 : 1 + pfaegEta k ≤ Real.exp (pfaegEta k) := by
        linarith [Real.add_one_le_exp (pfaegEta k)]
      have hlamk := (pfaegStep_pos U hU_ne hU_closed hU_conv F z₀ hlam₀ k).le
      calc pfaegStep U hU_ne hU_closed hU_conv F z₀ lam₀ (k + 1)
          ≤ (1 + pfaegEta k) * pfaegStep U hU_ne hU_closed hU_conv F z₀ lam₀ k := hstep
        _ ≤ Real.exp (pfaegEta k) * (lam₀ * Real.exp (∑ j ∈ Finset.range k, pfaegEta j)) :=
            mul_le_mul hexp1 ih hlamk (Real.exp_pos _).le
        _ = lam₀ * (Real.exp (∑ j ∈ Finset.range k, pfaegEta j) * Real.exp (pfaegEta k)) := by
            ring
        _ = lam₀ * Real.exp (∑ j ∈ Finset.range (k + 1), pfaegEta j) := by
            rw [← Real.exp_add, Finset.sum_range_succ]
  intro k
  refine ⟨pfaegStep_pos U hU_ne hU_closed hU_conv F z₀ hlam₀ k, ?_⟩
  refine (hpartial k).trans (mul_le_mul_of_nonneg_left ?_ hlam₀.le)
  exact Real.exp_le_exp.mpr
    (summable_pfaegEta.sum_le_tsum (Finset.range k) fun j _ ↦ pfaegEta_nonneg j)

/-- Summability of the positive, negative, and total stepsize variations for PF-AEG. -/
theorem lem31_iii_variation (U : Set (EuclideanSpace ℝ (Fin m)))
    (hU_ne : U.Nonempty) (hU_closed : IsClosed U) (hU_conv : Convex ℝ U)
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (z₀ : EuclideanSpace ℝ (Fin m)) {lam₀ : ℝ} (hlam₀ : 0 < lam₀) :
    Summable (fun k ↦
        max (pfaegStep U hU_ne hU_closed hU_conv F z₀ lam₀ (k + 1) -
          pfaegStep U hU_ne hU_closed hU_conv F z₀ lam₀ k) 0) ∧
      Summable (fun k ↦
        max (-(pfaegStep U hU_ne hU_closed hU_conv F z₀ lam₀ (k + 1) -
          pfaegStep U hU_ne hU_closed hU_conv F z₀ lam₀ k)) 0) ∧
      Summable (fun k ↦
        |pfaegStep U hU_ne hU_closed hU_conv F z₀ lam₀ (k + 1) -
          pfaegStep U hU_ne hU_closed hU_conv F z₀ lam₀ k|) := by
  set lam := pfaegStep U hU_ne hU_closed hU_conv F z₀ lam₀
  set pos : ℕ → ℝ := fun k ↦ max (lam (k + 1) - lam k) 0
  set neg : ℕ → ℝ := fun k ↦ max (-(lam (k + 1) - lam k)) 0
  have hupper := lem31_i_upper U hU_ne hU_closed hU_conv F z₀ hlam₀
  have hbar_nonneg : 0 ≤ pfaegLambdaBar lam₀ := (pfaegLambdaBar_pos hlam₀).le
  have hpos_sum : Summable pos := by
    refine Summable.of_nonneg_of_le (fun k ↦ le_max_right _ _) (fun k ↦ ?_)
      (summable_pfaegEta.mul_left (pfaegLambdaBar lam₀))
    have hstep : lam (k + 1) - lam k ≤ pfaegLambdaBar lam₀ * pfaegEta k := by
      have h1 := pfaegStep_succ_le_mul U hU_ne hU_closed hU_conv F z₀ hlam₀ k
      have h2 := mul_le_mul_of_nonneg_right (hupper k).2 (pfaegEta_nonneg k)
      linarith
    exact max_le hstep (mul_nonneg hbar_nonneg (pfaegEta_nonneg k))
  have hneg_sum : Summable neg := by
    refine summable_of_sum_range_le (fun k ↦ le_max_right _ _)
      (c := (∑' k, pos k) + lam₀) fun N ↦ ?_
    have hsplit : ∀ k, neg k = pos k - (lam (k + 1) - lam k) := by
      intro k
      dsimp only [pos, neg]
      rcases le_total (lam k) (lam (k + 1)) with hk | hk
      · rw [max_eq_right (by linarith), max_eq_left (by linarith), sub_self]
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    simp_rw [hsplit]
    rw [Finset.sum_sub_distrib, Finset.sum_range_sub lam N]
    have hlam0 : lam 0 = lam₀ := pfaegStep_zero U hU_ne hU_closed hU_conv F z₀ lam₀
    have hpos_le : ∑ k ∈ Finset.range N, pos k ≤ ∑' k, pos k :=
      hpos_sum.sum_le_tsum (Finset.range N) fun k _ ↦ le_max_right _ _
    linarith [(hupper N).1]
  have habs_sum : Summable (fun k ↦ |lam (k + 1) - lam k|) := by
    have heq : (fun k ↦ |lam (k + 1) - lam k|) = fun k ↦ pos k + neg k := by
      ext k
      dsimp only [pos, neg]
      rcases le_total (lam k) (lam (k + 1)) with hk | hk
      · rw [abs_of_nonneg (by linarith), max_eq_left (by linarith), max_eq_right (by linarith),
          add_zero]
      · rw [abs_of_nonpos (by linarith), max_eq_right (by linarith), max_eq_left (by linarith),
          zero_add]
    rw [heq]
    exact hpos_sum.add hneg_sum
  exact ⟨hpos_sum, hneg_sum, habs_sum⟩

/-- Convergence of the adaptive stepsize sequence `{λ_k}` to a finite nonnegative limit
`λ_∞ ≥ 0`. -/
theorem lem31_ii_converges (U : Set (EuclideanSpace ℝ (Fin m)))
    (hU_ne : U.Nonempty) (hU_closed : IsClosed U) (hU_conv : Convex ℝ U)
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (z₀ : EuclideanSpace ℝ (Fin m)) {lam₀ : ℝ} (hlam₀ : 0 < lam₀) :
    ∃ lam_inf ≥ 0,
      Tendsto (pfaegStep U hU_ne hU_closed hU_conv F z₀ lam₀) atTop (𝓝 lam_inf) := by
  set lam := pfaegStep U hU_ne hU_closed hU_conv F z₀ lam₀
  obtain ⟨hpos_sum, hneg_sum, _⟩ := lem31_iii_variation U hU_ne hU_closed hU_conv F z₀ hlam₀
  set pos : ℕ → ℝ := fun k ↦ max (lam (k + 1) - lam k) 0
  set neg : ℕ → ℝ := fun k ↦ max (-(lam (k + 1) - lam k)) 0
  have htel : ∀ k : ℕ,
      lam k = lam₀ + ∑ j ∈ Finset.range k, pos j - ∑ j ∈ Finset.range k, neg j := by
    intro k
    have hsplit : ∀ j, pos j - neg j = lam (j + 1) - lam j := by
      intro j
      dsimp only [pos, neg]
      rcases le_total (lam j) (lam (j + 1)) with hj | hj
      · rw [max_eq_left (by linarith), max_eq_right (by linarith), sub_zero]
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    have hsum : ∑ j ∈ Finset.range k, (pos j - neg j) = lam k - lam 0 := by
      simp_rw [hsplit]
      exact Finset.sum_range_sub lam k
    have hlam0 : lam 0 = lam₀ := pfaegStep_zero U hU_ne hU_closed hU_conv F z₀ lam₀
    rw [Finset.sum_sub_distrib, hlam0] at hsum
    linarith
  have hlim : Tendsto lam atTop (𝓝 (lam₀ + (∑' j, pos j) - (∑' j, neg j))) := by
    have ht := (tendsto_const_nhds (x := lam₀).add hpos_sum.hasSum.tendsto_sum_nat).sub
      hneg_sum.hasSum.tendsto_sum_nat
    exact ht.congr fun k ↦ (htel k).symm
  refine ⟨lam₀ + (∑' j, pos j) - (∑' j, neg j), ?_, hlim⟩
  exact ge_of_tendsto' hlim fun k ↦ (pfaegStep_pos U hU_ne hU_closed hU_conv F z₀ hlam₀ k).le

end Lemma31

section Lemma32

variable {m : ℕ}

/-- One-step extragradient distance inequality for PF-AEG for every `y ∈ U` and `k ≥ 0`. -/
theorem lem32_one_step {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsVIDomain U)
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (z₀ : EuclideanSpace ℝ (Fin m)) {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    {y : EuclideanSpace ℝ (Fin m)} (hy : y ∈ U) (k : ℕ) :
    ‖pfaegZ U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ (k + 1) - y‖ ^ 2 ≤
      ‖pfaegZ U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ k - y‖ ^ 2 -
        ‖pfaegZ U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ k -
          pfaegT U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ k‖ ^ 2 -
        2 * pfaegStep U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ k *
          inner ℝ (F (pfaegT U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ k))
            (pfaegT U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ k - y) +
        pfaegStep U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ k ^ 2 *
          ‖F (pfaegZ U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ k) -
            F (pfaegT U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ k)‖ ^ 2 := by
  set z_k := pfaegZ U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ k
  set t_k := pfaegT U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ k
  set z_next := pfaegZ U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ (k + 1)
  set lam_k := pfaegStep U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ k
  have hlamk : 0 < lam_k := pfaegStep_pos U hU.nonempty hU.isClosed hU.convex F z₀ hlam₀ k
  have hz_next_mem : z_next ∈ U :=
    pfaegZ_succ_mem U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ k
  have hproj := lem21_norm_sq_le hU hy (z_k - lam_k • F t_k)
  change ‖y - z_next‖ ^ 2 ≤
    ‖y - (z_k - lam_k • F t_k)‖ ^ 2 - ‖(z_k - lam_k • F t_k) - z_next‖ ^ 2 at hproj
  have h43 : ‖z_next - y‖ ^ 2 ≤
      ‖z_k - y‖ ^ 2 - ‖z_next - z_k‖ ^ 2 + 2 * lam_k * inner ℝ (F t_k) (y - z_next) := by
    have e1 : ‖y - z_next‖ ^ 2 = ‖z_next - y‖ ^ 2 := by rw [norm_sub_rev]
    have e2 : ‖y - (z_k - lam_k • F t_k)‖ ^ 2 =
        ‖z_k - y‖ ^ 2 - 2 * lam_k * inner ℝ (F t_k) (z_k - y) + ‖lam_k • F t_k‖ ^ 2 := by
      have hs : y - (z_k - lam_k • F t_k) = lam_k • F t_k - (z_k - y) := by abel
      rw [hs, norm_sub_sq_real, inner_smul_left, RCLike.conj_to_real, real_inner_comm]
      ring
    have e3 : ‖(z_k - lam_k • F t_k) - z_next‖ ^ 2 =
        ‖z_next - z_k‖ ^ 2 - 2 * lam_k * inner ℝ (F t_k) (z_k - z_next) + ‖lam_k • F t_k‖ ^ 2 := by
      have hs : (z_k - lam_k • F t_k) - z_next = (z_k - z_next) - lam_k • F t_k := by abel
      rw [hs, norm_sub_sq_real, norm_sub_rev z_k z_next, inner_smul_right,
        real_inner_comm (z_k - z_next) (F t_k)]
      ring
    have ein : 2 * lam_k * inner ℝ (F t_k) (y - z_next) =
        2 * lam_k * inner ℝ (F t_k) (z_k - z_next) - 2 * lam_k * inner ℝ (F t_k) (z_k - y) := by
      have hs : y - z_next = (z_k - z_next) - (z_k - y) := by abel
      rw [hs, inner_sub_right]
      ring
    linarith
  have hsplit_norm : ‖z_next - z_k‖ ^ 2 =
      ‖z_next - t_k‖ ^ 2 + ‖z_k - t_k‖ ^ 2 - 2 * inner ℝ (z_next - t_k) (z_k - t_k) := by
    have hs : z_next - z_k = (z_next - t_k) - (z_k - t_k) := by abel
    rw [hs, norm_sub_sq_real]
    ring
  have hopt : inner ℝ (z_k - lam_k • F z_k - t_k) (z_next - t_k) ≤ 0 :=
    lem21_inner_le_zero hU (z_k - lam_k • F z_k) hz_next_mem
  have hinner_zk_tk : inner ℝ (z_next - t_k) (z_k - t_k) ≤
      lam_k * inner ℝ (F z_k) (z_next - t_k) := by
    have hs : z_k - lam_k • F z_k - t_k = (z_k - t_k) - lam_k • F z_k := by abel
    rw [hs, inner_sub_left, inner_smul_left, RCLike.conj_to_real] at hopt
    rw [real_inner_comm] at hopt
    linarith
  have hcs_young : 2 * lam_k * inner ℝ (F z_k - F t_k) (z_next - t_k) ≤
      lam_k ^ 2 * ‖F z_k - F t_k‖ ^ 2 + ‖z_next - t_k‖ ^ 2 := by
    have hcs : inner ℝ (F z_k - F t_k) (z_next - t_k) ≤
        ‖F z_k - F t_k‖ * ‖z_next - t_k‖ :=
      real_inner_le_norm _ _
    have hyoung : 2 * (lam_k * ‖F z_k - F t_k‖) * ‖z_next - t_k‖ ≤
        (lam_k * ‖F z_k - F t_k‖) ^ 2 + ‖z_next - t_k‖ ^ 2 :=
      two_mul_le_add_sq _ _
    calc 2 * lam_k * inner ℝ (F z_k - F t_k) (z_next - t_k)
        ≤ 2 * lam_k * (‖F z_k - F t_k‖ * ‖z_next - t_k‖) := by
          gcongr
      _ = 2 * (lam_k * ‖F z_k - F t_k‖) * ‖z_next - t_k‖ := by ring
      _ ≤ (lam_k * ‖F z_k - F t_k‖) ^ 2 + ‖z_next - t_k‖ ^ 2 := hyoung
      _ = lam_k ^ 2 * ‖F z_k - F t_k‖ ^ 2 + ‖z_next - t_k‖ ^ 2 := by ring
  have hinner_split : 2 * lam_k * inner ℝ (F t_k) (y - z_next) =
      -2 * lam_k * inner ℝ (F t_k) (t_k - y) - 2 * lam_k * inner ℝ (F t_k) (z_next - t_k) := by
    have hs : y - z_next = -(t_k - y) - (z_next - t_k) := by abel
    rw [hs, inner_sub_right, inner_neg_right]
    ring
  have hinner_diff : 2 * lam_k * inner ℝ (F z_k - F t_k) (z_next - t_k) =
      2 * lam_k * inner ℝ (F z_k) (z_next - t_k) - 2 * lam_k * inner ℝ (F t_k) (z_next - t_k) := by
    rw [inner_sub_left]
    ring
  linarith

end Lemma32

section Theorem33

variable {m : ℕ}

/-- Quasi-Fejér stepsize-variation descent constant `M` for PF-AEG. -/
noncomputable def pfaegM (lam₀ L₀ L₁ α : ℝ) : ℝ :=
  let lam_bar := pfaegLambdaBar lam₀
  if α = 1 then
    (lam_bar * L₀ + Real.sqrt lam_bar * L₁) ^ 2 *
      Real.exp (2 * L₁ * Real.sqrt lam_bar)
  else
    (lam_bar * Optimization.alphaSmoothK0 L₀ α +
      lam_bar ^ ((2 - α) / 2) * Optimization.alphaSmoothK1 L₁ α +
      lam_bar ^ ((2 - α) / (2 * (1 - α))) * Optimization.alphaSmoothK2 L₁ α) ^ 2

/-- Definitional formula for `pfaegM` when `α < 1`. -/
theorem pfaegM_of_lt_one (lam₀ L₀ L₁ : ℝ) {α : ℝ} (hα1 : α < 1) :
    pfaegM lam₀ L₀ L₁ α =
      (pfaegLambdaBar lam₀ * Optimization.alphaSmoothK0 L₀ α +
        pfaegLambdaBar lam₀ ^ ((2 - α) / 2) * Optimization.alphaSmoothK1 L₁ α +
        pfaegLambdaBar lam₀ ^ ((2 - α) / (2 * (1 - α))) *
          Optimization.alphaSmoothK2 L₁ α) ^ 2 := by
  rw [pfaegM, ite_eq_right_iff.mpr fun h ↦ (hα1.ne h).elim]

/-- Definitional formula for `pfaegM` when `α = 1`. -/
@[simp]
theorem pfaegM_one (lam₀ L₀ L₁ : ℝ) :
    pfaegM lam₀ L₀ L₁ 1 =
      (pfaegLambdaBar lam₀ * L₀ + Real.sqrt (pfaegLambdaBar lam₀) * L₁) ^ 2 *
        Real.exp (2 * L₁ * Real.sqrt (pfaegLambdaBar lam₀)) := by
  simp [pfaegM]

/-- Nonnegativity of `pfaegM`. -/
theorem pfaegM_nonneg (lam₀ L₀ L₁ α : ℝ) : 0 ≤ pfaegM lam₀ L₀ L₁ α := by
  dsimp only [pfaegM]
  split_ifs <;> positivity

/-- Denominator in the extracted stepsize lower bound for PF-AEG. -/
noncomputable def pfaegLowerDenom (lam₀ L₀ L₁ α C : ℝ) : ℝ :=
  let lam_bar := pfaegLambdaBar lam₀
  if α = 1 then
    2 * lam_bar * (L₀ + L₁ * C) ^ 2 * Real.exp (2 * L₁ * Real.sqrt lam_bar)
  else
    2 * lam_bar *
      (Optimization.alphaSmoothK0 L₀ α +
        Optimization.alphaSmoothK1 L₁ α * C ^ α +
        Optimization.alphaSmoothK2 L₁ α * lam_bar ^ (α / (2 * (1 - α)))) ^ 2

private lemma pfaegLowerDenom_nonneg {lam₀ L₀ L₁ α C : ℝ} (hlam₀ : 0 < lam₀) :
    0 ≤ pfaegLowerDenom lam₀ L₀ L₁ α C := by
  have hbar : 0 < pfaegLambdaBar lam₀ := pfaegLambdaBar_pos hlam₀
  dsimp only [pfaegLowerDenom]
  split_ifs <;> positivity

/-- Explicit positive stepsize lower bound `\underline{λ}` for PF-AEG, using `ℝ≥0∞` so that
`1 / 0 = +∞` when `L₀ = L₁ = 0`. -/
noncomputable def pfaegLambdaUnder (lam₀ lam₁ L₀ L₁ α C : ℝ) : ℝ :=
  (min (ENNReal.ofReal lam₀)
    (min (ENNReal.ofReal lam₁)
      (min (ENNReal.ofReal (pfaegLowerDenom lam₀ L₀ L₁ α C))⁻¹
        (ENNReal.ofReal (C ^ 2))⁻¹))).toReal

private lemma pfaegLambdaUnderENN_ne_top (lam₀ lam₁ L₀ L₁ α C : ℝ) :
    min (ENNReal.ofReal lam₀)
      (min (ENNReal.ofReal lam₁)
        (min (ENNReal.ofReal (pfaegLowerDenom lam₀ L₀ L₁ α C))⁻¹
          (ENNReal.ofReal (C ^ 2))⁻¹)) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_left _ _)

/-- Strict positivity of `pfaegLambdaUnder` whenever `0 < lam₀` and `0 < lam₁`. -/
theorem pfaegLambdaUnder_pos {lam₀ lam₁ L₀ L₁ α C : ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) :
    0 < pfaegLambdaUnder lam₀ lam₁ L₀ L₁ α C := by
  rw [pfaegLambdaUnder]
  refine ENNReal.toReal_pos ?_ (pfaegLambdaUnderENN_ne_top lam₀ lam₁ L₀ L₁ α C)
  refine (lt_min (ENNReal.ofReal_pos.mpr hlam₀)
    (lt_min (ENNReal.ofReal_pos.mpr hlam₁)
      (lt_min (ENNReal.inv_pos.mpr ENNReal.ofReal_ne_top)
        (ENNReal.inv_pos.mpr ENNReal.ofReal_ne_top)))).ne'

private lemma ofReal_pfaegLambdaUnder (lam₀ lam₁ L₀ L₁ α C : ℝ) :
    ENNReal.ofReal (pfaegLambdaUnder lam₀ lam₁ L₀ L₁ α C) =
      min (ENNReal.ofReal lam₀)
        (min (ENNReal.ofReal lam₁)
          (min (ENNReal.ofReal (pfaegLowerDenom lam₀ L₀ L₁ α C))⁻¹
            (ENNReal.ofReal (C ^ 2))⁻¹)) := by
  rw [pfaegLambdaUnder]
  exact ENNReal.ofReal_toReal (pfaegLambdaUnderENN_ne_top lam₀ lam₁ L₀ L₁ α C)

private lemma pfaegLambdaUnder_le_lam₀ {lam₀ lam₁ L₀ L₁ α C : ℝ} (hlam₀ : 0 ≤ lam₀) :
    pfaegLambdaUnder lam₀ lam₁ L₀ L₁ α C ≤ lam₀ := by
  have hle : ENNReal.ofReal (pfaegLambdaUnder lam₀ lam₁ L₀ L₁ α C) ≤ ENNReal.ofReal lam₀ := by
    rw [ofReal_pfaegLambdaUnder]
    exact min_le_left _ _
  exact (ENNReal.ofReal_le_ofReal_iff hlam₀).mp hle

private lemma pfaegLambdaUnder_le_lam₁ {lam₀ lam₁ L₀ L₁ α C : ℝ} (hlam₁ : 0 ≤ lam₁) :
    pfaegLambdaUnder lam₀ lam₁ L₀ L₁ α C ≤ lam₁ := by
  have hle : ENNReal.ofReal (pfaegLambdaUnder lam₀ lam₁ L₀ L₁ α C) ≤ ENNReal.ofReal lam₁ := by
    rw [ofReal_pfaegLambdaUnder]
    exact (min_le_right _ _).trans (min_le_left _ _)
  exact (ENNReal.ofReal_le_ofReal_iff hlam₁).mp hle

private lemma norm_zk_sub_tk_le_sqrt_step {U : Set (EuclideanSpace ℝ (Fin m))}
    (hU : IsVIDomain U) (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (z₀ : EuclideanSpace ℝ (Fin m)) {lam₀ : ℝ} (hlam₀ : 0 < lam₀) {k : ℕ} (hk : 1 ≤ k) :
    ‖pfaegZ U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ k -
        pfaegT U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ k‖ ≤
      Real.sqrt (pfaegStep U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ k) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  set z_k := pfaegZ U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ (j + 1)
  set t_k := pfaegT U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ (j + 1)
  set lam_k := pfaegStep U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ (j + 1)
  have hlamk : 0 < lam_k := pfaegStep_pos U hU.nonempty hU.isClosed hU.convex F z₀ hlam₀ (j + 1)
  have hz_mem : z_k ∈ U := pfaegZ_succ_mem U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ j
  have hproj : ‖projU U hU.nonempty hU.isClosed hU.convex z_k -
      projU U hU.nonempty hU.isClosed hU.convex (z_k - lam_k • F z_k)‖ ≤
      ‖z_k - (z_k - lam_k • F z_k)‖ :=
    lem21_norm_sub_le hU z_k (z_k - lam_k • F z_k)
  rw [projU_eq_self U hU.nonempty hU.isClosed hU.convex hz_mem] at hproj
  have hnorm_diff : ‖z_k - (z_k - lam_k • F z_k)‖ = lam_k * ‖F z_k‖ := by
    have hs : z_k - (z_k - lam_k • F z_k) = lam_k • F z_k := by abel
    rw [hs, norm_smul, Real.norm_of_nonneg hlamk.le]
  have hzt_le : ‖z_k - t_k‖ ≤ lam_k * ‖F z_k‖ := hproj.trans_eq hnorm_diff
  have hop := pfaegStep_mul_norm_F_sq_le_one U hU.nonempty hU.isClosed hU.convex F z₀ hlam₀
    (j + 1) (by omega)
  have hsq : ‖z_k - t_k‖ ^ 2 ≤ lam_k := by
    calc ‖z_k - t_k‖ ^ 2
        ≤ (lam_k * ‖F z_k‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hzt_le 2
      _ = lam_k * (lam_k * ‖F z_k‖ ^ 2) := by ring
      _ ≤ lam_k * 1 := mul_le_mul_of_nonneg_left hop hlamk.le
      _ = lam_k := mul_one lam_k
  exact Real.le_sqrt_of_sq_le hsq

/-- Uniform upper bound `‖z_k - t_k‖ ≤ √\bar{λ}` for all `k ≥ 1`. -/
lemma norm_zk_sub_tk_le_sqrt_bar {U : Set (EuclideanSpace ℝ (Fin m))}
    (hU : IsVIDomain U) (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (z₀ : EuclideanSpace ℝ (Fin m)) {lam₀ : ℝ} (hlam₀ : 0 < lam₀) {k : ℕ} (hk : 1 ≤ k) :
    ‖pfaegZ U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ k -
        pfaegT U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ k‖ ≤
      Real.sqrt (pfaegLambdaBar lam₀) :=
  (norm_zk_sub_tk_le_sqrt_step hU F z₀ hlam₀ hk).trans
    (Real.sqrt_le_sqrt (lem31_i_upper U hU.nonempty hU.isClosed hU.convex F z₀ hlam₀ k).2)

private lemma norm_F_diff_le_of_lt_one {U : Set (EuclideanSpace ℝ (Fin m))}
    (hU : IsVIDomain U) {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {L₀ L₁ α : ℝ} (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hα0 : 0 < α) (hα_lt : α < 1)
    (hF : IsAlphaSmoothOperator U F L₀ L₁ α)
    (z₀ : EuclideanSpace ℝ (Fin m)) {lam₀ : ℝ} (hlam₀ : 0 < lam₀) {k : ℕ} (hk : 1 ≤ k) :
    ‖F (pfaegZ U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ k) -
        F (pfaegT U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ k)‖ ≤
      ‖pfaegZ U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ k -
          pfaegT U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ k‖ *
        (Optimization.alphaSmoothK0 L₀ α +
          Optimization.alphaSmoothK1 L₁ α *
            ‖F (pfaegZ U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ k)‖ ^ α +
          Optimization.alphaSmoothK2 L₁ α *
            pfaegLambdaBar lam₀ ^ (α / (2 * (1 - α)))) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  set z_k := pfaegZ U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ (j + 1)
  set t_k := pfaegT U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ (j + 1)
  have hbar_pos : 0 < pfaegLambdaBar lam₀ := pfaegLambdaBar_pos hlam₀
  have hz_mem : z_k ∈ U := pfaegZ_succ_mem U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ j
  have ht_mem : t_k ∈ U := pfaegT_mem U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ (j + 1)
  have hzt_bar : ‖z_k - t_k‖ ≤ Real.sqrt (pfaegLambdaBar lam₀) :=
    norm_zk_sub_tk_le_sqrt_bar hU F z₀ hlam₀ (by omega)
  have h1mα : 0 < 1 - α := sub_pos.mpr hα_lt
  have hsmooth := prop3_1_i_forward hU.convex hF.continuousOn hL₀ hL₁ hα0 hα_lt
    hF.alphaSmooth ht_mem hz_mem
  rw [norm_sub_rev t_k z_k, norm_sub_rev (F t_k) (F z_k)] at hsmooth
  have hK₂ : 0 ≤ Optimization.alphaSmoothK2 L₁ α := by
    rw [Optimization.alphaSmoothK2_def]; positivity
  have hzt_rpow : ‖z_k - t_k‖ ^ (α / (1 - α)) ≤
      pfaegLambdaBar lam₀ ^ (α / (2 * (1 - α))) := by
    have hexp : (1 / 2 : ℝ) * (α / (1 - α)) = α / (2 * (1 - α)) := by
      field_simp [h1mα.ne']
    calc ‖z_k - t_k‖ ^ (α / (1 - α))
        ≤ (Real.sqrt (pfaegLambdaBar lam₀)) ^ (α / (1 - α)) :=
          Real.rpow_le_rpow (norm_nonneg _) hzt_bar (div_nonneg hα0.le h1mα.le)
      _ = (pfaegLambdaBar lam₀ ^ (1 / 2 : ℝ)) ^ (α / (1 - α)) := by rw [Real.sqrt_eq_rpow]
      _ = pfaegLambdaBar lam₀ ^ ((1 / 2 : ℝ) * (α / (1 - α))) :=
          (Real.rpow_mul hbar_pos.le _ _).symm
      _ = pfaegLambdaBar lam₀ ^ (α / (2 * (1 - α))) := by rw [hexp]
  refine hsmooth.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  gcongr

private lemma lam_mul_norm_F_diff_sq_le_M {U : Set (EuclideanSpace ℝ (Fin m))}
    (hU : IsVIDomain U) {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {L₀ L₁ α : ℝ} (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hF : IsAlphaSmoothOperator U F L₀ L₁ α)
    (z₀ : EuclideanSpace ℝ (Fin m)) {lam₀ : ℝ} (hlam₀ : 0 < lam₀) {k : ℕ} (hk : 1 ≤ k) :
    pfaegStep U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ k *
        ‖F (pfaegZ U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ k) -
          F (pfaegT U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ k)‖ ^ 2 ≤
      pfaegM lam₀ L₀ L₁ α := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  set z_k := pfaegZ U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ (j + 1)
  set t_k := pfaegT U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ (j + 1)
  set lam_k := pfaegStep U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ (j + 1)
  set lam_bar := pfaegLambdaBar lam₀
  have hlamk_pos : 0 < lam_k :=
    pfaegStep_pos U hU.nonempty hU.isClosed hU.convex F z₀ hlam₀ (j + 1)
  have hlamk_le : lam_k ≤ lam_bar :=
    (lem31_i_upper U hU.nonempty hU.isClosed hU.convex F z₀ hlam₀ (j + 1)).2
  have hbar_pos : 0 < lam_bar := pfaegLambdaBar_pos hlam₀
  have hz_mem : z_k ∈ U := pfaegZ_succ_mem U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ j
  have ht_mem : t_k ∈ U := pfaegT_mem U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ (j + 1)
  have hzt_step : ‖z_k - t_k‖ ≤ Real.sqrt lam_k :=
    norm_zk_sub_tk_le_sqrt_step hU F z₀ hlam₀ (by omega)
  have hzt_bar : ‖z_k - t_k‖ ≤ Real.sqrt lam_bar :=
    norm_zk_sub_tk_le_sqrt_bar hU F z₀ hlam₀ (by omega)
  have hop : lam_k * ‖F z_k‖ ^ 2 ≤ 1 :=
    pfaegStep_mul_norm_F_sq_le_one U hU.nonempty hU.isClosed hU.convex F z₀ hlam₀
      (j + 1) (by omega)
  rcases eq_or_lt_of_le hα1 with rfl | hα_lt
  · rw [pfaegM_one]
    have hsmooth := (prop3_1_ii_iff hU.convex hF.continuousOn hL₀ hL₁).mp
      hF.alphaSmooth t_k ht_mem z_k hz_mem
    rw [norm_sub_rev t_k z_k, norm_sub_rev (F t_k) (F z_k)] at hsmooth
    have hsqrt_F : Real.sqrt lam_k * ‖F z_k‖ ≤ 1 := by
      rw [← Real.sqrt_sq (norm_nonneg (F z_k)), ← Real.sqrt_mul hlamk_pos.le]
      exact Real.sqrt_le_one.mpr (by simpa only [sq] using hop)
    have hexp_le : Real.exp (L₁ * ‖z_k - t_k‖) ≤ Real.exp (L₁ * Real.sqrt lam_bar) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hzt_bar hL₁)
    have hlin_le : Real.sqrt lam_k * (‖z_k - t_k‖ * (L₀ + L₁ * ‖F z_k‖)) ≤
        lam_bar * L₀ + Real.sqrt lam_bar * L₁ := by
      have h1 : Real.sqrt lam_k * ‖z_k - t_k‖ * L₀ ≤ lam_bar * L₀ := by
        calc Real.sqrt lam_k * ‖z_k - t_k‖ * L₀
            ≤ Real.sqrt lam_bar * Real.sqrt lam_bar * L₀ := by gcongr
          _ = lam_bar * L₀ := by rw [Real.mul_self_sqrt hbar_pos.le]
      have h2 : (Real.sqrt lam_k * ‖F z_k‖) * ‖z_k - t_k‖ * L₁ ≤ Real.sqrt lam_bar * L₁ := by
        calc (Real.sqrt lam_k * ‖F z_k‖) * ‖z_k - t_k‖ * L₁
            ≤ 1 * Real.sqrt lam_bar * L₁ := by gcongr
          _ = Real.sqrt lam_bar * L₁ := by ring
      calc Real.sqrt lam_k * (‖z_k - t_k‖ * (L₀ + L₁ * ‖F z_k‖))
          = Real.sqrt lam_k * ‖z_k - t_k‖ * L₀ +
              (Real.sqrt lam_k * ‖F z_k‖) * ‖z_k - t_k‖ * L₁ := by ring
        _ ≤ lam_bar * L₀ + Real.sqrt lam_bar * L₁ := add_le_add h1 h2
    have hmain : Real.sqrt lam_k * ‖F z_k - F t_k‖ ≤
        (lam_bar * L₀ + Real.sqrt lam_bar * L₁) * Real.exp (L₁ * Real.sqrt lam_bar) := by
      calc Real.sqrt lam_k * ‖F z_k - F t_k‖
          ≤ Real.sqrt lam_k *
              (‖z_k - t_k‖ * (L₀ + L₁ * ‖F z_k‖) * Real.exp (L₁ * ‖z_k - t_k‖)) :=
            mul_le_mul_of_nonneg_left hsmooth (Real.sqrt_nonneg _)
        _ = (Real.sqrt lam_k * (‖z_k - t_k‖ * (L₀ + L₁ * ‖F z_k‖))) *
              Real.exp (L₁ * ‖z_k - t_k‖) := by ring
        _ ≤ (lam_bar * L₀ + Real.sqrt lam_bar * L₁) * Real.exp (L₁ * Real.sqrt lam_bar) :=
            mul_le_mul hlin_le hexp_le (Real.exp_pos _).le (by positivity)
    have hsq := pow_le_pow_left₀ (by positivity) hmain 2
    calc lam_k * ‖F z_k - F t_k‖ ^ 2
        = (Real.sqrt lam_k * ‖F z_k - F t_k‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hlamk_pos.le]
      _ ≤ ((lam_bar * L₀ + Real.sqrt lam_bar * L₁) * Real.exp (L₁ * Real.sqrt lam_bar)) ^ 2 := hsq
      _ = (lam_bar * L₀ + Real.sqrt lam_bar * L₁) ^ 2 *
            Real.exp (2 * L₁ * Real.sqrt lam_bar) := by
          rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
  · rw [pfaegM_of_lt_one lam₀ L₀ L₁ hα_lt]
    set K₀ := Optimization.alphaSmoothK0 L₀ α
    set K₁ := Optimization.alphaSmoothK1 L₁ α
    set K₂ := Optimization.alphaSmoothK2 L₁ α
    have h1mα : 0 < 1 - α := sub_pos.mpr hα_lt
    have hK₀ : 0 ≤ K₀ := by dsimp only [K₀]; rw [Optimization.alphaSmoothK0_def]; positivity
    have hK₁ : 0 ≤ K₁ := by dsimp only [K₁]; rw [Optimization.alphaSmoothK1_def]; positivity
    have hK₂ : 0 ≤ K₂ := by dsimp only [K₂]; rw [Optimization.alphaSmoothK2_def]; positivity
    have hsmooth := norm_F_diff_le_of_lt_one hU hL₀ hL₁ hα0 hα_lt hF z₀ hlam₀ (by omega : 1 ≤ j + 1)
    have hzt_lamk : Real.sqrt lam_k * ‖z_k - t_k‖ ≤ lam_k := by
      calc Real.sqrt lam_k * ‖z_k - t_k‖
          ≤ Real.sqrt lam_k * Real.sqrt lam_k :=
            mul_le_mul_of_nonneg_left hzt_step (Real.sqrt_nonneg _)
        _ = lam_k := Real.mul_self_sqrt hlamk_pos.le
    have hlam_F : lam_k * ‖F z_k‖ ^ α ≤ lam_bar ^ ((2 - α) / 2) := by
      have hid : lam_k * ‖F z_k‖ ^ α =
          lam_k ^ ((2 - α) / 2) * (lam_k * ‖F z_k‖ ^ 2) ^ (α / 2) := by
        rcases eq_or_lt_of_le (norm_nonneg (F z_k)) with hFz0 | hFz_pos
        · rw [← hFz0, Real.zero_rpow hα0.ne', mul_zero, zero_pow two_ne_zero, mul_zero,
            Real.zero_rpow (by positivity), mul_zero]
        · have hFsq_pos : 0 < ‖F z_k‖ ^ 2 := sq_pos_of_pos hFz_pos
          rw [Real.mul_rpow hlamk_pos.le hFsq_pos.le, ← Real.rpow_natCast (‖F z_k‖) 2,
            ← Real.rpow_mul hFz_pos.le, ← mul_assoc, ← Real.rpow_add hlamk_pos]
          have hexp1 : (2 - α) / 2 + α / 2 = 1 := by ring
          have hexp2 : ((2 : ℕ) : ℝ) * (α / 2) = α := by norm_num; ring
          rw [hexp1, Real.rpow_one, hexp2]
      have hpow1 : (lam_k * ‖F z_k‖ ^ 2) ^ (α / 2) ≤ 1 :=
        (Real.rpow_le_rpow (by positivity) hop (by positivity)).trans_eq (Real.one_rpow _)
      have hpow2 : lam_k ^ ((2 - α) / 2) ≤ lam_bar ^ ((2 - α) / 2) :=
        Real.rpow_le_rpow hlamk_pos.le hlamk_le (by linarith)
      calc lam_k * ‖F z_k‖ ^ α
          = lam_k ^ ((2 - α) / 2) * (lam_k * ‖F z_k‖ ^ 2) ^ (α / 2) := hid
        _ ≤ lam_bar ^ ((2 - α) / 2) * 1 :=
            mul_le_mul hpow2 hpow1 (by positivity) (by positivity)
        _ = lam_bar ^ ((2 - α) / 2) := mul_one _
    have hprod3 : Real.sqrt lam_k * ‖z_k - t_k‖ ≤ lam_bar := by
      calc Real.sqrt lam_k * ‖z_k - t_k‖
          ≤ Real.sqrt lam_bar * Real.sqrt lam_bar := by gcongr
        _ = lam_bar := Real.mul_self_sqrt hbar_pos.le
    have hexp3 : (1 : ℝ) + α / (2 * (1 - α)) = (2 - α) / (2 * (1 - α)) := by
      field_simp [h1mα.ne']; ring
    have ht2 : (Real.sqrt lam_k * ‖z_k - t_k‖) * ‖F z_k‖ ^ α ≤ lam_bar ^ ((2 - α) / 2) :=
      (mul_le_mul_of_nonneg_right hzt_lamk (by positivity)).trans hlam_F
    have ht3 : lam_bar * lam_bar ^ (α / (2 * (1 - α))) =
        lam_bar ^ ((2 - α) / (2 * (1 - α))) := by
      conv_lhs => arg 1; rw [← Real.rpow_one lam_bar]
      rw [← Real.rpow_add hbar_pos, hexp3]
    have hmain : Real.sqrt lam_k * ‖F z_k - F t_k‖ ≤
        lam_bar * K₀ + lam_bar ^ ((2 - α) / 2) * K₁ +
          lam_bar ^ ((2 - α) / (2 * (1 - α))) * K₂ := by
      calc Real.sqrt lam_k * ‖F z_k - F t_k‖
          ≤ Real.sqrt lam_k * (‖z_k - t_k‖ *
              (K₀ + K₁ * ‖F z_k‖ ^ α + K₂ * lam_bar ^ (α / (2 * (1 - α))))) :=
            mul_le_mul_of_nonneg_left hsmooth (Real.sqrt_nonneg _)
        _ = (Real.sqrt lam_k * ‖z_k - t_k‖) * K₀ +
              ((Real.sqrt lam_k * ‖z_k - t_k‖) * ‖F z_k‖ ^ α) * K₁ +
              ((Real.sqrt lam_k * ‖z_k - t_k‖) * lam_bar ^ (α / (2 * (1 - α)))) * K₂ := by ring
        _ ≤ lam_bar * K₀ + lam_bar ^ ((2 - α) / 2) * K₁ +
              (lam_bar * lam_bar ^ (α / (2 * (1 - α)))) * K₂ := by
            gcongr
        _ = lam_bar * K₀ + lam_bar ^ ((2 - α) / 2) * K₁ +
              lam_bar ^ ((2 - α) / (2 * (1 - α))) * K₂ := by
            rw [ht3]
    have hsq := pow_le_pow_left₀ (by positivity) hmain 2
    calc lam_k * ‖F z_k - F t_k‖ ^ 2
        = (Real.sqrt lam_k * ‖F z_k - F t_k‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hlamk_pos.le]
      _ ≤ (lam_bar * K₀ + lam_bar ^ ((2 - α) / 2) * K₁ +
            lam_bar ^ ((2 - α) / (2 * (1 - α))) * K₂) ^ 2 := hsq

/-- Quasi-Fejér descent inequality for PF-AEG for every `t_star ∈ viSolSet U F` and `k ≥ 1`. -/
theorem th61_i_descent {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsVIDomain U)
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {L₀ L₁ α : ℝ} (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hF : IsAlphaSmoothOperator U F L₀ L₁ α)
    {p μ : ℝ} (hsol : IsQuasiSharpVI U F p μ)
    (z₀ : EuclideanSpace ℝ (Fin m)) {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    {t_star : EuclideanSpace ℝ (Fin m)} (ht_star : t_star ∈ viSolSet U F)
    {k : ℕ} (hk : 1 ≤ k) :
    ‖pfaegZ U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ (k + 1) - t_star‖ ^ 2 ≤
      ‖pfaegZ U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ k - t_star‖ ^ 2 -
        (1 / 2 : ℝ) *
          ‖pfaegZ U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ k -
            pfaegT U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ k‖ ^ 2 -
        2 * μ * pfaegStep U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ k *
          Metric.infDist (pfaegT U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ k)
            (viSolSet U F) ^ p +
        pfaegM lam₀ L₀ L₁ α *
          max (pfaegStep U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ k -
            pfaegStep U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ (k + 1)) 0 := by
  set z_k := pfaegZ U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ k
  set t_k := pfaegT U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ k
  set z_next := pfaegZ U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ (k + 1)
  set lam_k := pfaegStep U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ k
  set lam_next := pfaegStep U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ (k + 1)
  have hlamk : 0 < lam_k := pfaegStep_pos U hU.nonempty hU.isClosed hU.convex F z₀ hlam₀ k
  have h41 := lem32_one_step hU F z₀ hlam₀ ht_star.1 k
  have hqs := hsol.quasiSharp.mul_infDist_rpow_le_inner
    (pfaegT_mem U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ k) ht_star
  have hqs_scaled : 2 * μ * lam_k * Metric.infDist t_k (viSolSet U F) ^ p ≤
      2 * lam_k * inner ℝ (F t_k) (t_k - t_star) := by
    calc 2 * μ * lam_k * Metric.infDist t_k (viSolSet U F) ^ p
        = 2 * lam_k * (μ * Metric.infDist t_k (viSolSet U F) ^ p) := by ring
      _ ≤ 2 * lam_k * inner ℝ (F t_k) (t_k - t_star) :=
          mul_le_mul_of_nonneg_left hqs (by positivity)
  have hloc := pfaegStep_local_diff_sq_le U hU.nonempty hU.isClosed hU.convex F z₀ hlam₀ k
  have hM := lam_mul_norm_F_diff_sq_le_M hU hL₀ hL₁ hα0 hα1 hF z₀ hlam₀ hk
  have hpos_nonneg : 0 ≤ max (lam_k - lam_next) 0 := le_max_right _ _
  have hlam_sq : lam_k ^ 2 ≤ lam_next * lam_k + lam_k * max (lam_k - lam_next) 0 := by
    have hsub : lam_k - lam_next ≤ max (lam_k - lam_next) 0 := le_max_left _ _
    nlinarith
  have hdiff_sq : lam_k ^ 2 * ‖F z_k - F t_k‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖z_k - t_k‖ ^ 2 + pfaegM lam₀ L₀ L₁ α * max (lam_k - lam_next) 0 := by
    calc lam_k ^ 2 * ‖F z_k - F t_k‖ ^ 2
        ≤ (lam_next * lam_k + lam_k * max (lam_k - lam_next) 0) * ‖F z_k - F t_k‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hlam_sq (sq_nonneg _)
      _ = lam_next * lam_k * ‖F z_k - F t_k‖ ^ 2 +
            (lam_k * ‖F z_k - F t_k‖ ^ 2) * max (lam_k - lam_next) 0 := by ring
      _ ≤ (1 / 2 : ℝ) * ‖z_k - t_k‖ ^ 2 + pfaegM lam₀ L₀ L₁ α * max (lam_k - lam_next) 0 :=
          add_le_add hloc (mul_le_mul_of_nonneg_right hM hpos_nonneg)
  linarith

/-- Uniform boundedness of `‖F(z_k)‖` and explicit positive stepsize lower bound
`\underline{λ} ≤ λ_k` for all `k ≥ 0`. -/
theorem th61_ii_lower_bound {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsVIDomain U)
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {L₀ L₁ α : ℝ} (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hF : IsAlphaSmoothOperator U F L₀ L₁ α)
    {p μ : ℝ} (hμ : 0 < μ) (hsol : IsQuasiSharpVI U F p μ)
    (z₀ : EuclideanSpace ℝ (Fin m)) {lam₀ : ℝ} (hlam₀ : 0 < lam₀) :
    ∃ C > 0,
      (∀ k, ‖F (pfaegZ U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ k)‖ ≤ C) ∧
      0 < pfaegLambdaUnder lam₀
        (pfaegStep U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ 1) L₀ L₁ α C ∧
      ∀ k, pfaegLambdaUnder lam₀
        (pfaegStep U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ 1) L₀ L₁ α C ≤
          pfaegStep U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ k := by
  set z := pfaegZ U hU.nonempty hU.isClosed hU.convex F z₀ lam₀
  set t := pfaegT U hU.nonempty hU.isClosed hU.convex F z₀ lam₀
  set lam := pfaegStep U hU.nonempty hU.isClosed hU.convex F z₀ lam₀
  obtain ⟨t_star, ht_star⟩ := hsol.sol_nonempty
  obtain ⟨_, hneg_sum, _⟩ :=
    lem31_iii_variation U hU.nonempty hU.isClosed hU.convex F z₀ hlam₀
  set neg : ℕ → ℝ := fun k ↦ max (-(lam (k + 1) - lam k)) 0
  have hneg_eq : ∀ k, max (lam k - lam (k + 1)) 0 = neg k := fun k ↦ by
    simp only [neg, neg_sub]
  set R_sq : ℝ := ‖z 1 - t_star‖ ^ 2 + pfaegM lam₀ L₀ L₁ α * ∑' k, neg k
  have hR_sq_nonneg : 0 ≤ R_sq := by
    have hM0 : 0 ≤ pfaegM lam₀ L₀ L₁ α := pfaegM_nonneg lam₀ L₀ L₁ α
    have hsum0 : 0 ≤ ∑' k, neg k := tsum_nonneg fun k ↦ le_max_right _ _
    positivity
  have hzk_bdd : ∀ n : ℕ, ‖z (n + 1)‖ ≤ ‖t_star‖ + Real.sqrt R_sq := by
    intro n
    have hstep : ∀ j : ℕ, ‖z (j + 2) - t_star‖ ^ 2 - ‖z (j + 1) - t_star‖ ^ 2 ≤
        pfaegM lam₀ L₀ L₁ α * neg (j + 1) := by
      intro j
      have hdesc := th61_i_descent hU hL₀ hL₁ hα0 hα1 hF hsol z₀ hlam₀ ht_star
        (by omega : 1 ≤ j + 1)
      have hlam_pos : 0 < lam (j + 1) :=
        pfaegStep_pos U hU.nonempty hU.isClosed hU.convex F z₀ hlam₀ (j + 1)
      have hq_nonneg : 0 ≤ 2 * μ * lam (j + 1) * Metric.infDist (t (j + 1)) (viSolSet U F) ^ p :=
        mul_nonneg (mul_nonneg (mul_nonneg two_pos.le hμ.le) hlam_pos.le)
          (Real.rpow_nonneg Metric.infDist_nonneg p)
      have hzt_nonneg : 0 ≤ (1 / 2 : ℝ) * ‖z (j + 1) - t (j + 1)‖ ^ 2 := by positivity
      rw [hneg_eq (j + 1)] at hdesc
      linarith
    have hsum_le : ‖z (n + 1) - t_star‖ ^ 2 - ‖z 1 - t_star‖ ^ 2 ≤
        pfaegM lam₀ L₀ L₁ α * ∑' k, neg k := by
      have htel : ‖z (n + 1) - t_star‖ ^ 2 - ‖z 1 - t_star‖ ^ 2 =
          ∑ j ∈ Finset.range n, (‖z (j + 2) - t_star‖ ^ 2 - ‖z (j + 1) - t_star‖ ^ 2) := by
        simpa using (Finset.sum_range_sub (fun j ↦ ‖z (j + 1) - t_star‖ ^ 2) n).symm
      have h1 : ∑ j ∈ Finset.range n,
            (‖z (j + 2) - t_star‖ ^ 2 - ‖z (j + 1) - t_star‖ ^ 2) ≤
          ∑ j ∈ Finset.range n, pfaegM lam₀ L₀ L₁ α * neg (j + 1) :=
        Finset.sum_le_sum fun j _ ↦ hstep j
      have h2 : ∑ j ∈ Finset.range n, neg (j + 1) ≤ ∑' k, neg k := by
        have hshift : Summable (fun j : ℕ ↦ neg (j + 1)) :=
          (summable_nat_add_iff 1).mpr hneg_sum
        have hle1 : ∑ j ∈ Finset.range n, neg (j + 1) ≤ ∑' j, neg (j + 1) :=
          hshift.sum_le_tsum (Finset.range n) fun j _ ↦ le_max_right _ _
        have hle2 : ∑' j, neg (j + 1) ≤ ∑' k, neg k := by
          have heq := hneg_sum.tsum_eq_zero_add
          linarith [show 0 ≤ neg 0 from le_max_right _ _]
        exact hle1.trans hle2
      calc ‖z (n + 1) - t_star‖ ^ 2 - ‖z 1 - t_star‖ ^ 2
          = ∑ j ∈ Finset.range n,
              (‖z (j + 2) - t_star‖ ^ 2 - ‖z (j + 1) - t_star‖ ^ 2) := htel
        _ ≤ ∑ j ∈ Finset.range n, pfaegM lam₀ L₀ L₁ α * neg (j + 1) := h1
        _ = pfaegM lam₀ L₀ L₁ α * ∑ j ∈ Finset.range n, neg (j + 1) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ pfaegM lam₀ L₀ L₁ α * ∑' k, neg k :=
            mul_le_mul_of_nonneg_left h2 (pfaegM_nonneg lam₀ L₀ L₁ α)
    have hnorm_sub : ‖z (n + 1) - t_star‖ ≤ Real.sqrt R_sq :=
      Real.le_sqrt_of_sq_le (by linarith)
    calc ‖z (n + 1)‖
        = ‖t_star + (z (n + 1) - t_star)‖ := by congr 1; abel
      _ ≤ ‖t_star‖ + ‖z (n + 1) - t_star‖ := norm_add_le _ _
      _ ≤ ‖t_star‖ + Real.sqrt R_sq := by linarith
  set S : Set (EuclideanSpace ℝ (Fin m)) := closure (Set.range fun n : ℕ ↦ z (n + 1))
  have hrange_bdd : Bornology.IsBounded (Set.range fun n : ℕ ↦ z (n + 1)) := by
    refine Metric.isBounded_range_iff.mpr
      ⟨2 * (‖t_star‖ + Real.sqrt R_sq), fun i j ↦ ?_⟩
    calc dist (z (i + 1)) (z (j + 1))
        ≤ dist (z (i + 1)) 0 + dist 0 (z (j + 1)) := dist_triangle _ 0 _
      _ = ‖z (i + 1)‖ + ‖z (j + 1)‖ := by simp [dist_zero_right, dist_zero_left]
      _ ≤ (‖t_star‖ + Real.sqrt R_sq) + (‖t_star‖ + Real.sqrt R_sq) :=
          add_le_add (hzk_bdd i) (hzk_bdd j)
      _ = 2 * (‖t_star‖ + Real.sqrt R_sq) := by ring
  have hS_compact : IsCompact S := hrange_bdd.isCompact_closure
  have hS_sub : S ⊆ U := hU.isClosed.closure_subset_iff.mpr (by
    rintro _ ⟨n, rfl⟩
    exact pfaegZ_succ_mem U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ n)
  have hS_ne : S.Nonempty := ⟨z 1, subset_closure ⟨0, rfl⟩⟩
  obtain ⟨x_max, _, hx_max⟩ :=
    hS_compact.exists_isMaxOn hS_ne (hF.continuousOn.norm.mono hS_sub)
  set C : ℝ := max 1 (max ‖F (z 0)‖ ‖F x_max‖)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hFz_le : ∀ k, ‖F (z k)‖ ≤ C := by
    intro k
    cases k with
    | zero => exact (le_max_left _ _).trans (le_max_right _ _)
    | succ n =>
      have hmem : z (n + 1) ∈ S := subset_closure ⟨n, rfl⟩
      exact (hx_max hmem).trans ((le_max_right _ _).trans (le_max_right _ _))
  set lam_under := pfaegLambdaUnder lam₀ (lam 1) L₀ L₁ α C
  have hlam1_pos : 0 < lam 1 :=
    pfaegStep_pos U hU.nonempty hU.isClosed hU.convex F z₀ hlam₀ 1
  have hlam_under_pos : 0 < lam_under := pfaegLambdaUnder_pos hlam₀ hlam1_pos
  have hlam_ge : ∀ k, lam_under ≤ lam k := by
    intro k
    induction k with
    | zero => exact (pfaegLambdaUnder_le_lam₀ hlam₀.le).trans_eq (pfaegStep_zero _ _ _ _ _ _ _).symm
    | succ k ih =>
      cases k with
      | zero => exact pfaegLambdaUnder_le_lam₁ hlam1_pos.le
      | succ n =>
        have ih' : lam_under ≤ lam (n + 1) := ih
        have hlam_next_pos : 0 < lam (n + 2) :=
          pfaegStep_pos U hU.nonempty hU.isClosed hU.convex F z₀ hlam₀ (n + 2)
        rw [← ENNReal.ofReal_le_ofReal_iff hlam_next_pos.le, ofReal_pfaegStep_succ]
        refine le_min ?_ (le_min ?_ ?_)
        · refine ENNReal.ofReal_le_ofReal ?_
          have h1 : lam_under ≤ 1 * lam (n + 1) := by simpa only [one_mul] using ih'
          have h2 : 1 ≤ 1 + pfaegEta (n + 1) := le_add_of_nonneg_right (pfaegEta_nonneg (n + 1))
          exact h1.trans (mul_le_mul_of_nonneg_right h2
            (pfaegStep_pos U hU.nonempty hU.isClosed hU.convex F z₀ hlam₀ (n + 1)).le)
        · change ENNReal.ofReal lam_under ≤
              if F (z (n + 1)) = F (t (n + 1)) then ⊤
              else ENNReal.ofReal (‖z (n + 1) - t (n + 1)‖ ^ 2) /
                ENNReal.ofReal (2 * lam (n + 1) * ‖F (z (n + 1)) - F (t (n + 1))‖ ^ 2)
          split_ifs with hFeq
          · exact le_top
          · have hz_mem : z (n + 1) ∈ U :=
              pfaegZ_succ_mem U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ n
            have ht_mem : t (n + 1) ∈ U :=
              pfaegT_mem U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ (n + 1)
            have hzt_bar : ‖z (n + 1) - t (n + 1)‖ ≤ Real.sqrt (pfaegLambdaBar lam₀) :=
              norm_zk_sub_tk_le_sqrt_bar hU F z₀ hlam₀ (by omega)
            have hlam_bar_le : lam (n + 1) ≤ pfaegLambdaBar lam₀ :=
              (lem31_i_upper U hU.nonempty hU.isClosed hU.convex F z₀ hlam₀ (n + 1)).2
            have hFz_C : ‖F (z (n + 1))‖ ≤ C := hFz_le (n + 1)
            have hdiff_denom : 2 * lam (n + 1) * ‖F (z (n + 1)) - F (t (n + 1))‖ ^ 2 ≤
                pfaegLowerDenom lam₀ L₀ L₁ α C * ‖z (n + 1) - t (n + 1)‖ ^ 2 := by
              rcases eq_or_lt_of_le hα1 with rfl | hα_lt
              · have hsmooth := (prop3_1_ii_iff hU.convex hF.continuousOn hL₀ hL₁).mp
                  hF.alphaSmooth (t (n + 1)) ht_mem (z (n + 1)) hz_mem
                rw [norm_sub_rev (t (n + 1)) (z (n + 1)),
                  norm_sub_rev (F (t (n + 1))) (F (z (n + 1)))] at hsmooth
                have hF_bound : ‖F (z (n + 1)) - F (t (n + 1))‖ ≤
                    ‖z (n + 1) - t (n + 1)‖ * (L₀ + L₁ * C) *
                      Real.exp (L₁ * Real.sqrt (pfaegLambdaBar lam₀)) := by
                  refine hsmooth.trans ?_; gcongr
                have hF_sq : ‖F (z (n + 1)) - F (t (n + 1))‖ ^ 2 ≤
                    ‖z (n + 1) - t (n + 1)‖ ^ 2 * (L₀ + L₁ * C) ^ 2 *
                      Real.exp (2 * L₁ * Real.sqrt (pfaegLambdaBar lam₀)) := by
                  refine (pow_le_pow_left₀ (norm_nonneg _) hF_bound 2).trans_eq ?_
                  rw [mul_pow, mul_pow, ← Real.exp_nat_mul]; ring_nf
                have hdenom_eq : pfaegLowerDenom lam₀ L₀ L₁ 1 C =
                    2 * pfaegLambdaBar lam₀ * (L₀ + L₁ * C) ^ 2 *
                      Real.exp (2 * L₁ * Real.sqrt (pfaegLambdaBar lam₀)) := by
                  simp [pfaegLowerDenom]
                rw [hdenom_eq]
                calc 2 * lam (n + 1) * ‖F (z (n + 1)) - F (t (n + 1))‖ ^ 2
                    ≤ 2 * pfaegLambdaBar lam₀ *
                        (‖z (n + 1) - t (n + 1)‖ ^ 2 * (L₀ + L₁ * C) ^ 2 *
                          Real.exp (2 * L₁ * Real.sqrt (pfaegLambdaBar lam₀))) :=
                      mul_le_mul (mul_le_mul_of_nonneg_left hlam_bar_le two_pos.le)
                        hF_sq (sq_nonneg _) (mul_pos two_pos (pfaegLambdaBar_pos hlam₀)).le
                  _ = 2 * pfaegLambdaBar lam₀ * (L₀ + L₁ * C) ^ 2 *
                        Real.exp (2 * L₁ * Real.sqrt (pfaegLambdaBar lam₀)) *
                        ‖z (n + 1) - t (n + 1)‖ ^ 2 := by ring
              · have hsmooth := norm_F_diff_le_of_lt_one hU hL₀ hL₁ hα0 hα_lt hF z₀ hlam₀
                  (by omega : 1 ≤ n + 1)
                have hK₁ : 0 ≤ Optimization.alphaSmoothK1 L₁ α := by
                  rw [Optimization.alphaSmoothK1_def]; positivity
                have hF_bound : ‖F (z (n + 1)) - F (t (n + 1))‖ ≤
                    ‖z (n + 1) - t (n + 1)‖ *
                      (Optimization.alphaSmoothK0 L₀ α +
                        Optimization.alphaSmoothK1 L₁ α * C ^ α +
                        Optimization.alphaSmoothK2 L₁ α *
                          pfaegLambdaBar lam₀ ^ (α / (2 * (1 - α)))) := by
                  refine hsmooth.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
                  gcongr
                have hF_sq : ‖F (z (n + 1)) - F (t (n + 1))‖ ^ 2 ≤
                    ‖z (n + 1) - t (n + 1)‖ ^ 2 *
                      (Optimization.alphaSmoothK0 L₀ α +
                        Optimization.alphaSmoothK1 L₁ α * C ^ α +
                        Optimization.alphaSmoothK2 L₁ α *
                          pfaegLambdaBar lam₀ ^ (α / (2 * (1 - α)))) ^ 2 :=
                  (pow_le_pow_left₀ (norm_nonneg _) hF_bound 2).trans_eq (mul_pow _ _ 2)
                have hdenom_eq : pfaegLowerDenom lam₀ L₀ L₁ α C =
                    2 * pfaegLambdaBar lam₀ *
                      (Optimization.alphaSmoothK0 L₀ α +
                        Optimization.alphaSmoothK1 L₁ α * C ^ α +
                        Optimization.alphaSmoothK2 L₁ α *
                          pfaegLambdaBar lam₀ ^ (α / (2 * (1 - α)))) ^ 2 := by
                  rw [pfaegLowerDenom, ite_eq_right_iff.mpr fun h ↦ (hα_lt.ne h).elim]
                rw [hdenom_eq]
                calc 2 * lam (n + 1) * ‖F (z (n + 1)) - F (t (n + 1))‖ ^ 2
                    ≤ 2 * pfaegLambdaBar lam₀ * (‖z (n + 1) - t (n + 1)‖ ^ 2 *
                        (Optimization.alphaSmoothK0 L₀ α +
                          Optimization.alphaSmoothK1 L₁ α * C ^ α +
                          Optimization.alphaSmoothK2 L₁ α *
                            pfaegLambdaBar lam₀ ^ (α / (2 * (1 - α)))) ^ 2) :=
                      mul_le_mul (mul_le_mul_of_nonneg_left hlam_bar_le two_pos.le)
                        hF_sq (sq_nonneg _) (mul_pos two_pos (pfaegLambdaBar_pos hlam₀)).le
                  _ = 2 * pfaegLambdaBar lam₀ *
                        (Optimization.alphaSmoothK0 L₀ α +
                          Optimization.alphaSmoothK1 L₁ α * C ^ α +
                          Optimization.alphaSmoothK2 L₁ α *
                            pfaegLambdaBar lam₀ ^ (α / (2 * (1 - α)))) ^ 2 *
                        ‖z (n + 1) - t (n + 1)‖ ^ 2 := by ring
            have hlam_n1_pos : 0 < lam (n + 1) :=
              pfaegStep_pos U hU.nonempty hU.isClosed hU.convex F z₀ hlam₀ (n + 1)
            have hden_pos : 0 < 2 * lam (n + 1) * ‖F (z (n + 1)) - F (t (n + 1))‖ ^ 2 :=
              mul_pos (mul_pos two_pos hlam_n1_pos) (sq_pos_of_pos (norm_sub_pos_iff.mpr hFeq))
            rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hden_pos).ne')
              (Or.inl ENNReal.ofReal_ne_top)]
            have hunder_inv : ENNReal.ofReal lam_under ≤
                (ENNReal.ofReal (pfaegLowerDenom lam₀ L₀ L₁ α C))⁻¹ := by
              rw [ofReal_pfaegLambdaUnder]
              exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
            have hmul_enn : ENNReal.ofReal (2 * lam (n + 1) * ‖F (z (n + 1)) - F (t (n + 1))‖ ^ 2) ≤
                ENNReal.ofReal (pfaegLowerDenom lam₀ L₀ L₁ α C) *
                  ENNReal.ofReal (‖z (n + 1) - t (n + 1)‖ ^ 2) := by
              rw [← ENNReal.ofReal_mul (pfaegLowerDenom_nonneg hlam₀)]
              exact ENNReal.ofReal_le_ofReal hdiff_denom
            calc ENNReal.ofReal lam_under *
                  ENNReal.ofReal (2 * lam (n + 1) * ‖F (z (n + 1)) - F (t (n + 1))‖ ^ 2)
                ≤ (ENNReal.ofReal (pfaegLowerDenom lam₀ L₀ L₁ α C))⁻¹ *
                    (ENNReal.ofReal (pfaegLowerDenom lam₀ L₀ L₁ α C) *
                      ENNReal.ofReal (‖z (n + 1) - t (n + 1)‖ ^ 2)) :=
                  mul_le_mul' hunder_inv hmul_enn
              _ = ((ENNReal.ofReal (pfaegLowerDenom lam₀ L₀ L₁ α C))⁻¹ *
                    ENNReal.ofReal (pfaegLowerDenom lam₀ L₀ L₁ α C)) *
                    ENNReal.ofReal (‖z (n + 1) - t (n + 1)‖ ^ 2) := by ring
              _ ≤ 1 * ENNReal.ofReal (‖z (n + 1) - t (n + 1)‖ ^ 2) :=
                  mul_le_mul_of_nonneg_right
                    (ENNReal.inv_mul_le_one (a := ENNReal.ofReal (pfaegLowerDenom lam₀ L₀ L₁ α C)))
                    bot_le
              _ = ENNReal.ofReal (‖z (n + 1) - t (n + 1)‖ ^ 2) := one_mul _
        · have hunder_C : ENNReal.ofReal lam_under ≤ (ENNReal.ofReal (C ^ 2))⁻¹ := by
            rw [ofReal_pfaegLambdaUnder]
            exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
          have hFz_sq : ‖F (z (n + 2))‖ ^ 2 ≤ C ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hFz_le (n + 2)) 2
          have hC_inv : (ENNReal.ofReal (C ^ 2))⁻¹ ≤
              (ENNReal.ofReal (‖F (z (n + 2))‖ ^ 2))⁻¹ :=
            ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hFz_sq)
          exact hunder_C.trans hC_inv
  exact ⟨C, hC_pos, hFz_le, hlam_under_pos, hlam_ge⟩

private lemma one_step_ratio_estimate {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsVIDomain U)
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {p μ : ℝ} (hsol : IsQuasiSharpVI U F p μ)
    (z₀ : EuclideanSpace ℝ (Fin m)) {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    {t_star : EuclideanSpace ℝ (Fin m)} (ht_star : t_star ∈ viSolSet U F) (k : ℕ) :
    ‖pfaegZ U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ (k + 1) - t_star‖ ^ 2 ≤
      ‖pfaegZ U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ k - t_star‖ ^ 2 -
        (1 - pfaegStep U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ k /
          (2 * pfaegStep U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ (k + 1))) *
          ‖pfaegZ U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ k -
            pfaegT U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ k‖ ^ 2 -
        2 * μ * pfaegStep U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ k *
          Metric.infDist (pfaegT U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ k)
            (viSolSet U F) ^ p := by
  set z_k := pfaegZ U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ k
  set t_k := pfaegT U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ k
  set z_next := pfaegZ U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ (k + 1)
  set lam_k := pfaegStep U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ k
  set lam_next := pfaegStep U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ (k + 1)
  have hlamk : 0 < lam_k := pfaegStep_pos U hU.nonempty hU.isClosed hU.convex F z₀ hlam₀ k
  have hlamnext : 0 < lam_next :=
    pfaegStep_pos U hU.nonempty hU.isClosed hU.convex F z₀ hlam₀ (k + 1)
  have h41 := lem32_one_step hU F z₀ hlam₀ ht_star.1 k
  have hqs := hsol.quasiSharp.mul_infDist_rpow_le_inner
    (pfaegT_mem U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ k) ht_star
  have hqs_scaled : 2 * μ * lam_k * Metric.infDist t_k (viSolSet U F) ^ p ≤
      2 * lam_k * inner ℝ (F t_k) (t_k - t_star) := by
    calc 2 * μ * lam_k * Metric.infDist t_k (viSolSet U F) ^ p
        = 2 * lam_k * (μ * Metric.infDist t_k (viSolSet U F) ^ p) := by ring
      _ ≤ 2 * lam_k * inner ℝ (F t_k) (t_k - t_star) :=
          mul_le_mul_of_nonneg_left hqs (by positivity)
  have hloc := pfaegStep_local_diff_sq_le U hU.nonempty hU.isClosed hU.convex F z₀ hlam₀ k
  have hdiff_le : lam_k ^ 2 * ‖F z_k - F t_k‖ ^ 2 ≤
      (lam_k / (2 * lam_next)) * ‖z_k - t_k‖ ^ 2 := by
    have heq1 : lam_k ^ 2 * ‖F z_k - F t_k‖ ^ 2 =
        (lam_k / lam_next) * (lam_next * lam_k * ‖F z_k - F t_k‖ ^ 2) := by
      field_simp [hlamnext.ne']
    have heq2 : (lam_k / lam_next) * ((1 / 2 : ℝ) * ‖z_k - t_k‖ ^ 2) =
        (lam_k / (2 * lam_next)) * ‖z_k - t_k‖ ^ 2 := by ring
    rw [heq1, ← heq2]
    exact mul_le_mul_of_nonneg_left hloc (div_nonneg hlamk.le hlamnext.le)
  have hsplit : ‖z_k - t_k‖ ^ 2 - (lam_k / (2 * lam_next)) * ‖z_k - t_k‖ ^ 2 =
      (1 - lam_k / (2 * lam_next)) * ‖z_k - t_k‖ ^ 2 := by ring
  linarith

private lemma exists_tail_quarter_descent {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsVIDomain U)
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {p μ : ℝ} (hμ : 0 < μ) (hsol : IsQuasiSharpVI U F p μ)
    (z₀ : EuclideanSpace ℝ (Fin m)) {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    {lam_under : ℝ} (hlam_under_pos : 0 < lam_under)
    (hlam_under : ∀ k, lam_under ≤ pfaegStep U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ k) :
    ∃ k₀ ≥ 1, ∀ t_star ∈ viSolSet U F, ∀ k ≥ k₀,
      ‖pfaegZ U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ (k + 1) - t_star‖ ^ 2 ≤
        ‖pfaegZ U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ k - t_star‖ ^ 2 -
          (1 / 4 : ℝ) *
            ‖pfaegZ U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ k -
              pfaegT U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ k‖ ^ 2 -
          2 * μ * lam_under *
            Metric.infDist (pfaegT U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ k)
              (viSolSet U F) ^ p := by
  set z := pfaegZ U hU.nonempty hU.isClosed hU.convex F z₀ lam₀
  set t := pfaegT U hU.nonempty hU.isClosed hU.convex F z₀ lam₀
  set lam := pfaegStep U hU.nonempty hU.isClosed hU.convex F z₀ lam₀
  obtain ⟨lam_inf, _, hlam_lim⟩ :=
    lem31_ii_converges U hU.nonempty hU.isClosed hU.convex F z₀ hlam₀
  have hlam_inf_pos : 0 < lam_inf := hlam_under_pos.trans_le (ge_of_tendsto' hlam_lim hlam_under)
  have hratio_lim : Tendsto (fun k ↦ 1 - lam k / (2 * lam (k + 1))) atTop (𝓝 (1 / 2 : ℝ)) := by
    have hnext : Tendsto (fun k ↦ lam (k + 1)) atTop (𝓝 lam_inf) :=
      (tendsto_add_atTop_iff_nat 1).mpr hlam_lim
    have hdiv : Tendsto (fun k ↦ lam k / (2 * lam (k + 1))) atTop
        (𝓝 (lam_inf / (2 * lam_inf))) :=
      hlam_lim.div (hnext.const_mul 2) (by positivity)
    have heq : 1 - lam_inf / (2 * lam_inf) = (1 / 2 : ℝ) := by
      field_simp [hlam_inf_pos.ne']
      norm_num
    rw [← heq]
    exact tendsto_const_nhds.sub hdiv
  have hev : ∀ᶠ k in atTop, (1 / 4 : ℝ) ≤ 1 - lam k / (2 * lam (k + 1)) :=
    ((tendsto_order.mp hratio_lim).1 (1 / 4 : ℝ) (by norm_num)).mono fun _ h ↦ h.le
  obtain ⟨K, hK⟩ := eventually_atTop.mp hev
  refine ⟨max K 1, le_max_right K 1, fun t_star ht_star k hk ↦ ?_⟩
  have hratio_ge : (1 / 4 : ℝ) ≤ 1 - lam k / (2 * lam (k + 1)) :=
    hK k ((le_max_left K 1).trans hk)
  have h1 := one_step_ratio_estimate hU hsol z₀ hlam₀ ht_star k
  have h2 : (1 / 4 : ℝ) * ‖z k - t k‖ ^ 2 ≤
      (1 - lam k / (2 * lam (k + 1))) * ‖z k - t k‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hratio_ge (sq_nonneg _)
  have h3 : 2 * μ * lam_under * Metric.infDist (t k) (viSolSet U F) ^ p ≤
      2 * μ * lam k * Metric.infDist (t k) (viSolSet U F) ^ p :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hlam_under k) (by positivity))
      (Real.rpow_nonneg Metric.infDist_nonneg p)
  linarith

/-- Full-sequence convergence of both `{z_k}` and `{t_k}` generated by PF-AEG to a common
variational inequality solution `\bar{t} ∈ viSolSet U F`. -/
theorem th61_iii_convergence {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsVIDomain U)
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {L₀ L₁ α : ℝ} (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hF : IsAlphaSmoothOperator U F L₀ L₁ α)
    {p μ : ℝ} (hp : 0 < p) (hμ : 0 < μ) (hsol : IsQuasiSharpVI U F p μ)
    (z₀ : EuclideanSpace ℝ (Fin m)) {lam₀ : ℝ} (hlam₀ : 0 < lam₀) :
    ∃ t_bar ∈ viSolSet U F,
      Tendsto (pfaegZ U hU.nonempty hU.isClosed hU.convex F z₀ lam₀) atTop (𝓝 t_bar) ∧
      Tendsto (pfaegT U hU.nonempty hU.isClosed hU.convex F z₀ lam₀) atTop (𝓝 t_bar) := by
  set z := pfaegZ U hU.nonempty hU.isClosed hU.convex F z₀ lam₀
  set t := pfaegT U hU.nonempty hU.isClosed hU.convex F z₀ lam₀
  set lam := pfaegStep U hU.nonempty hU.isClosed hU.convex F z₀ lam₀
  obtain ⟨C, _, _, hlam_under_pos, hlam_under⟩ :=
    th61_ii_lower_bound hU hL₀ hL₁ hα0 hα1 hF hμ hsol z₀ hlam₀
  set lam_under := pfaegLambdaUnder lam₀ (lam 1) L₀ L₁ α C
  obtain ⟨k₀, hk₀, htail⟩ :=
    exists_tail_quarter_descent hU hμ hsol z₀ hlam₀ hlam_under_pos hlam_under
  obtain ⟨t_star, ht_star⟩ := hsol.sol_nonempty
  let v : ℕ → ℝ := fun k ↦ ‖z k - t_star‖ ^ 2
  let w : ℕ → ℝ := fun k ↦
    (1 / 4 : ℝ) * ‖z k - t k‖ ^ 2 +
      2 * μ * lam_under * Metric.infDist (t k) (viSolSet U F) ^ p
  have hv_nonneg : ∀ k ≥ k₀, 0 ≤ v k := fun k _ ↦ sq_nonneg _
  have hw_nonneg : ∀ k ≥ k₀, 0 ≤ w k := fun k _ ↦ by
    have h1 : 0 ≤ (1 / 4 : ℝ) * ‖z k - t k‖ ^ 2 := by positivity
    have h2 : 0 ≤ 2 * μ * lam_under * Metric.infDist (t k) (viSolSet U F) ^ p :=
      mul_nonneg (mul_nonneg (mul_nonneg two_pos.le hμ.le) hlam_under_pos.le)
        (Real.rpow_nonneg Metric.infDist_nonneg p)
    exact add_nonneg h1 h2
  have hrec : ∀ k ≥ k₀, v (k + 1) ≤ (1 + (0 : ℕ → ℝ) k) * v k - w k + (0 : ℕ → ℝ) k := by
    intro k hk
    simp only [Pi.zero_apply, add_zero, one_mul]
    have hdesc := htail t_star ht_star k hk
    dsimp only [v, w]
    linarith
  obtain ⟨_, hw_sum⟩ := lem23_robbins_siegmund_from hv_nonneg hw_nonneg (fun _ _ ↦ le_rfl)
    (fun _ _ ↦ le_rfl) hrec summable_zero summable_zero
  have hw_zero : Tendsto w atTop (𝓝 0) := hw_sum.tendsto_atTop_zero
  have hzt_sq_zero : Tendsto (fun k ↦ ‖z k - t k‖ ^ 2) atTop (𝓝 0) := by
    have hmul_zero : Tendsto (fun k ↦ 4 * w k) atTop (𝓝 0) := by
      simpa only [mul_zero] using hw_zero.const_mul 4
    refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) hmul_zero
    have h2 : 0 ≤ 2 * μ * lam_under * Metric.infDist (t k) (viSolSet U F) ^ p :=
      mul_nonneg (mul_nonneg (mul_nonneg two_pos.le hμ.le) hlam_under_pos.le)
        (Real.rpow_nonneg Metric.infDist_nonneg p)
    dsimp only [w]
    linarith
  have hzt_zero : Tendsto (fun k ↦ ‖z k - t k‖) atTop (𝓝 0) := by
    have hsqrt := hzt_sq_zero.sqrt
    simpa [Real.sqrt_zero] using hsqrt
  have hinf_rpow_zero : Tendsto (fun k ↦ Metric.infDist (t k) (viSolSet U F) ^ p) atTop (𝓝 0) := by
    have hmul_zero : Tendsto (fun k ↦ (2 * μ * lam_under)⁻¹ * w k) atTop (𝓝 0) := by
      simpa only [mul_zero] using hw_zero.const_mul (2 * μ * lam_under)⁻¹
    refine squeeze_zero (fun _ ↦ Real.rpow_nonneg Metric.infDist_nonneg p) (fun k ↦ ?_) hmul_zero
    have h1 : 0 ≤ (1 / 4 : ℝ) * ‖z k - t k‖ ^ 2 := by positivity
    have hc_pos : 0 < 2 * μ * lam_under := by positivity
    dsimp only [w]
    calc Metric.infDist (t k) (viSolSet U F) ^ p
        = (2 * μ * lam_under)⁻¹ *
            (2 * μ * lam_under * Metric.infDist (t k) (viSolSet U F) ^ p) := by
          field_simp [hc_pos.ne']
      _ ≤ (2 * μ * lam_under)⁻¹ *
            ((1 / 4 : ℝ) * ‖z k - t k‖ ^ 2 +
              2 * μ * lam_under * Metric.infDist (t k) (viSolSet U F) ^ p) := by
          gcongr
          linarith
  have hinf_zero : Tendsto (fun k ↦ Metric.infDist (t k) (viSolSet U F)) atTop (𝓝 0) := by
    have hrpow : Tendsto (fun k ↦ (Metric.infDist (t k) (viSolSet U F) ^ p) ^ (1 / p))
        atTop (𝓝 ((0 : ℝ) ^ (1 / p))) :=
      (continuous_id.rpow_const (fun _ ↦ Or.inr (by positivity))).continuousAt.tendsto.comp
        hinf_rpow_zero
    rw [Real.zero_rpow (by positivity)] at hrpow
    refine hrpow.congr fun k ↦ ?_
    rw [← Real.rpow_mul Metric.infDist_nonneg, mul_one_div_cancel hp.ne', Real.rpow_one]
  have hfejer : ∀ s ∈ viSolSet U F, ∀ k ≥ k₀, ‖z (k + 1) - s‖ ≤ ‖z k - s‖ := by
    intro s hs k hk
    have hdesc := htail s hs k hk
    have h1 : 0 ≤ (1 / 4 : ℝ) * ‖z k - t k‖ ^ 2 := by positivity
    have h2 : 0 ≤ 2 * μ * lam_under * Metric.infDist (t k) (viSolSet U F) ^ p :=
      mul_nonneg (mul_nonneg (mul_nonneg two_pos.le hμ.le) hlam_under_pos.le)
        (Real.rpow_nonneg Metric.infDist_nonneg p)
    have hsq : ‖z (k + 1) - s‖ ^ 2 ≤ ‖z k - s‖ ^ 2 := by linarith
    nlinarith [norm_nonneg (z (k + 1) - s), norm_nonneg (z k - s)]
  have hcluster : ∀ y : EuclideanSpace ℝ (Fin m),
      MapClusterPt y atTop z → y ∈ viSolSet U F := by
    intro y hy
    have hy_t : ∀ ε > 0, ∃ᶠ k in atTop, dist (t k) y < ε := by
      intro ε hε
      have hhalf : 0 < ε / 2 := half_pos hε
      have hz_freq : ∃ᶠ k in atTop, z k ∈ Metric.ball y (ε / 2) :=
        Filter.frequently_map.mp
          (clusterPt_iff_frequently.mp hy _ (Metric.ball_mem_nhds y hhalf))
      have hzt_ev : ∀ᶠ k in atTop, ‖z k - t k‖ < ε / 2 :=
        (tendsto_order.mp hzt_zero).2 (ε / 2) hhalf
      refine (hz_freq.and_eventually hzt_ev).mono fun k ⟨hzk, hzt⟩ ↦ ?_
      rw [Metric.mem_ball] at hzk
      calc dist (t k) y
          ≤ dist (t k) (z k) + dist (z k) y := dist_triangle _ _ _
        _ = ‖z k - t k‖ + dist (z k) y := by rw [dist_comm (t k) (z k), dist_eq_norm]
        _ < ε / 2 + ε / 2 := add_lt_add hzt hzk
        _ = ε := add_halves ε
    have hinf_y : Metric.infDist y (viSolSet U F) = 0 := by
      by_contra hne
      have hpos : 0 < Metric.infDist y (viSolSet U F) :=
        lt_of_le_of_ne Metric.infDist_nonneg (Ne.symm hne)
      set δ := Metric.infDist y (viSolSet U F) / 2
      have hδ : 0 < δ := half_pos hpos
      have ht_freq : ∃ᶠ k in atTop, dist (t k) y < δ := hy_t δ hδ
      have hinf_ev : ∀ᶠ k in atTop, Metric.infDist (t k) (viSolSet U F) < δ :=
        (tendsto_order.mp hinf_zero).2 δ hδ
      obtain ⟨k, htk, hinf_k⟩ := (ht_freq.and_eventually hinf_ev).exists
      have htri : Metric.infDist y (viSolSet U F) ≤
          Metric.infDist (t k) (viSolSet U F) + dist y (t k) :=
        Metric.infDist_le_infDist_add_dist
      rw [dist_comm y (t k)] at htri
      dsimp only [δ] at htk hinf_k
      linarith
    exact ((isClosed_viSolSet_of_isVIDomain hU hF.continuousOn).mem_iff_infDist_zero
      hsol.sol_nonempty).mpr hinf_y
  obtain ⟨t_bar, ht_bar, hz_lim⟩ :=
    lem_fejer_tendsto_from hsol.sol_nonempty hfejer hcluster
  have ht_lim : Tendsto t atTop (𝓝 t_bar) := by
    have hdiff_zero : Tendsto (fun k ↦ z k - t k) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr hzt_zero
    have hsub := hz_lim.sub hdiff_zero
    simpa only [sub_zero, sub_sub_cancel] using hsub
  exact ⟨t_bar, ht_bar, hz_lim, ht_lim⟩

end Theorem33

end Papers.arxiv_2610_14839

