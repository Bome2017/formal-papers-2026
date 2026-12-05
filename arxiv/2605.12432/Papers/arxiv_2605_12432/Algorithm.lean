module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trang H. Tran, Luis Nunes Vicente,
   "Stochastic block coordinate and function alternation for multi-objective optimization and
   learning", arXiv:2605.12432 (v1), https://arxiv.org/abs/2605.12432. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Filtration
public import Papers.arxiv_2605_12432.BlockDecomposition

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Block-SMOO Algorithm, Telescoping Identities, and Filtration Measurability

This module formalizes Algorithm 1 and Appendix A (Eq. (A.2))
of Trang H. Tran and Luis Nunes Vicente,
*Stochastic block coordinate and function alternation for multi-objective optimization and learning*
(`arXiv:2605.12432v1`):

- **Three-loop Block-SMOO dynamics** (`blockSmooStep`, `blockSmooInner`, `blockSmooBlock`,
  `blockSmooOuter`, `blockSmooIterate`): at outer iteration `t`, given step size `α t` and block
  permutation `σ_perm t : Equiv.Perm (Fin s)`, for each block loop index `i ∈ {0, ..., s - 1}`
  with active block `b = σ_perm t ⟨i, hi⟩` and objective schedule `π t ⟨i, hi⟩ : Fin p → Fin q`,
  the inner loop (`j ∈ {0, ..., p - 1}`) applies
  `x^{t,i,j+1} = x^{t,i,j} - α_t U_b (U_b† g_{π_{t,i}(j)}(x^{t,i,j}, ξ^{t,i,j}))`, leaving all
  inactive blocks `b' ≠ b` invariant. Note: Algorithm 1 line 11 writes `x^{t+1,0,0} = x^{t,s,p}`
  for the end-of-cycle state `x^{t,s,0} = x^{t,s-1,p}` (`0 < s`).
- **Telescoping displacement identities and special-case reductions**: exact sum decompositions for
  `x^{t,i,j} - x^{t,i,0}`, `x^{t,i,0} - x^{t,0,0}`, and `x^{t,i,j} - x^{t,0,0}`, together with the
  single-objective (`q = 1`, stochastic BCD), single-block (`s = 1`, alternating function
  minimization), and single-objective single-block (`q = 1, s = 1`, classical SGD) reductions
  noted in Section 2.
- **Filtration measurability and independence-Fubini conditional expectation** (`lexStepIndex`,
  `stronglyMeasurable_blockSmooIterate`, `integral_comp_of_indepFun`,
  `condExp_comp_ae_eq_of_indep`): proving that every iterate `x^{t,i,j}` is measurable with
  respect to the natural lexicographic filtration `ℱ ((t * s + i) * p + j)` (`Appendix A`) and
  deriving the conditional expectation law for `φ (X ω) (ξ ω)` when `X` is `m`-measurable and `ξ`
  is independent of `m`.

## Main declarations

- `Papers.arxiv_2605_12432.blockSmooStep`, `Papers.arxiv_2605_12432.blockSmooIterate`,
  `Papers.arxiv_2605_12432.blockSmooIterate_succ_inner`,
  `Papers.arxiv_2605_12432.blockProj_blockSmooIterate_succ_self`,
  `Papers.arxiv_2605_12432.blockProj_blockSmooIterate_succ_of_ne`.
- `Papers.arxiv_2605_12432.blockSmooIterate_inner_sub_zero`,
  `Papers.arxiv_2605_12432.blockSmooIterate_block_sub_zero`,
  `Papers.arxiv_2605_12432.blockSmooIterate_sgd_reduction`,
  `Papers.arxiv_2605_12432.blockSmooIterate_bcd_reduction`,
  `Papers.arxiv_2605_12432.blockSmooIterate_alt_func_reduction`.
- `Papers.arxiv_2605_12432.lexStepIndex`,
  `Papers.arxiv_2605_12432.stronglyMeasurable_blockSmooIterate`,
  `Papers.arxiv_2605_12432.integral_comp_of_indepFun`,
  `Papers.arxiv_2605_12432.integrable_comp_of_indepFun_nonneg`,
  `Papers.arxiv_2605_12432.integrable_comp_of_indep_nonneg`,
  `Papers.arxiv_2605_12432.condExp_comp_ae_eq_of_indep`.

## Source correspondence

- Section 2 (Algorithm 1, lines 321–346) and Appendix A (Eq. (A.2), lines 747–751).
-/

@[expose] public section

open scoped InnerProductSpace BigOperators MeasureTheory ProbabilityTheory
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2605_12432

/-! ### Three-loop Block-SMOO iteration (`Algorithm 1` / `\label{eq:alg_update}`) -/

section AlgorithmDef

variable {n s q p : ℕ} {Ξ : Type*}

/-- Single inner stochastic partial-gradient step on block `b : Fin s` for objective `k : Fin q`
with step size `α_t : ℝ`: `x - α_t • U_b (U_b† g_k(x, ξ_val))`. -/
noncomputable def blockSmooStep (P : BlockPartition n s) (α_t : ℝ) (b : Fin s) (k : Fin q)
    (g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)) (ξ_val : Ξ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  x - α_t • P.blockEmbed b (P.blockProj b (g k x ξ_val))

/-- Definitional formula for `blockSmooStep`. -/
theorem blockSmooStep_def (P : BlockPartition n s) (α_t : ℝ) (b : Fin s) (k : Fin q)
    (g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)) (ξ_val : Ξ)
    (x : EuclideanSpace ℝ (Fin n)) :
    blockSmooStep P α_t b k g ξ_val x =
      x - α_t • P.blockEmbed b (P.blockProj b (g k x ξ_val)) := rfl

/-- Active block coordinate update under `blockSmooStep` (Algorithm 1 line 8):
`U_b† (step x) = U_b† x - α_t • U_b† g_k(x, ξ_val)`. -/
@[simp, grind =]
theorem blockProj_blockSmooStep_self (P : BlockPartition n s) (α_t : ℝ) (b : Fin s) (k : Fin q)
    (g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)) (ξ_val : Ξ)
    (x : EuclideanSpace ℝ (Fin n)) :
    P.blockProj b (blockSmooStep P α_t b k g ξ_val x) =
      P.blockProj b x - α_t • P.blockProj b (g k x ξ_val) := by
  simp [blockSmooStep_def, map_sub, map_smul]

/-- Inactive block coordinates `b' ≠ b` remain invariant under `blockSmooStep`
(Algorithm 1 line 9): `U_{b'}† (step x) = U_{b'}† x`. -/
@[simp]
theorem blockProj_blockSmooStep_of_ne (P : BlockPartition n s) (α_t : ℝ) {b b' : Fin s}
    (hne : b' ≠ b) (k : Fin q)
    (g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)) (ξ_val : Ξ)
    (x : EuclideanSpace ℝ (Fin n)) :
    P.blockProj b' (blockSmooStep P α_t b k g ξ_val x) = P.blockProj b' x := by
  simp [blockSmooStep_def, map_sub, map_smul, P.blockProj_blockEmbed_of_ne hne]

/-- Inner loop (`j = 0, ..., p`) over scheduled objectives `π_ti : Fin p → Fin q` for fixed
block `b : Fin s` (Algorithm 1 lines 6–9). -/
noncomputable def blockSmooInner (P : BlockPartition n s) (α_t : ℝ) (b : Fin s)
    (π_ti : Fin p → Fin q)
    (g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (ξ_ti : Fin p → Ξ) (x : EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x
  | j + 1 =>
    if hj : j < p then
      blockSmooStep P α_t b (π_ti ⟨j, hj⟩) g (ξ_ti ⟨j, hj⟩)
        (blockSmooInner P α_t b π_ti g ξ_ti x j)
    else
      blockSmooInner P α_t b π_ti g ξ_ti x j

/-- Middle block loop (`i = 0, ..., s`) over block permutation `σ_t : Equiv.Perm (Fin s)`
(Algorithm 1 lines 4–10). -/
noncomputable def blockSmooBlock (P : BlockPartition n s) (α_t : ℝ)
    (σ_t : Equiv.Perm (Fin s)) (π_t : Fin s → Fin p → Fin q)
    (g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (ξ_t : Fin s → Fin p → Ξ) (x : EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x
  | i + 1 =>
    if hi : i < s then
      blockSmooInner P α_t (σ_t ⟨i, hi⟩) (π_t ⟨i, hi⟩) g (ξ_t ⟨i, hi⟩)
        (blockSmooBlock P α_t σ_t π_t g ξ_t x i) p
    else
      blockSmooBlock P α_t σ_t π_t g ξ_t x i

/-- Outer iteration loop (`t = 0, 1, ...`) producing `x^{t,0,0}` (Algorithm 1 lines 2–11). -/
noncomputable def blockSmooOuter (P : BlockPartition n s) (x₀ : EuclideanSpace ℝ (Fin n))
    (α : ℕ → ℝ) (σ_perm : ℕ → Equiv.Perm (Fin s)) (π : ℕ → Fin s → Fin p → Fin q)
    (g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (ξ : ℕ → Fin s → Fin p → Ξ) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x₀
  | t + 1 =>
    blockSmooBlock P (α t) (σ_perm t) (π t) g (ξ t)
      (blockSmooOuter P x₀ α σ_perm π g ξ t) s

/-- Full three-index iterate `x^{t,i,j}` of Algorithm 1. For `i < s`,
`blockSmooIterate ... t i j` is the `j`-th inner iterate inside the `i`-th block pass of outer
iteration `t`; for `i = s` (and `j = 0`), it equals `x^{t,s,0} = x^{t+1,0,0}`. -/
noncomputable def blockSmooIterate (P : BlockPartition n s) (x₀ : EuclideanSpace ℝ (Fin n))
    (α : ℕ → ℝ) (σ_perm : ℕ → Equiv.Perm (Fin s)) (π : ℕ → Fin s → Fin p → Fin q)
    (g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (ξ : ℕ → Fin s → Fin p → Ξ) (t i j : ℕ) : EuclideanSpace ℝ (Fin n) :=
  if hi : i < s then
    blockSmooInner P (α t) (σ_perm t ⟨i, hi⟩) (π t ⟨i, hi⟩) g (ξ t ⟨i, hi⟩)
      (blockSmooBlock P (α t) (σ_perm t) (π t) g (ξ t)
        (blockSmooOuter P x₀ α σ_perm π g ξ t) i) j
  else
    blockSmooBlock P (α t) (σ_perm t) (π t) g (ξ t)
      (blockSmooOuter P x₀ α σ_perm π g ξ t) i

/-- Initial iterate `x^{0,0,0} = x₀`. -/
@[simp, grind =]
theorem blockSmooIterate_zero_zero_zero (P : BlockPartition n s) (x₀ : EuclideanSpace ℝ (Fin n))
    (α : ℕ → ℝ) (σ_perm : ℕ → Equiv.Perm (Fin s)) (π : ℕ → Fin s → Fin p → Fin q)
    (g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (ξ : ℕ → Fin s → Fin p → Ξ) :
    blockSmooIterate P x₀ α σ_perm π g ξ 0 0 0 = x₀ := by
  unfold blockSmooIterate
  split_ifs <;> simp [blockSmooInner, blockSmooBlock, blockSmooOuter]

/-- At the start of block loop `i` (`j = 0`), `blockSmooIterate ... t i 0` equals the `i`-th
block-loop state `blockSmooBlock ... i`. -/
theorem blockSmooIterate_inner_zero (P : BlockPartition n s) (x₀ : EuclideanSpace ℝ (Fin n))
    (α : ℕ → ℝ) (σ_perm : ℕ → Equiv.Perm (Fin s)) (π : ℕ → Fin s → Fin p → Fin q)
    (g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (ξ : ℕ → Fin s → Fin p → Ξ) (t i : ℕ) :
    blockSmooIterate P x₀ α σ_perm π g ξ t i 0 =
      blockSmooBlock P (α t) (σ_perm t) (π t) g (ξ t)
        (blockSmooOuter P x₀ α σ_perm π g ξ t) i := by
  unfold blockSmooIterate
  split_ifs <;> simp [blockSmooInner]

/-- At `i = 0, j = 0`, `blockSmooIterate ... t 0 0 = blockSmooOuter ... t`. -/
theorem blockSmooIterate_zero_zero (P : BlockPartition n s) (x₀ : EuclideanSpace ℝ (Fin n))
    (α : ℕ → ℝ) (σ_perm : ℕ → Equiv.Perm (Fin s)) (π : ℕ → Fin s → Fin p → Fin q)
    (g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (ξ : ℕ → Fin s → Fin p → Ξ) (t : ℕ) :
    blockSmooIterate P x₀ α σ_perm π g ξ t 0 0 =
      blockSmooOuter P x₀ α σ_perm π g ξ t := by
  rw [blockSmooIterate_inner_zero]
  simp [blockSmooBlock]

/-- Inner loop transition: for `i < s` and `j < p`,
`x^{t,i,j+1} = x^{t,i,j} - α_t U_{σ_t(i)} (U_{σ_t(i)}† g_{π_{t,i}(j)}(x^{t,i,j}, ξ^{t,i,j}))`. -/
theorem blockSmooIterate_succ_inner (P : BlockPartition n s) (x₀ : EuclideanSpace ℝ (Fin n))
    (α : ℕ → ℝ) (σ_perm : ℕ → Equiv.Perm (Fin s)) (π : ℕ → Fin s → Fin p → Fin q)
    (g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (ξ : ℕ → Fin s → Fin p → Ξ) (t : ℕ) {i j : ℕ} (hi : i < s) (hj : j < p) :
    blockSmooIterate P x₀ α σ_perm π g ξ t i (j + 1) =
      blockSmooStep P (α t) (σ_perm t ⟨i, hi⟩) (π t ⟨i, hi⟩ ⟨j, hj⟩) g (ξ t ⟨i, hi⟩ ⟨j, hj⟩)
        (blockSmooIterate P x₀ α σ_perm π g ξ t i j) := by
  simp [blockSmooIterate, hi, blockSmooInner, hj]

/-- Block transition (Algorithm 1 line 10): `x^{t,i+1,0} = x^{t,i,p}` for `i < s`. -/
theorem blockSmooIterate_succ_block (P : BlockPartition n s) (x₀ : EuclideanSpace ℝ (Fin n))
    (α : ℕ → ℝ) (σ_perm : ℕ → Equiv.Perm (Fin s)) (π : ℕ → Fin s → Fin p → Fin q)
    (g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (ξ : ℕ → Fin s → Fin p → Ξ) (t : ℕ) {i : ℕ} (hi : i < s) :
    blockSmooIterate P x₀ α σ_perm π g ξ t (i + 1) 0 =
      blockSmooIterate P x₀ α σ_perm π g ξ t i p := by
  rw [blockSmooIterate_inner_zero]
  simp [blockSmooBlock, hi, blockSmooIterate]

/-- Outer transition (Algorithm 1 line 11): `x^{t+1,0,0} = x^{t,s,0}`. -/
theorem blockSmooIterate_succ_outer (P : BlockPartition n s) (x₀ : EuclideanSpace ℝ (Fin n))
    (α : ℕ → ℝ) (σ_perm : ℕ → Equiv.Perm (Fin s)) (π : ℕ → Fin s → Fin p → Fin q)
    (g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (ξ : ℕ → Fin s → Fin p → Ξ) (t : ℕ) :
    blockSmooIterate P x₀ α σ_perm π g ξ (t + 1) 0 0 =
      blockSmooIterate P x₀ α σ_perm π g ξ t s 0 := by
  rw [blockSmooIterate_zero_zero, blockSmooIterate_inner_zero]
  simp [blockSmooOuter]

/-- End-of-cycle identification `x^{t+1,0,0} = x^{t,s-1,p}` when `0 < s`
(Algorithm 1 line 11). -/
theorem blockSmooIterate_succ_outer_of_pos (P : BlockPartition n s) (x₀ : EuclideanSpace ℝ (Fin n))
    (α : ℕ → ℝ) (σ_perm : ℕ → Equiv.Perm (Fin s)) (π : ℕ → Fin s → Fin p → Fin q)
    (g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (ξ : ℕ → Fin s → Fin p → Ξ) (t : ℕ) (hs : 0 < s) :
    blockSmooIterate P x₀ α σ_perm π g ξ (t + 1) 0 0 =
      blockSmooIterate P x₀ α σ_perm π g ξ t (s - 1) p := by
  have hs_eq : s - 1 + 1 = s := Nat.sub_add_cancel hs
  rw [blockSmooIterate_succ_outer, blockSmooIterate_inner_zero]
  conv_lhs => rhs; rw [← hs_eq]
  simp [blockSmooBlock, Nat.sub_lt hs zero_lt_one, blockSmooIterate]

/-- Active block coordinate evolution along an inner step (Algorithm 1 line 8). -/
theorem blockProj_blockSmooIterate_succ_self (P : BlockPartition n s)
    (x₀ : EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ) (σ_perm : ℕ → Equiv.Perm (Fin s))
    (π : ℕ → Fin s → Fin p → Fin q)
    (g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (ξ : ℕ → Fin s → Fin p → Ξ) (t : ℕ) {i j : ℕ} (hi : i < s) (hj : j < p) :
    P.blockProj (σ_perm t ⟨i, hi⟩) (blockSmooIterate P x₀ α σ_perm π g ξ t i (j + 1)) =
      P.blockProj (σ_perm t ⟨i, hi⟩) (blockSmooIterate P x₀ α σ_perm π g ξ t i j) -
        α t • P.blockProj (σ_perm t ⟨i, hi⟩)
          (g (π t ⟨i, hi⟩ ⟨j, hj⟩) (blockSmooIterate P x₀ α σ_perm π g ξ t i j)
            (ξ t ⟨i, hi⟩ ⟨j, hj⟩)) := by
  rw [blockSmooIterate_succ_inner P x₀ α σ_perm π g ξ t hi hj, blockProj_blockSmooStep_self]

/-- Inactive blocks `b ≠ σ_t(i)` are unchanged during inner step `(t, i, j)`
(Algorithm 1 line 9). -/
theorem blockProj_blockSmooIterate_succ_of_ne (P : BlockPartition n s)
    (x₀ : EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ) (σ_perm : ℕ → Equiv.Perm (Fin s))
    (π : ℕ → Fin s → Fin p → Fin q)
    (g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (ξ : ℕ → Fin s → Fin p → Ξ) (t : ℕ) {i j : ℕ} (hi : i < s) (hj : j < p)
    {b : Fin s} (hne : b ≠ σ_perm t ⟨i, hi⟩) :
    P.blockProj b (blockSmooIterate P x₀ α σ_perm π g ξ t i (j + 1)) =
      P.blockProj b (blockSmooIterate P x₀ α σ_perm π g ξ t i j) := by
  rw [blockSmooIterate_succ_inner P x₀ α σ_perm π g ξ t hi hj,
    blockProj_blockSmooStep_of_ne P (α t) hne]

/-! ### Telescoping identities and special-case reductions -/

/-- Inner-loop telescoping identity
`x^{t,i,j} - x^{t,i,0} = ∑ r ∈ Finset.range j, (x^{t,i,r+1} - x^{t,i,r})`
used in Appendix B and Appendix C. -/
theorem blockSmooIterate_inner_sub_zero (P : BlockPartition n s) (x₀ : EuclideanSpace ℝ (Fin n))
    (α : ℕ → ℝ) (σ_perm : ℕ → Equiv.Perm (Fin s)) (π : ℕ → Fin s → Fin p → Fin q)
    (g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (ξ : ℕ → Fin s → Fin p → Ξ) (t i j : ℕ) :
    blockSmooIterate P x₀ α σ_perm π g ξ t i j -
      blockSmooIterate P x₀ α σ_perm π g ξ t i 0 =
      ∑ r ∈ Finset.range j,
        (blockSmooIterate P x₀ α σ_perm π g ξ t i (r + 1) -
          blockSmooIterate P x₀ α σ_perm π g ξ t i r) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, ← ih]
    abel

/-- Block-loop telescoping identity
`x^{t,i,0} - x^{t,0,0} = ∑ k ∈ Finset.range i, ∑ r ∈ Finset.range p, (x^{t,k,r+1} - x^{t,k,r})`
for `i ≤ s` (used in Appendix B and Appendix C). -/
theorem blockSmooIterate_block_sub_zero (P : BlockPartition n s) (x₀ : EuclideanSpace ℝ (Fin n))
    (α : ℕ → ℝ) (σ_perm : ℕ → Equiv.Perm (Fin s)) (π : ℕ → Fin s → Fin p → Fin q)
    (g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (ξ : ℕ → Fin s → Fin p → Ξ) (t : ℕ) {i : ℕ} (hi : i ≤ s) :
    blockSmooIterate P x₀ α σ_perm π g ξ t i 0 -
      blockSmooIterate P x₀ α σ_perm π g ξ t 0 0 =
      ∑ k ∈ Finset.range i, ∑ r ∈ Finset.range p,
        (blockSmooIterate P x₀ α σ_perm π g ξ t k (r + 1) -
          blockSmooIterate P x₀ α σ_perm π g ξ t k r) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hi_lt : i < s := Nat.lt_of_succ_le hi
    rw [Finset.sum_range_succ, ← ih hi_lt.le,
      blockSmooIterate_succ_block P x₀ α σ_perm π g ξ t hi_lt,
      ← blockSmooIterate_inner_sub_zero]
    abel

/-- Single-objective (`q = 1`) reduction to stochastic block coordinate descent (BCD): every
inner step updates block `σ_t(i)` using the single stochastic gradient `g 0` (Section 2). -/
theorem blockSmooIterate_bcd_reduction (P : BlockPartition n s) (x₀ : EuclideanSpace ℝ (Fin n))
    (α : ℕ → ℝ) (σ_perm : ℕ → Equiv.Perm (Fin s)) (π : ℕ → Fin s → Fin p → Fin 1)
    (g : Fin 1 → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (ξ : ℕ → Fin s → Fin p → Ξ) (t : ℕ) {i j : ℕ} (hi : i < s) (hj : j < p) :
    blockSmooIterate P x₀ α σ_perm π g ξ t i (j + 1) =
      blockSmooStep P (α t) (σ_perm t ⟨i, hi⟩) 0 g (ξ t ⟨i, hi⟩ ⟨j, hj⟩)
        (blockSmooIterate P x₀ α σ_perm π g ξ t i j) := by
  rw [blockSmooIterate_succ_inner P x₀ α σ_perm π g ξ t hi hj]
  congr 1
  exact Subsingleton.elim _ _

/-- Single-block (`s = 1`, `BlockPartition.single n`) reduction to stochastic alternating
function minimization: each inner step updates the full decision vector along `g_{π_{t,0}(j)}`
(Section 2). -/
theorem blockSmooIterate_alt_func_reduction (n : ℕ) (x₀ : EuclideanSpace ℝ (Fin n))
    (α : ℕ → ℝ) (σ_perm : ℕ → Equiv.Perm (Fin 1)) (π : ℕ → Fin 1 → Fin p → Fin q)
    (g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (ξ : ℕ → Fin 1 → Fin p → Ξ) (t : ℕ) {j : ℕ} (hj : j < p) :
    blockSmooIterate (BlockPartition.single n) x₀ α σ_perm π g ξ t 0 (j + 1) =
      blockSmooIterate (BlockPartition.single n) x₀ α σ_perm π g ξ t 0 j -
        α t • g (π t 0 ⟨j, hj⟩)
          (blockSmooIterate (BlockPartition.single n) x₀ α σ_perm π g ξ t 0 j)
          (ξ t 0 ⟨j, hj⟩) := by
  rw [blockSmooIterate_succ_inner _ _ _ _ _ _ _ t Nat.zero_lt_one hj, blockSmooStep_def]
  have hσ : σ_perm t ⟨0, Nat.zero_lt_one⟩ = 0 := Subsingleton.elim _ _
  have hπ : π t ⟨0, Nat.zero_lt_one⟩ ⟨j, hj⟩ = π t 0 ⟨j, hj⟩ := rfl
  have hξ : ξ t ⟨0, Nat.zero_lt_one⟩ ⟨j, hj⟩ = ξ t 0 ⟨j, hj⟩ := rfl
  rw [hσ, hπ, hξ]
  congr 2
  simpa [Fin.sum_univ_one] using (BlockPartition.single n).sum_blockEmbed_blockProj _

/-- Single-objective (`q = 1`), single-block (`s = 1`, `BlockPartition.single n`), single-step
(`p = 1`) specialization reduces `blockSmooIterate` to classical stochastic gradient descent
`x^{t+1,0,0} = x^{t,0,0} - α_t g_0(x^{t,0,0}, ξ^{t,0,0})` (Section 2, line 346). -/
theorem blockSmooIterate_sgd_reduction (n : ℕ) (x₀ : EuclideanSpace ℝ (Fin n))
    (α : ℕ → ℝ) (σ_perm : ℕ → Equiv.Perm (Fin 1)) (π : ℕ → Fin 1 → Fin 1 → Fin 1)
    (g : Fin 1 → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (ξ : ℕ → Fin 1 → Fin 1 → Ξ) (t : ℕ) :
    blockSmooIterate (BlockPartition.single n) x₀ α σ_perm π g ξ (t + 1) 0 0 =
      blockSmooIterate (BlockPartition.single n) x₀ α σ_perm π g ξ t 0 0 -
        α t • g 0 (blockSmooIterate (BlockPartition.single n) x₀ α σ_perm π g ξ t 0 0)
          (ξ t 0 0) := by
  rw [blockSmooIterate_succ_outer,
    blockSmooIterate_succ_block _ _ _ _ _ _ _ t Nat.zero_lt_one,
    blockSmooIterate_alt_func_reduction n x₀ α σ_perm π g ξ t Nat.zero_lt_one]
  have hπ : π t 0 ⟨0, Nat.zero_lt_one⟩ = 0 := Subsingleton.elim _ _
  have hξ : ξ t 0 ⟨0, Nat.zero_lt_one⟩ = ξ t 0 0 := rfl
  rw [hπ, hξ]

end AlgorithmDef

/-! ### Lexicographic filtration measurability and independence-Fubini expectation -/

section FiltrationAndCondExp

/-- Lexicographic step index `(t * s + i) * p + j` indexing the filtration
`ℱ_{t,i,j} = σ(x^{0,0,0}, ξ^{0,0,0}, ..., ξ^{t,i,j-1})` (`Appendix A`, line 751). -/
def lexStepIndex (s p t i j : ℕ) : ℕ :=
  (t * s + i) * p + j

/-- Definitional formula for `lexStepIndex`. -/
theorem lexStepIndex_def (s p t i j : ℕ) :
    lexStepIndex s p t i j = (t * s + i) * p + j := rfl

@[simp, grind =]
theorem lexStepIndex_zero_zero_zero (s p : ℕ) : lexStepIndex s p 0 0 0 = 0 := by
  rw [lexStepIndex_def]
  ring

@[simp, grind =]
theorem lexStepIndex_succ_inner (s p t i j : ℕ) :
    lexStepIndex s p t i (j + 1) = lexStepIndex s p t i j + 1 := by
  rw [lexStepIndex_def, lexStepIndex_def]
  ring

@[simp, grind =]
theorem lexStepIndex_succ_block (s p t i : ℕ) :
    lexStepIndex s p t (i + 1) 0 = lexStepIndex s p t i p := by
  rw [lexStepIndex_def, lexStepIndex_def]
  ring

@[simp, grind =]
theorem lexStepIndex_succ_outer (s p t : ℕ) :
    lexStepIndex s p (t + 1) 0 0 = lexStepIndex s p t s 0 := by
  rw [lexStepIndex_def, lexStepIndex_def]
  ring

/-- Monotonicity of `lexStepIndex` in `t`: for `t ≤ T`,
`lexStepIndex s p t 0 0 ≤ lexStepIndex s p T 0 0`. -/
theorem lexStepIndex_le_of_le (s p : ℕ) {t T : ℕ} (ht : t ≤ T) :
    lexStepIndex s p t 0 0 ≤ lexStepIndex s p T 0 0 := by
  rw [lexStepIndex_def, lexStepIndex_def]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right p (Nat.add_le_add_right
    (Nat.mul_le_mul_right s ht) 0)) 0

private lemma continuous_blockEmbed {n s : ℕ} (P : BlockPartition n s) (b : Fin s) :
    Continuous (P.blockEmbed b) :=
  (P.blockEmbed b).continuous

private lemma continuous_blockProj {n s : ℕ} (P : BlockPartition n s) (b : Fin s) :
    Continuous (P.blockProj b) :=
  (P.blockProj b).continuous

/-- Every Block-SMOO iterate `x^{t,i,j}` (for `i < s, j ≤ p`, or `i = s, j = 0`) is strongly
measurable with respect to `ℱ (lexStepIndex s p t i j)` whenever `x₀` is `ℱ 0`-measurable, each
`ξ t i j` is `ℱ (lexStepIndex s p t i j + 1)`-measurable, and each `g k` is jointly measurable
(`Appendix A`, line 751). -/
theorem stronglyMeasurable_blockSmooIterate {n s q p : ℕ} {Ξ Ω : Type*}
    [MeasurableSpace Ξ] {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    (P : BlockPartition n s) {x₀ : Ω → EuclideanSpace ℝ (Fin n)}
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (α : ℕ → ℝ) (σ_perm : ℕ → Equiv.Perm (Fin s))
    (π : ℕ → Fin s → Fin p → Fin q)
    {g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    (hg_meas : ∀ k : Fin q, Measurable (Function.uncurry (g k)))
    {ξ : ℕ → Fin s → Fin p → Ω → Ξ}
    (hξ_meas : ∀ (t : ℕ) (i : Fin s) (j : Fin p),
      Measurable[ℱ (lexStepIndex s p t i.1 j.1 + 1)] (ξ t i j)) :
    ∀ (t i j : ℕ), (i < s ∧ j ≤ p) ∨ (i = s ∧ j = 0) →
      StronglyMeasurable[ℱ (lexStepIndex s p t i j)]
        (fun ω ↦ blockSmooIterate P (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j) := by
  have hstep_meas : ∀ (t : ℕ) (i : Fin s) (j : Fin p)
      (X : Ω → EuclideanSpace ℝ (Fin n)),
      StronglyMeasurable[ℱ (lexStepIndex s p t i.1 j.1)] X →
      StronglyMeasurable[ℱ (lexStepIndex s p t i.1 j.1 + 1)]
        (fun ω ↦ blockSmooStep P (α t) (σ_perm t i) (π t i j) g (ξ t i j ω) (X ω)) := by
    intro t i j X hX
    have hX1 : Measurable[ℱ (lexStepIndex s p t i.1 j.1 + 1)] X :=
      hX.measurable.mono (ℱ.mono (Nat.le_succ _)) le_rfl
    have hpair : Measurable[ℱ (lexStepIndex s p t i.1 j.1 + 1)]
        (fun ω ↦ (X ω, ξ t i j ω)) :=
      hX1.prodMk (hξ_meas t i j)
    have hg_comp : Measurable[ℱ (lexStepIndex s p t i.1 j.1 + 1)]
        (fun ω ↦ g (π t i j) (X ω) (ξ t i j ω)) :=
      (hg_meas (π t i j)).comp hpair
    have hproj : Measurable[ℱ (lexStepIndex s p t i.1 j.1 + 1)]
        (fun ω ↦ P.blockEmbed (σ_perm t i) (P.blockProj (σ_perm t i)
          (g (π t i j) (X ω) (ξ t i j ω)))) :=
      ((continuous_blockEmbed P (σ_perm t i)).comp
        (continuous_blockProj P (σ_perm t i))).measurable.comp hg_comp
    have hsub : Measurable[ℱ (lexStepIndex s p t i.1 j.1 + 1)]
        (fun ω ↦ X ω - α t • P.blockEmbed (σ_perm t i) (P.blockProj (σ_perm t i)
          (g (π t i j) (X ω) (ξ t i j ω)))) :=
      hX1.sub (hproj.const_smul (α t))
    exact hsub.stronglyMeasurable
  have hinner : ∀ (t : ℕ) (i : Fin s) (j : ℕ), j ≤ p →
      ∀ (X : Ω → EuclideanSpace ℝ (Fin n)),
      StronglyMeasurable[ℱ (lexStepIndex s p t i.1 0)] X →
      StronglyMeasurable[ℱ (lexStepIndex s p t i.1 j)]
        (fun ω ↦ blockSmooInner P (α t) (σ_perm t i) (π t i) g (fun r ↦ ξ t i r ω) (X ω) j) := by
    intro t i j hj X hX
    induction j with
    | zero => simpa [blockSmooInner] using hX
    | succ j ih =>
      have hj_lt : j < p := Nat.lt_of_succ_le hj
      have hprev := ih hj_lt.le
      simp only [blockSmooInner, hj_lt, dite_true]
      rw [lexStepIndex_succ_inner]
      exact hstep_meas t i ⟨j, hj_lt⟩ _ hprev
  have hblock : ∀ (t i : ℕ), i ≤ s →
      ∀ (X : Ω → EuclideanSpace ℝ (Fin n)),
      StronglyMeasurable[ℱ (lexStepIndex s p t 0 0)] X →
      StronglyMeasurable[ℱ (lexStepIndex s p t i 0)]
        (fun ω ↦ blockSmooBlock P (α t) (σ_perm t) (π t) g (fun a b ↦ ξ t a b ω) (X ω) i) := by
    intro t i hi X hX
    induction i with
    | zero => simpa [blockSmooBlock] using hX
    | succ i ih =>
      have hi_lt : i < s := Nat.lt_of_succ_le hi
      have hprev := ih hi_lt.le
      simp only [blockSmooBlock, hi_lt, dite_true]
      rw [lexStepIndex_succ_block]
      exact hinner t ⟨i, hi_lt⟩ p le_rfl _ hprev
  have houter : ∀ t : ℕ,
      StronglyMeasurable[ℱ (lexStepIndex s p t 0 0)]
        (fun ω ↦ blockSmooOuter P (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t) := by
    intro t
    induction t with
    | zero =>
      rw [lexStepIndex_zero_zero_zero]
      simpa [blockSmooOuter] using hx₀
    | succ t ih =>
      simp only [blockSmooOuter]
      rw [lexStepIndex_succ_outer]
      exact hblock t s le_rfl _ ih
  intro t i j hvalid
  rcases hvalid with ⟨hi, hj⟩ | ⟨hi_eq, hj_eq⟩
  · simp only [blockSmooIterate, hi, dite_true]
    exact hinner t ⟨i, hi⟩ j hj _ (hblock t i hi.le _ (houter t))
  · rw [hi_eq, hj_eq]
    simp only [blockSmooIterate, lt_irrefl, dite_false]
    exact hblock t s le_rfl _ (houter t)

/-- Independence-Fubini total expectation identity: if `X : Ω → E` and `Y : Ω → Ξ` are independent
(`IndepFun X Y P`) with `Measurable X` and `Measurable Y`, and `φ : E → Ξ → F` is jointly
strongly measurable with `Integrable (fun ω ↦ φ (X ω) (Y ω)) P`, then
`∫ ω, φ (X ω) (Y ω) ∂P = ∫ ω, (∫ ω', φ (X ω) (Y ω') ∂P) ∂P`. -/
theorem integral_comp_of_indepFun {Ω E Ξ F : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace E] [MeasurableSpace Ξ] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → E} {Y : Ω → Ξ}
    (hX : Measurable X) (hY : Measurable Y) (hindep : IndepFun X Y P)
    {φ : E → Ξ → F} (hφ : StronglyMeasurable (Function.uncurry φ))
    (hint : Integrable (fun ω ↦ φ (X ω) (Y ω)) P) :
    ∫ ω, φ (X ω) (Y ω) ∂P = ∫ ω, (∫ ω', φ (X ω) (Y ω') ∂P) ∂P := by
  have hprod_meas : Measurable (fun ω ↦ (X ω, Y ω)) := hX.prodMk hY
  have hlaw : P.map (fun ω ↦ (X ω, Y ω)) = (P.map X).prod (P.map Y) :=
    (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).mp hindep
  have hint_map : Integrable (Function.uncurry φ) (P.map (fun ω ↦ (X ω, Y ω))) :=
    (integrable_map_measure hφ.aestronglyMeasurable hprod_meas.aemeasurable).mpr hint
  have hint_prod : Integrable (Function.uncurry φ) ((P.map X).prod (P.map Y)) := by
    rwa [← hlaw]
  have h1 : ∫ ω, φ (X ω) (Y ω) ∂P = ∫ z, Function.uncurry φ z ∂((P.map X).prod (P.map Y)) := by
    rw [← hlaw, integral_map hprod_meas.aemeasurable hφ.aestronglyMeasurable]
    rfl
  rw [h1, integral_prod _ hint_prod]
  have hinner_eq : ∀ x : E,
      (∫ y : Ξ, Function.uncurry φ (x, y) ∂(P.map Y)) = ∫ ω', φ x (Y ω') ∂P := by
    intro x
    have hφx : AEStronglyMeasurable (fun y : Ξ ↦ Function.uncurry φ (x, y)) (P.map Y) :=
      (hφ.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    rw [integral_map hY.aemeasurable hφx]
    rfl
  simp_rw [hinner_eq]
  have houter_meas : StronglyMeasurable (fun x : E ↦ ∫ ω', φ x (Y ω') ∂P) := by
    have hcomp : StronglyMeasurable (fun p : E × Ω ↦ φ p.1 (Y p.2)) :=
      hφ.comp_measurable (measurable_fst.prodMk (hY.comp measurable_snd))
    exact hcomp.integral_prod_right'
  rw [← integral_map hX.aemeasurable houter_meas.aestronglyMeasurable]

/-- Tonelli integrability for nonnegative functions of independent variables: if `X` and `Y`
are independent, `φ x y ≥ 0` is jointly strongly measurable, and `∫ ω, φ x (Y ω) ∂P ≤ C`
uniformly for all `x`, then `fun ω ↦ φ (X ω) (Y ω)` is `Integrable` and its integral is `≤ C`. -/
theorem integrable_comp_of_indepFun_nonneg {Ω E Ξ : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace E] [MeasurableSpace Ξ] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → E} {Y : Ω → Ξ} (hX : Measurable X) (hY : Measurable Y)
    (hindep : IndepFun X Y P) {φ : E → Ξ → ℝ}
    (hφ : StronglyMeasurable (Function.uncurry φ))
    (hφ_nn : ∀ x y, 0 ≤ φ x y)
    (hφ_int : ∀ x : E, Integrable (fun ω ↦ φ x (Y ω)) P)
    {C : ℝ} (hφ_le : ∀ x : E, (∫ ω, φ x (Y ω) ∂P) ≤ C) :
    Integrable (fun ω ↦ φ (X ω) (Y ω)) P ∧ (∫ ω, φ (X ω) (Y ω) ∂P) ≤ C := by
  have hprod_meas : Measurable (fun ω ↦ (X ω, Y ω)) := hX.prodMk hY
  have hlaw : P.map (fun ω ↦ (X ω, Y ω)) = (P.map X).prod (P.map Y) :=
    (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).mp hindep
  have hg_meas : Measurable (fun z : E × Ξ ↦ ENNReal.ofReal (Function.uncurry φ z)) :=
    hφ.measurable.ennreal_ofReal
  have hlin_eq :
      (∫⁻ ω, ‖φ (X ω) (Y ω)‖ₑ ∂P) =
        ∫⁻ x : E, (∫⁻ y : Ξ, ENNReal.ofReal (φ x y) ∂(P.map Y)) ∂(P.map X) := by
    have h1 : (fun ω ↦ ‖φ (X ω) (Y ω)‖ₑ) =
        fun ω ↦ ENNReal.ofReal (Function.uncurry φ (X ω, Y ω)) := by
      ext ω
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hφ_nn _ _)]
      rfl
    rw [h1, ← lintegral_map hg_meas hprod_meas, hlaw, lintegral_prod _ hg_meas.aemeasurable]
    rfl
  have hinner_le : ∀ x : E,
      (∫⁻ y : Ξ, ENNReal.ofReal (φ x y) ∂(P.map Y)) ≤ ENNReal.ofReal C := by
    intro x
    have hmx : Measurable (fun y : Ξ ↦ ENNReal.ofReal (φ x y)) :=
      (hφ.measurable.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
    rw [lintegral_map hmx hY]
    have hof : ENNReal.ofReal (∫ ω, φ x (Y ω) ∂P) = ∫⁻ ω, ENNReal.ofReal (φ x (Y ω)) ∂P :=
      ofReal_integral_eq_lintegral_ofReal (hφ_int x)
        (Filter.Eventually.of_forall fun ω ↦ hφ_nn x (Y ω))
    change (∫⁻ ω, ENNReal.ofReal (φ x (Y ω)) ∂P) ≤ ENNReal.ofReal C
    rw [← hof]
    exact ENNReal.ofReal_le_ofReal (hφ_le x)
  have hlin_le : (∫⁻ ω, ‖φ (X ω) (Y ω)‖ₑ ∂P) ≤ ENNReal.ofReal C := by
    rw [hlin_eq]
    calc ∫⁻ x : E, (∫⁻ y : Ξ, ENNReal.ofReal (φ x y) ∂(P.map Y)) ∂(P.map X)
        ≤ ∫⁻ _x : E, ENNReal.ofReal C ∂(P.map X) := lintegral_mono hinner_le
      _ = ENNReal.ofReal C := by
        rw [lintegral_const, Measure.map_apply hX MeasurableSet.univ, Set.preimage_univ,
          measure_univ, mul_one]
  have hint : Integrable (fun ω ↦ φ (X ω) (Y ω)) P :=
    ⟨(hφ.comp_measurable hprod_meas).aestronglyMeasurable,
      lt_of_le_of_lt hlin_le ENNReal.ofReal_lt_top⟩
  refine ⟨hint, ?_⟩
  have hof : ENNReal.ofReal (∫ ω, φ (X ω) (Y ω) ∂P) =
      ∫⁻ ω, ENNReal.ofReal (φ (X ω) (Y ω)) ∂P :=
    ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun ω ↦ hφ_nn _ _)
  have hlin_eq' : (∫⁻ ω, ENNReal.ofReal (φ (X ω) (Y ω)) ∂P) = ∫⁻ ω, ‖φ (X ω) (Y ω)‖ₑ ∂P := by
    refine lintegral_congr fun ω ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hφ_nn _ _)]
  obtain ⟨ω₀, _⟩ := MeasureTheory.nonempty_of_measure_ne_zero (by simp : P Set.univ ≠ 0)
  have hC_nn : 0 ≤ C :=
    (integral_nonneg fun ω ↦ hφ_nn (X ω₀) (Y ω)).trans (hφ_le (X ω₀))
  rw [← ENNReal.ofReal_le_ofReal_iff hC_nn, hof, hlin_eq']
  exact hlin_le

/-- Tonelli integrability for nonnegative functions of a measurable `X` and
an `m`-independent `Y`. -/
theorem integrable_comp_of_indep_nonneg {Ω E Ξ : Type*} {m mΩ : MeasurableSpace Ω}
    [MeasurableSpace E] [MeasurableSpace Ξ] {P : Measure Ω} [IsProbabilityMeasure P]
    (hm : m ≤ mΩ) {X : Ω → E} (hX : Measurable[m] X) {Y : Ω → Ξ} (hY : Measurable Y)
    (hindep : Indep (MeasurableSpace.comap Y inferInstance) m P) {φ : E → Ξ → ℝ}
    (hφ : StronglyMeasurable (Function.uncurry φ))
    (hφ_nn : ∀ x y, 0 ≤ φ x y)
    (hφ_int : ∀ x : E, Integrable (fun ω ↦ φ x (Y ω)) P)
    {C : ℝ} (hφ_le : ∀ x : E, (∫ ω, φ x (Y ω) ∂P) ≤ C) :
    Integrable (fun ω ↦ φ (X ω) (Y ω)) P ∧ (∫ ω, φ (X ω) (Y ω) ∂P) ≤ C := by
  have hX_mΩ : Measurable X := hX.mono hm le_rfl
  have hindep_XY : IndepFun X Y P := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_left hindep.symm hX.comap_le
  exact integrable_comp_of_indepFun_nonneg hX_mΩ hY hindep_XY hφ hφ_nn hφ_int hφ_le

/-- Independence-Fubini conditional expectation identity: if `hm : m ≤ mΩ`, `X : Ω → E` is
`m`-measurable, `Y : Ω → Ξ` is measurable and independent of `m`, and `φ : E → Ξ → F` is jointly
strongly measurable with `Integrable (fun ω ↦ φ (X ω) (Y ω)) P`, then
`P[fun ω ↦ φ (X ω) (Y ω) | m] =ᵐ[P] fun ω ↦ ∫ ω', φ (X ω) (Y ω') ∂P`. -/
theorem condExp_comp_ae_eq_of_indep {Ω E Ξ F : Type*} {m mΩ : MeasurableSpace Ω}
    [MeasurableSpace E] [MeasurableSpace Ξ] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ mΩ)
    {X : Ω → E} (hX : Measurable[m] X) {Y : Ω → Ξ} (hY : Measurable Y)
    (hindep : Indep (MeasurableSpace.comap Y inferInstance) m P)
    {φ : E → Ξ → F} (hφ : StronglyMeasurable (Function.uncurry φ))
    (hint : Integrable (fun ω ↦ φ (X ω) (Y ω)) P) :
    P[fun ω ↦ φ (X ω) (Y ω) | m] =ᵐ[P] fun ω ↦ ∫ ω', φ (X ω) (Y ω') ∂P := by
  have hX_mΩ : Measurable X := hX.mono hm le_rfl
  have hindep_XY : IndepFun X Y P := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_left hindep.symm hX.comap_le
  have houter_sm : StronglyMeasurable (fun x : E ↦ ∫ ω', φ x (Y ω') ∂P) := by
    have hcomp : StronglyMeasurable (fun p : E × Ω ↦ φ p.1 (Y p.2)) :=
      hφ.comp_measurable (measurable_fst.prodMk (hY.comp measurable_snd))
    exact hcomp.integral_prod_right'
  have hrhs_sm : StronglyMeasurable[m] (fun ω ↦ ∫ ω', φ (X ω) (Y ω') ∂P) :=
    houter_sm.comp_measurable hX
  have hrhs_int : Integrable (fun ω ↦ ∫ ω', φ (X ω) (Y ω') ∂P) P := by
    have hprod_meas : Measurable (fun ω ↦ (X ω, Y ω)) := hX_mΩ.prodMk hY
    have hlaw : P.map (fun ω ↦ (X ω, Y ω)) = (P.map X).prod (P.map Y) :=
      (indepFun_iff_map_prod_eq_prod_map_map hX_mΩ.aemeasurable hY.aemeasurable).mp hindep_XY
    have hint_map : Integrable (Function.uncurry φ) (P.map (fun ω ↦ (X ω, Y ω))) :=
      (integrable_map_measure hφ.aestronglyMeasurable hprod_meas.aemeasurable).mpr hint
    have hint_prod : Integrable (Function.uncurry φ) ((P.map X).prod (P.map Y)) := by
      rwa [← hlaw]
    have hint_left : Integrable (fun x : E ↦ ∫ y : Ξ, Function.uncurry φ (x, y) ∂(P.map Y))
        (P.map X) :=
      hint_prod.integral_prod_left
    have hinner_eq : ∀ x : E,
        (∫ y : Ξ, Function.uncurry φ (x, y) ∂(P.map Y)) = ∫ ω', φ x (Y ω') ∂P := by
      intro x
      have hφx : AEStronglyMeasurable (fun y : Ξ ↦ Function.uncurry φ (x, y)) (P.map Y) :=
        (hφ.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      rw [integral_map hY.aemeasurable hφx]
      rfl
    simp_rw [hinner_eq] at hint_left
    exact (integrable_map_measure houter_sm.aestronglyMeasurable hX_mΩ.aemeasurable).mp hint_left
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hint
    (fun s _ _ ↦ hrhs_int.integrableOn) (fun s hms _ ↦ ?_)
    hrhs_sm.aestronglyMeasurable).symm
  let Z : Ω → ℝ × E := fun ω ↦ (s.indicator (fun _ ↦ (1 : ℝ)) ω, X ω)
  have hZ_m : Measurable[m] Z := (measurable_const.indicator hms).prodMk hX
  have hZ_mΩ : Measurable Z := hZ_m.mono hm le_rfl
  have hindep_ZY : IndepFun Z Y P := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_left hindep.symm hZ_m.comap_le
  let ψ : (ℝ × E) → Ξ → F := fun p y ↦ p.1 • φ p.2 y
  have hψ_sm : StronglyMeasurable (Function.uncurry ψ) := by
    have h1 : StronglyMeasurable (fun q : (ℝ × E) × Ξ ↦ q.1.1) :=
      (measurable_fst.comp measurable_fst).stronglyMeasurable
    have h2 : StronglyMeasurable (fun q : (ℝ × E) × Ξ ↦ φ q.1.2 q.2) :=
      hφ.comp_measurable ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    exact h1.smul h2
  have hψ_eq : (fun ω ↦ ψ (Z ω) (Y ω)) = s.indicator (fun ω ↦ φ (X ω) (Y ω)) := by
    ext ω
    by_cases hω : ω ∈ s <;> simp [ψ, Z, hω]
  have hψ_int : Integrable (fun ω ↦ ψ (Z ω) (Y ω)) P := by
    rw [hψ_eq]
    exact hint.indicator (hm s hms)
  have htot := integral_comp_of_indepFun hZ_mΩ hY hindep_ZY hψ_sm hψ_int
  rw [hψ_eq, integral_indicator (hm s hms)] at htot
  rw [htot, ← integral_indicator (hm s hms)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  by_cases hω : ω ∈ s <;> simp [ψ, Z, hω]

end FiltrationAndCondExp

end Papers.arxiv_2605_12432
