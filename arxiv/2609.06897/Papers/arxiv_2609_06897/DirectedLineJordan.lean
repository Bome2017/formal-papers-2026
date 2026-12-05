module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Prasad Vilas Chanekar, Bala Kameshwar Poolla, and Jorge Cortés, "Gramian-Informed Framework for
Edge Flow Network Analysis Against Nodal Attacks", arXiv:2609.06897,
https://arxiv.org/abs/2609.06897. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2609_06897.Gramians

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuous-Time Directed Line Networks: Stability, Jordan Decomposition, and Gramians

This module formalizes the Section IV-B preliminaries for continuous-time directed line networks
from Prasad Vilas Chanekar, Bala Kameshwar Poolla, and Jorge Cortés, "Gramian-Informed Framework
for Edge Flow Network Analysis Against Nodal Attacks" (`arXiv:2609.06897`): Hurwitz stability of
`directedLineMatrix`, Jordan normal form decomposition, explicit matrix exponentials, finite- and
infinite-horizon exponential-polynomial integral identities, closed-form continuous-time Gramians,
and accumulated transpose exponential action and adjacent-edge difference vectors.

## Main declarations

- Hurwitz stability of `directedLineMatrix`:
  `Papers.arxiv_2609_06897.isHurwitzStable_directedLineMatrix`.
- Jordan normal form decomposition:
  `Papers.arxiv_2609_06897.jordanBlockMatrix`, `Papers.arxiv_2609_06897.jordanSimMatrix`,
  `Papers.arxiv_2609_06897.jordanSimInvMatrix`,
  `Papers.arxiv_2609_06897.directedLineMatrix_mul_jordanSim`,
  `Papers.arxiv_2609_06897.jordanSim_mul_jordanSimInv`,
  `Papers.arxiv_2609_06897.jordanSimInv_mul_jordanSim`,
  `Papers.arxiv_2609_06897.directedLineMatrix_eq_conj_jordan`.
- Explicit matrix exponentials and exponential-polynomial integrals:
  `Papers.arxiv_2609_06897.exp_smul_jordanBlockMatrix`,
  `Papers.arxiv_2609_06897.exp_smul_directedLineMatrix`,
  `Papers.arxiv_2609_06897.intervalIntegral_exp_neg_mul_pow`,
  `Papers.arxiv_2609_06897.integrableOn_Ioi_exp_neg_mul_pow`,
  `Papers.arxiv_2609_06897.integral_Ioi_exp_neg_mul_pow`.
- Closed-form continuous-time Gramians and impulse-train operators:
  `Papers.arxiv_2609_06897.contInfGramian_directedLine_apply`,
  `Papers.arxiv_2609_06897.contGramian_directedLine_apply`,
  `Papers.arxiv_2609_06897.contStepPhi_directedLine_mulVec_single`,
  `Papers.arxiv_2609_06897.contLineMu`,
  `Papers.arxiv_2609_06897.contLineMu_apply`.

## Source correspondence

Compiled source `main.tex` (`arXiv:2609.06897`):
- Section IV-B stability remark (`c < 0`): `isHurwitzStable_directedLineMatrix`.
- `\label{lemma-jordan}`: `jordanBlockMatrix`, `jordanSimMatrix`, `jordanSimInvMatrix`,
  `directedLineMatrix_mul_jordanSim`, `jordanSim_mul_jordanSimInv`, `jordanSimInv_mul_jordanSim`,
  `directedLineMatrix_eq_conj_jordan`.
- `\label{lemma-gramian}`: `exp_smul_jordanBlockMatrix`, `exp_smul_directedLineMatrix`,
  `intervalIntegral_exp_neg_mul_pow`, `integrableOn_Ioi_exp_neg_mul_pow`,
  `integral_Ioi_exp_neg_mul_pow`, `contInfGramian_directedLine_apply`,
  `contGramian_directedLine_apply`.
- `\label{lemma-vqi}`: `contStepPhi_directedLine_mulVec_single`.
- `\label{vqi-diff}`: `contLineMu`, `contLineMu_apply` (note that `main.tex` literally prints
  `\rho_{0,i-1}/\rho_{0,s-1}` under a 0-based shift for `\rho_{1,i}/\rho_{1,s}`, which matches
  `linePathProd w 0 i.val / linePathProd w 0 s.val` in 0-based `Fin n` indexing).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_06897

open Filter MeasureTheory Topology
open scoped Matrix Matrix.Norms.L2Operator

/-! ### Hurwitz stability of the continuous-time directed line matrix -/

/-- The continuous-time directed line matrix `directedLineMatrix n w c` is Hurwitz stable
whenever the uniform self-loop weight satisfies `c < 0`. -/
theorem isHurwitzStable_directedLineMatrix (n : ℕ) (w : ℕ → ℝ) {c : ℝ} (hc : c < 0) :
    (directedLineMatrix n w c).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
  intro z v hv heig
  classical
  have hex : ∃ m : ℕ, ∃ hm : m < n, v ⟨m, hm⟩ ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    exact ⟨i.val, i.isLt, hi⟩
  let m₀ := Nat.find hex
  obtain ⟨hm₀, hvm₀⟩ := Nat.find_spec hex
  let i : Fin n := ⟨m₀, hm₀⟩
  have hj_lt : ∀ j : Fin n, j.val < i.val → v j = 0 := fun j hj ↦ by
    by_contra hne
    exact Nat.find_min hex hj ⟨j.isLt, hne⟩
  have hrow := congrFun heig i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at hrow
  rw [Finset.sum_eq_single i] at hrow
  · rw [directedLineMatrix_apply] at hrow
    simp only [↓reduceIte] at hrow
    have hcz : algebraMap ℝ ℂ c = z := mul_right_cancel₀ hvm₀ hrow
    have hre : z.re = c := by rw [← hcz]; simp
    linarith
  · intro j _ hji
    by_cases hlt : j.val < i.val
    · rw [hj_lt j hlt, mul_zero]
    · have hij : i.val < j.val :=
        lt_of_le_of_ne (not_lt.mp hlt) fun h ↦ hji (Fin.ext h).symm
      rw [directedLineMatrix_apply]
      simp [Fin.ext_iff, show i.val ≠ j.val by omega, show i.val ≠ j.val + 1 by omega]
  · intro hi_mem
    exact absurd (Finset.mem_univ i) hi_mem

/-! ### Jordan normal form decomposition -/

private theorem linePathProd_fin_ne_zero {n : ℕ} {w : ℕ → ℝ} (hw : ∀ r, r + 1 < n → w r ≠ 0)
    (f : Fin n) : linePathProd w 0 f.val ≠ 0 := by
  refine linePathProd_ne_zero w fun r hr ↦ ?_
  simp only [Finset.mem_Ico] at hr
  exact hw r (by omega)

/-- Upper-triangular Jordan block of size `n` with eigenvalue `c` on the diagonal and `1` on the
superdiagonal. -/
def jordanBlockMatrix (n : ℕ) (c : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i = j then c else if j.val = i.val + 1 then 1 else 0

/-- Definitional unfolding of `jordanBlockMatrix`. -/
theorem jordanBlockMatrix_def (n : ℕ) (c : ℝ) :
    jordanBlockMatrix n c =
      Matrix.of fun i j ↦ if i = j then c else if j.val = i.val + 1 then 1 else 0 := by rfl

@[simp, grind =]
theorem jordanBlockMatrix_apply (n : ℕ) (c : ℝ) (i j : Fin n) :
    jordanBlockMatrix n c i j =
      if i = j then c else if j.val = i.val + 1 then 1 else 0 := by rfl

/-- Anti-diagonal similarity matrix `V` transforming `directedLineMatrix n w c` into
`jordanBlockMatrix n c`, with entry `linePathProd w 0 r.val` when `r.val + s.val + 1 = n` and
`0` elsewhere. -/
def jordanSimMatrix (n : ℕ) (w : ℕ → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r s ↦ if r.val + s.val + 1 = n then linePathProd w 0 r.val else 0

/-- Definitional unfolding of `jordanSimMatrix`. -/
theorem jordanSimMatrix_def (n : ℕ) (w : ℕ → ℝ) :
    jordanSimMatrix n w =
      Matrix.of fun r s ↦ if r.val + s.val + 1 = n then linePathProd w 0 r.val else 0 := by rfl

@[simp, grind =]
theorem jordanSimMatrix_apply (n : ℕ) (w : ℕ → ℝ) (r s : Fin n) :
    jordanSimMatrix n w r s =
      if r.val + s.val + 1 = n then linePathProd w 0 r.val else 0 := by rfl

/-- Inverse anti-diagonal similarity matrix `V⁻¹` for `jordanSimMatrix n w`, with entry
`(linePathProd w 0 s.val)⁻¹` when `r.val + s.val + 1 = n` and `0` elsewhere. -/
noncomputable def jordanSimInvMatrix (n : ℕ) (w : ℕ → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r s ↦ if r.val + s.val + 1 = n then (linePathProd w 0 s.val)⁻¹ else 0

/-- Definitional unfolding of `jordanSimInvMatrix`. -/
theorem jordanSimInvMatrix_def (n : ℕ) (w : ℕ → ℝ) :
    jordanSimInvMatrix n w =
      Matrix.of fun r s ↦ if r.val + s.val + 1 = n then (linePathProd w 0 s.val)⁻¹ else 0 := by
  rfl

@[simp, grind =]
theorem jordanSimInvMatrix_apply (n : ℕ) (w : ℕ → ℝ) (r s : Fin n) :
    jordanSimInvMatrix n w r s =
      if r.val + s.val + 1 = n then (linePathProd w 0 s.val)⁻¹ else 0 := by rfl

/-- The continuous-time directed line adjacency matrix intertwines with its Jordan block via
`jordanSimMatrix`: `A * V = V * J`. -/
theorem directedLineMatrix_mul_jordanSim (n : ℕ) (w : ℕ → ℝ) (c : ℝ) :
    directedLineMatrix n w c * jordanSimMatrix n w =
      jordanSimMatrix n w * jordanBlockMatrix n c := by
  ext r s
  simp only [Matrix.mul_apply, directedLineMatrix_apply, jordanSimMatrix_apply,
    jordanBlockMatrix_apply]
  let mS : Fin n := ⟨n - 1 - s.val, by omega⟩
  let mR : Fin n := ⟨n - 1 - r.val, by omega⟩
  rw [Finset.sum_eq_single mS, Finset.sum_eq_single mR]
  · have hmS : mS.val + s.val + 1 = n := by simp [mS]; omega
    have hmR : r.val + mR.val + 1 = n := by simp [mR]; omega
    simp only [hmS, hmR, ↓reduceIte]
    by_cases h1 : r.val + s.val + 1 = n
    · have hr : r = mS := Fin.ext (by simp [mS]; omega)
      have hs : mR = s := Fin.ext (by simp [mR]; omega)
      simp [hr, hs, mul_comm]
    · have hr : r ≠ mS := fun h ↦ h1 (by have := congrArg Fin.val h; simp [mS] at this; omega)
      have hs : mR ≠ s := fun h ↦ h1 (by have := congrArg Fin.val h; simp [mR] at this; omega)
      simp only [hr, hs, ↓reduceIte]
      by_cases h2 : r.val + s.val = n
      · have hleft : r.val = mS.val + 1 := by simp [mS]; omega
        have hright : s.val = mR.val + 1 := by simp [mR]; omega
        simp only [hleft, hright, ↓reduceIte, mul_one]
        rw [mul_comm, ← linePathProd_succ w (Nat.zero_le mS.val), ← hleft]
      · have hleft : r.val ≠ mS.val + 1 := by simp [mS]; omega
        have hright : s.val ≠ mR.val + 1 := by simp [mR]; omega
        simp [hleft, hright]
  · intro m _ hm
    simp [show r.val + m.val + 1 ≠ n from fun h ↦ hm (Fin.ext (by simp [mR]; omega))]
  · simp
  · intro m _ hm
    simp [show m.val + s.val + 1 ≠ n from fun h ↦ hm (Fin.ext (by simp [mS]; omega))]
  · simp

/-- `jordanSimInvMatrix n w` is a right inverse of `jordanSimMatrix n w` when all edge weights
are nonzero. -/
theorem jordanSim_mul_jordanSimInv {n : ℕ} {w : ℕ → ℝ} (hw : ∀ r, r + 1 < n → w r ≠ 0) :
    jordanSimMatrix n w * jordanSimInvMatrix n w = 1 := by
  ext r s
  simp only [Matrix.mul_apply, jordanSimMatrix_apply, jordanSimInvMatrix_apply, Matrix.one_apply]
  let mR : Fin n := ⟨n - 1 - r.val, by omega⟩
  rw [Finset.sum_eq_single mR]
  · have hmR : r.val + mR.val + 1 = n := by simp [mR]; omega
    simp only [hmR, ↓reduceIte]
    by_cases hrs : r = s
    · subst hrs
      simp only [show mR.val + r.val + 1 = n by omega, ↓reduceIte]
      exact mul_inv_cancel₀ (linePathProd_fin_ne_zero hw r)
    · simp [hrs, show mR.val + s.val + 1 ≠ n from fun h ↦ hrs (Fin.ext (by omega))]
  · intro m _ hm
    simp [show r.val + m.val + 1 ≠ n from fun h ↦ hm (Fin.ext (by simp [mR]; omega))]
  · simp

/-- `jordanSimInvMatrix n w` is a left inverse of `jordanSimMatrix n w` when all edge weights are
nonzero. -/
theorem jordanSimInv_mul_jordanSim {n : ℕ} {w : ℕ → ℝ} (hw : ∀ r, r + 1 < n → w r ≠ 0) :
    jordanSimInvMatrix n w * jordanSimMatrix n w = 1 := by
  ext r s
  simp only [Matrix.mul_apply, jordanSimMatrix_apply, jordanSimInvMatrix_apply, Matrix.one_apply]
  let mR : Fin n := ⟨n - 1 - r.val, by omega⟩
  rw [Finset.sum_eq_single mR]
  · have hmR : r.val + mR.val + 1 = n := by simp [mR]; omega
    simp only [hmR, ↓reduceIte]
    by_cases hrs : r = s
    · subst hrs
      simp only [show mR.val + r.val + 1 = n by omega, ↓reduceIte]
      exact inv_mul_cancel₀ (linePathProd_fin_ne_zero hw mR)
    · simp [hrs, show mR.val + s.val + 1 ≠ n from fun h ↦ hrs (Fin.ext (by omega))]
  · intro m _ hm
    simp [show r.val + m.val + 1 ≠ n from fun h ↦ hm (Fin.ext (by simp [mR]; omega))]
  · simp

/-- Jordan normal form factorization `A = V * J * V⁻¹` for the continuous-time directed line
adjacency matrix when all edge weights are nonzero. -/
theorem directedLineMatrix_eq_conj_jordan {n : ℕ} {w : ℕ → ℝ} (hw : ∀ r, r + 1 < n → w r ≠ 0)
    (c : ℝ) :
    directedLineMatrix n w c =
      jordanSimMatrix n w * jordanBlockMatrix n c * jordanSimInvMatrix n w := by
  calc
    directedLineMatrix n w c
        = directedLineMatrix n w c * (jordanSimMatrix n w * jordanSimInvMatrix n w) := by
          rw [jordanSim_mul_jordanSimInv hw, mul_one]
    _ = (directedLineMatrix n w c * jordanSimMatrix n w) * jordanSimInvMatrix n w := by
          rw [Matrix.mul_assoc]
    _ = jordanSimMatrix n w * jordanBlockMatrix n c * jordanSimInvMatrix n w := by
          rw [directedLineMatrix_mul_jordanSim]

/-! ### Explicit matrix exponentials -/

private def nilpotentShift (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if j.val = i.val + 1 then 1 else 0

private theorem jordanBlockMatrix_eq_smul_one_add_shift (n : ℕ) (c : ℝ) :
    jordanBlockMatrix n c = c • (1 : Matrix (Fin n) (Fin n) ℝ) + nilpotentShift n := by
  ext i j
  simp only [jordanBlockMatrix_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    nilpotentShift, Matrix.of_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

private theorem nilpotentShift_pow_apply (n m : ℕ) (f g : Fin n) :
    (nilpotentShift n ^ m) f g = if g.val = f.val + m then 1 else 0 := by
  induction m generalizing f g with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, add_zero]
    by_cases h : f = g
    · subst h; simp
    · simp [h, show g.val ≠ f.val from fun hv ↦ h (Fin.ext hv.symm)]
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih, nilpotentShift, Matrix.of_apply]
    by_cases hgf : g.val = f.val + (m + 1)
    · let h0 : Fin n := ⟨f.val + m, by omega⟩
      rw [Finset.sum_eq_single h0]
      · simp only [hgf, ↓reduceIte, h0]
        split_ifs <;> first | omega | ring
      · intro b _ hb; simp [show b.val ≠ f.val + m from fun hv ↦ hb (Fin.ext hv)]
      · simp
    · simp only [hgf, ↓reduceIte]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      split_ifs <;> first | omega | ring

private theorem nilpotentShift_pow_eq_zero {n m : ℕ} (hm : n ≤ m) :
    nilpotentShift n ^ m = 0 := by
  ext f g
  rw [nilpotentShift_pow_apply]
  simp [show g.val ≠ f.val + m by omega]

private theorem exp_smul_nilpotentShift_apply (n : ℕ) (t : ℝ) (f g : Fin n) :
    (NormedSpace.exp (t • nilpotentShift n)) f g =
      if f.val ≤ g.val then t ^ (g.val - f.val) / (Nat.factorial (g.val - f.val) : ℝ) else 0 := by
  have hexp :
      NormedSpace.exp (t • nilpotentShift n) =
        ∑ m ∈ Finset.range n, ((Nat.factorial m : ℝ)⁻¹ • (t • nilpotentShift n) ^ m) := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
    refine tsum_eq_sum fun m hm ↦ ?_
    simp only [Finset.mem_range, not_lt] at hm
    rw [smul_pow, nilpotentShift_pow_eq_zero hm, smul_zero, smul_zero]
  rw [hexp, Matrix.sum_apply]
  simp_rw [Matrix.smul_apply, smul_pow, Matrix.smul_apply, nilpotentShift_pow_apply, smul_eq_mul]
  by_cases hfg : f.val ≤ g.val
  · simp only [hfg, ↓reduceIte]
    rw [Finset.sum_eq_single (g.val - f.val)]
    · split_ifs with hadd
      · rw [mul_one, div_eq_inv_mul]
      · omega
    · intro m _ hm; simp [show g.val ≠ f.val + m by omega]
    · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
  · simp only [hfg, ↓reduceIte]
    exact Finset.sum_eq_zero fun m _ ↦ by simp [show g.val ≠ f.val + m by omega]

/-- Explicit entries of the matrix exponential `exp (t • J)` of the `n × n` Jordan block
`jordanBlockMatrix n c`. -/
theorem exp_smul_jordanBlockMatrix (n : ℕ) (c t : ℝ) (f g : Fin n) :
    (NormedSpace.exp (t • jordanBlockMatrix n c)) f g =
      if f.val ≤ g.val then
        Real.exp (c * t) * t ^ (g.val - f.val) / (Nat.factorial (g.val - f.val) : ℝ)
      else 0 := by
  rw [jordanBlockMatrix_eq_smul_one_add_shift, smul_add, smul_smul, mul_comm t c]
  have hcomm : Commute ((c * t) • (1 : Matrix (Fin n) (Fin n) ℝ)) (t • nilpotentShift n) := by
    simp [Commute, SemiconjBy, smul_smul, mul_comm]
  rw [Matrix.exp_add_of_commute _ _ hcomm]
  have hdiag : ((c * t) • (1 : Matrix (Fin n) (Fin n) ℝ)) = Matrix.diagonal (fun _ ↦ c * t) := by
    ext i j; simp [Matrix.diagonal, Matrix.one_apply]
  rw [hdiag, Matrix.exp_diagonal]
  have hexp : NormedSpace.exp (fun _ : Fin n ↦ c * t) = fun _ : Fin n ↦ Real.exp (c * t) := by
    rw [Pi.exp_def]; funext i; rw [Real.exp_eq_exp_ℝ]
  rw [hexp, Matrix.diagonal_mul, exp_smul_nilpotentShift_apply]
  split_ifs with hfg
  · ring
  · simp

/-- Explicit entries of the matrix exponential `exp (t • A)` of the continuous-time directed line
adjacency matrix `directedLineMatrix n w c` when all edge weights are nonzero. -/
theorem exp_smul_directedLineMatrix {n : ℕ} {w : ℕ → ℝ} (hw : ∀ r, r + 1 < n → w r ≠ 0)
    (c t : ℝ) (f g : Fin n) :
    (NormedSpace.exp (t • directedLineMatrix n w c)) f g =
      if g.val ≤ f.val then
        (linePathProd w 0 f.val / linePathProd w 0 g.val) *
          Real.exp (c * t) * t ^ (f.val - g.val) / (Nat.factorial (f.val - g.val) : ℝ)
      else 0 := by
  let U : (Matrix (Fin n) (Fin n) ℝ)ˣ :=
    ⟨jordanSimMatrix n w, jordanSimInvMatrix n w,
      jordanSim_mul_jordanSimInv hw, jordanSimInv_mul_jordanSim hw⟩
  have hconj :
      t • directedLineMatrix n w c =
        (U : Matrix (Fin n) (Fin n) ℝ) * (t • jordanBlockMatrix n c) *
          ((U⁻¹ : (Matrix (Fin n) (Fin n) ℝ)ˣ) : Matrix (Fin n) (Fin n) ℝ) := by
    change t • directedLineMatrix n w c =
      jordanSimMatrix n w * (t • jordanBlockMatrix n c) * jordanSimInvMatrix n w
    rw [Matrix.mul_smul, Matrix.smul_mul, ← directedLineMatrix_eq_conj_jordan hw c]
  rw [hconj, Matrix.exp_units_conj U (t • jordanBlockMatrix n c)]
  change (jordanSimMatrix n w * NormedSpace.exp (t • jordanBlockMatrix n c) *
    jordanSimInvMatrix n w) f g = _
  rw [Matrix.mul_apply]
  let q0 : Fin n := ⟨n - 1 - g.val, by omega⟩
  rw [Finset.sum_eq_single q0]
  · rw [Matrix.mul_apply]
    let p0 : Fin n := ⟨n - 1 - f.val, by omega⟩
    rw [Finset.sum_eq_single p0]
    · have hp0 : f.val + p0.val + 1 = n := by simp [p0]; omega
      have hq0 : q0.val + g.val + 1 = n := by simp [q0]; omega
      rw [jordanSimMatrix_apply, jordanSimInvMatrix_apply, exp_smul_jordanBlockMatrix]
      simp only [hp0, hq0, ↓reduceIte]
      have hiff : p0.val ≤ q0.val ↔ g.val ≤ f.val := by simp [p0, q0]; omega
      by_cases hgf : g.val ≤ f.val
      · have hsub : q0.val - p0.val = f.val - g.val := by simp [p0, q0]; omega
        simp only [hiff.mpr hgf, hgf, hsub, ↓reduceIte]
        ring
      · simp [mt hiff.mp hgf, hgf]
    · intro p _ hp
      simp [jordanSimMatrix_apply,
        show f.val + p.val + 1 ≠ n from fun h ↦ hp (Fin.ext (by simp [p0]; omega))]
    · simp
  · intro q _ hq
    simp [jordanSimInvMatrix_apply,
      show q.val + g.val + 1 ≠ n from fun h ↦ hq (Fin.ext (by simp [q0]; omega))]
  · simp

/-! ### Exponential-polynomial integral identities -/

private noncomputable def expPolyAntideriv (a : ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  -((Nat.factorial m : ℝ) / a ^ (m + 1)) *
    (Real.exp (-a * t) * ∑ p ∈ Finset.range (m + 1), (a * t) ^ p / (Nat.factorial p : ℝ))

private theorem hasDerivAt_expPolyAntideriv {a : ℝ} (ha : a ≠ 0) (m : ℕ) (t : ℝ) :
    HasDerivAt (expPolyAntideriv a m) (Real.exp (-a * t) * t ^ m) t := by
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-a * s)) (-a * Real.exp (-a * t)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ -a * s) (-a) t := by
      simpa using (hasDerivAt_id t).const_mul (-a)
    simpa [mul_comm] using h1.exp
  have hsum :
      HasDerivAt
        (fun s : ℝ ↦ ∑ p ∈ Finset.range (m + 1), (a * s) ^ p / (Nat.factorial p : ℝ))
        (∑ p ∈ Finset.range (m + 1),
          if p = 0 then 0 else a * (a * t) ^ (p - 1) / (Nat.factorial (p - 1) : ℝ)) t := by
    refine HasDerivAt.fun_sum fun p _ ↦ ?_
    cases p with
    | zero => simpa using hasDerivAt_const t (1 : ℝ)
    | succ q =>
      have hlin : HasDerivAt (fun s : ℝ ↦ a * s) a t := by
        simpa using (hasDerivAt_id t).const_mul a
      have hpow : HasDerivAt (fun s : ℝ ↦ (a * s) ^ (q + 1))
          (((q + 1 : ℕ) : ℝ) * (a * t) ^ q * a) t :=
        HasDerivAt.fun_pow hlin (q + 1)
      refine (hpow.div_const (Nat.factorial (q + 1) : ℝ)).congr_deriv ?_
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.factorial_succ,
        Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hq : (q : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hq]
  refine ((hexp.mul hsum).const_mul (-((Nat.factorial m : ℝ) / a ^ (m + 1)))).congr_deriv ?_
  have hteles :
      (∑ p ∈ Finset.range (m + 1),
          if p = 0 then 0 else a * (a * t) ^ (p - 1) / (Nat.factorial (p - 1) : ℝ)) =
        a * ∑ q ∈ Finset.range m, (a * t) ^ q / (Nat.factorial q : ℝ) := by
    rw [Finset.sum_range_succ']
    simp only [↓reduceIte, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      Nat.add_sub_cancel, Finset.mul_sum, mul_div_assoc]
  rw [hteles, Finset.sum_range_succ (fun q ↦ (a * t) ^ q / (Nat.factorial q : ℝ)) m]
  have hm_ne : (Nat.factorial m : ℝ) ≠ 0 := by positivity
  have ha_pow : a ^ (m + 1) = a * a ^ m := by ring
  rw [ha_pow, mul_pow]
  field_simp [ha, hm_ne]
  ring

private theorem tendsto_expPolyAntideriv_atTop {a : ℝ} (ha : 0 < a) (m : ℕ) :
    Tendsto (expPolyAntideriv a m) atTop (𝓝 0) := by
  have hlim : Tendsto (fun t : ℝ ↦ a * t) atTop atTop :=
    Tendsto.const_mul_atTop ha tendsto_id
  have hsum :
      Tendsto
        (fun t : ℝ ↦
          ∑ p ∈ Finset.range (m + 1),
            Real.exp (-a * t) * ((a * t) ^ p / (Nat.factorial p : ℝ)))
        atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∑ _p ∈ Finset.range (m + 1), (0 : ℝ) by simp]
    refine tendsto_finsetSum (Finset.range (m + 1)) fun p _ ↦ ?_
    have hp := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero p).comp hlim).div_const
      (Nat.factorial p : ℝ)
    simp only [zero_div] at hp
    exact hp.congr fun t ↦ by
      change (a * t) ^ p * Real.exp (-(a * t)) / (Nat.factorial p : ℝ) = _
      rw [show -(a * t) = -a * t by ring]
      ring
  have hmul := hsum.const_mul (-((Nat.factorial m : ℝ) / a ^ (m + 1)))
  simp only [mul_zero] at hmul
  exact hmul.congr fun t ↦ by simp only [expPolyAntideriv, Finset.mul_sum]

private theorem expPolyAntideriv_zero (a : ℝ) (m : ℕ) :
    expPolyAntideriv a m 0 = -((Nat.factorial m : ℝ) / a ^ (m + 1)) := by
  simp only [expPolyAntideriv, mul_zero, Real.exp_zero, one_mul]
  have hzero : (∑ p ∈ Finset.range (m + 1), (0 : ℝ) ^ p / (Nat.factorial p : ℝ)) = 1 := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro p _ hp; simp [zero_pow hp]
    · simp
  rw [hzero, mul_one]

/-- Finite-horizon exponential-polynomial integral identity (Gradshteyn and Ryzhik 3.351-1). -/
theorem intervalIntegral_exp_neg_mul_pow {a : ℝ} (ha : a ≠ 0) (m : ℕ) (τ : ℝ) :
    ∫ t in (0 : ℝ)..τ, Real.exp (-a * t) * t ^ m =
      (Nat.factorial m : ℝ) / a ^ (m + 1) *
        (1 - Real.exp (-a * τ) *
          ∑ p ∈ Finset.range (m + 1), (a * τ) ^ p / (Nat.factorial p : ℝ)) := by
  have hcont : Continuous (fun t : ℝ ↦ Real.exp (-a * t) * t ^ m) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul (continuous_pow m)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_expPolyAntideriv ha m t) (hcont.intervalIntegrable 0 τ),
    expPolyAntideriv_zero]
  simp only [expPolyAntideriv]
  ring

/-- Integrability of `t ↦ exp (-a * t) * t ^ m` on `(0, ∞)` for `0 < a`. -/
theorem integrableOn_Ioi_exp_neg_mul_pow {a : ℝ} (ha : 0 < a) (m : ℕ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-a * t) * t ^ m) (Set.Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg'
    (fun t _ ↦ hasDerivAt_expPolyAntideriv ha.ne' m t)
    (fun _ ht ↦ mul_nonneg (Real.exp_pos _).le (pow_nonneg (le_of_lt ht) m))
    (tendsto_expPolyAntideriv_atTop ha m)

/-- Infinite-horizon exponential-polynomial integral identity (Gradshteyn and Ryzhik 3.351-3). -/
theorem integral_Ioi_exp_neg_mul_pow {a : ℝ} (ha : 0 < a) (m : ℕ) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-a * t) * t ^ m =
      (Nat.factorial m : ℝ) / a ^ (m + 1) := by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t _ ↦ hasDerivAt_expPolyAntideriv ha.ne' m t)
    (integrableOn_Ioi_exp_neg_mul_pow ha m)
    (tendsto_expPolyAntideriv_atTop ha m), expPolyAntideriv_zero]
  ring

/-! ### Closed-form continuous-time controllability Gramians -/

private theorem exp_directedLine_entry_mul {n : ℕ} {w : ℕ → ℝ}
    (hw : ∀ r, r + 1 < n → w r ≠ 0) (c : ℝ) (k f g : Fin n) (t : ℝ) :
    NormedSpace.exp (t • directedLineMatrix n w c) f k *
        NormedSpace.exp (t • directedLineMatrix n w c) g k =
      if k.val ≤ f.val ∧ k.val ≤ g.val then
        (linePathProd w 0 f.val * linePathProd w 0 g.val /
          (linePathProd w 0 k.val ^ 2 * (Nat.factorial (f.val - k.val) : ℝ) *
            (Nat.factorial (g.val - k.val) : ℝ))) *
          (Real.exp (-(-2 * c) * t) * t ^ (f.val + g.val - 2 * k.val))
      else 0 := by
  rw [exp_smul_directedLineMatrix hw c t f k, exp_smul_directedLineMatrix hw c t g k]
  by_cases hfg : k.val ≤ f.val ∧ k.val ≤ g.val
  · rcases hfg with ⟨hkf, hkg⟩
    simp only [hkf, hkg, and_self, ↓reduceIte]
    have hexp : Real.exp (c * t) * Real.exp (c * t) = Real.exp (-(-2 * c) * t) := by
      rw [← Real.exp_add]; congr 1; ring
    have hpow : t ^ (f.val - k.val) * t ^ (g.val - k.val) = t ^ (f.val + g.val - 2 * k.val) := by
      rw [← pow_add]; congr 1; omega
    calc
      (linePathProd w 0 f.val / linePathProd w 0 k.val * Real.exp (c * t) *
          t ^ (f.val - k.val) / (Nat.factorial (f.val - k.val) : ℝ)) *
        (linePathProd w 0 g.val / linePathProd w 0 k.val * Real.exp (c * t) *
          t ^ (g.val - k.val) / (Nat.factorial (g.val - k.val) : ℝ))
          = (linePathProd w 0 f.val * linePathProd w 0 g.val /
              (linePathProd w 0 k.val ^ 2 * (Nat.factorial (f.val - k.val) : ℝ) *
                (Nat.factorial (g.val - k.val) : ℝ))) *
            ((Real.exp (c * t) * Real.exp (c * t)) *
              (t ^ (f.val - k.val) * t ^ (g.val - k.val))) := by ring
      _ = _ := by rw [hexp, hpow]
  · simp only [hfg, ↓reduceIte]
    by_cases hkf : k.val ≤ f.val
    · simp [hkf, show ¬ k.val ≤ g.val from fun h ↦ hfg ⟨hkf, h⟩]
    · simp [hkf]

/-- Closed-form entries of the infinite-horizon controllability Gramian `contInfGramian` for
`directedLineMatrix n w c` with `c < 0` and nonzero edge weights. -/
theorem contInfGramian_directedLine_apply {n : ℕ} {w : ℕ → ℝ}
    (hw : ∀ r, r + 1 < n → w r ≠ 0) {c : ℝ} (hc : c < 0) (k f g : Fin n) :
    contInfGramian (directedLineMatrix n w c) k f g =
      if k.val ≤ f.val ∧ k.val ≤ g.val then
        linePathProd w 0 f.val * linePathProd w 0 g.val *
            (Nat.factorial (f.val + g.val - 2 * k.val) : ℝ) /
          (linePathProd w 0 k.val ^ 2 * (Nat.factorial (f.val - k.val) : ℝ) *
            (Nat.factorial (g.val - k.val) : ℝ) * (-2 * c) ^ (f.val + g.val - 2 * k.val + 1))
      else 0 := by
  rw [contInfGramian_apply (isHurwitzStable_directedLineMatrix n w hc) k f g]
  simp_rw [exp_directedLine_entry_mul hw c k f g]
  split_ifs with hfg
  · rw [integral_const_mul, integral_Ioi_exp_neg_mul_pow (by linarith)]
    ring
  · simp

/-- Closed-form entries of the finite-horizon controllability Gramian `contGramian` on
`[0, τ]` for `directedLineMatrix n w c` with `c < 0` and nonzero edge weights. -/
theorem contGramian_directedLine_apply {n : ℕ} {w : ℕ → ℝ}
    (hw : ∀ r, r + 1 < n → w r ≠ 0) {c : ℝ} (hc : c < 0) (k f g : Fin n) (τ : ℝ) :
    contGramian (directedLineMatrix n w c) k τ f g =
      if k.val ≤ f.val ∧ k.val ≤ g.val then
        linePathProd w 0 f.val * linePathProd w 0 g.val *
            (Nat.factorial (f.val + g.val - 2 * k.val) : ℝ) /
          (linePathProd w 0 k.val ^ 2 * (Nat.factorial (f.val - k.val) : ℝ) *
            (Nat.factorial (g.val - k.val) : ℝ) * (-2 * c) ^ (f.val + g.val - 2 * k.val + 1)) *
          (1 - Real.exp (2 * c * τ) *
            ∑ p ∈ Finset.range (f.val + g.val - 2 * k.val + 1),
              (-2 * c * τ) ^ p / (Nat.factorial p : ℝ))
      else 0 := by
  rw [contGramian_apply (directedLineMatrix n w c) k τ f g]
  simp_rw [exp_directedLine_entry_mul hw c k f g]
  split_ifs with hfg
  · rw [intervalIntegral.integral_const_mul, intervalIntegral_exp_neg_mul_pow (by linarith),
      show -(-2 * c) * τ = 2 * c * τ by ring]
    ring
  · simp

/-! ### Impulse-train operator `contStepPhi` and edge difference vector `contLineMu` -/

/-- Closed-form entries of `contStepPhi (directedLineMatrix n w c) τ q *ᵥ Pi.single i 1` when all
edge weights are nonzero. -/
theorem contStepPhi_directedLine_mulVec_single {n : ℕ} {w : ℕ → ℝ}
    (hw : ∀ r, r + 1 < n → w r ≠ 0) (c τ : ℝ) (q : ℕ) (i s : Fin n) :
    (contStepPhi (directedLineMatrix n w c) τ q *ᵥ Pi.single i 1) s =
      if s.val ≤ i.val then
        linePathProd w 0 i.val *
            (∑ p ∈ Finset.range (q + 1),
              Real.exp ((p : ℝ) * c * τ) * ((p : ℝ) * τ) ^ (i.val - s.val)) /
          (linePathProd w 0 s.val * (Nat.factorial (i.val - s.val) : ℝ))
      else 0 := by
  rw [Matrix.mulVec_single_one, contStepPhi_def, Matrix.col_apply, Matrix.sum_apply]
  simp_rw [← Matrix.transpose_smul, Matrix.exp_transpose, Matrix.transpose_apply,
    exp_smul_directedLineMatrix hw]
  split_ifs with hsi
  · rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [show c * ((p : ℝ) * τ) = (p : ℝ) * c * τ by ring]
    ring
  · simp

/-- Edge-difference vector `μ_q^{i, j} = Φ_q e_i - Φ_q e_j` for the continuous-time directed line
network. -/
noncomputable def contLineMu (n : ℕ) (w : ℕ → ℝ) (c τ : ℝ) (q : ℕ) (i j : Fin n) :
    Fin n → ℝ :=
  contStepPhi (directedLineMatrix n w c) τ q *ᵥ Pi.single i 1 -
    contStepPhi (directedLineMatrix n w c) τ q *ᵥ Pi.single j 1

/-- Definitional unfolding of `contLineMu`. -/
theorem contLineMu_def (n : ℕ) (w : ℕ → ℝ) (c τ : ℝ) (q : ℕ) (i j : Fin n) :
    contLineMu n w c τ q i j =
      contStepPhi (directedLineMatrix n w c) τ q *ᵥ Pi.single i 1 -
        contStepPhi (directedLineMatrix n w c) τ q *ᵥ Pi.single j 1 := by rfl

/-- Closed-form entries of `contLineMu n w c τ q i j` for an adjacent directed line edge
`j = i + 1` when all edge weights are nonzero. -/
theorem contLineMu_apply {n : ℕ} {w : ℕ → ℝ} (hw : ∀ r, r + 1 < n → w r ≠ 0)
    (c τ : ℝ) (q : ℕ) {i j : Fin n} (hij : j.val = i.val + 1) (s : Fin n) :
    contLineMu n w c τ q i j s =
      if s.val ≤ i.val then
        linePathProd w 0 i.val /
            (linePathProd w 0 s.val * (Nat.factorial (i.val - s.val) : ℝ)) *
          ∑ p ∈ Finset.range (q + 1),
            Real.exp ((p : ℝ) * c * τ) * ((p : ℝ) * τ) ^ (i.val - s.val) *
              (1 - w i.val * ((p : ℝ) * τ) / ((i.val + 1 - s.val : ℕ) : ℝ))
      else if s = j then
        -∑ p ∈ Finset.range (q + 1), Real.exp ((p : ℝ) * c * τ)
      else 0 := by
  rw [contLineMu_def, Pi.sub_apply, contStepPhi_directedLine_mulVec_single hw,
    contStepPhi_directedLine_mulVec_single hw]
  by_cases hsi : s.val ≤ i.val
  · simp only [hsi, show s.val ≤ j.val by omega, ↓reduceIte]
    have hsub : j.val - s.val = (i.val - s.val) + 1 := by omega
    have hsub' : i.val + 1 - s.val = (i.val - s.val) + 1 := by omega
    have hpath : linePathProd w 0 j.val = linePathProd w 0 i.val * w i.val := by
      rw [hij, linePathProd_succ w (Nat.zero_le i.val)]
    rw [hsub, hsub', hpath, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hden : ((i.val - s.val : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    have hfac : (Nat.factorial (i.val - s.val) : ℝ) ≠ 0 := by positivity
    have hps : linePathProd w 0 s.val ≠ 0 := linePathProd_fin_ne_zero hw s
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_div, Finset.sum_div,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [pow_succ]
    field_simp [hden, hfac, hps]
  · simp only [hsi, ↓reduceIte]
    by_cases hsj : s = j
    · subst hsj
      have hps : linePathProd w 0 s.val ≠ 0 := linePathProd_fin_ne_zero hw s
      simp only [le_rfl, ↓reduceIte, Nat.sub_self, pow_zero, mul_one, Nat.factorial_zero,
        Nat.cast_one]
      rw [mul_div_cancel_left₀ _ hps, zero_sub]
    · simp [hsj, show ¬ s.val ≤ j.val from fun h ↦ hsj (Fin.ext (by omega))]

end Papers.arxiv_2609_06897
