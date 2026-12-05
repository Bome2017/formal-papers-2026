module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubin Fu and Xiang Zhong,
   "A Kernel-Aware Two-Grid Preconditioner for Cell-Centered Nearly Incompressible Elasticity",
   arXiv:2609.38871 (nearly-2g-arxiv.tex), https://arxiv.org/abs/2609.38871.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One-Dimensional Incidence Algebra and Two-Dimensional Cell-Centered Complex

Formalization of the one-dimensional signed/unsigned vertex-cell incidence matrices, coordinate
reversal and cancellation identities, and exactness of the two-dimensional cell-centered discrete
potential complex from Shubin Fu and Xiang Zhong, *A Kernel-Aware Two-Grid Preconditioner for
Cell-Centered Nearly Incompressible Elasticity* (`arXiv:2609.38871`,
`nearly-2g-arxiv.tex`).

## Main declarations

- **One-dimensional incidence and reversal matrices**: `extend1D`, `extend1D_injective`,
  `extend1D_cases`, `matG`, `matM`, `matR`, `matA`, `matL`, `matG_injective`, `matM_injective`,
  `mem_range_matG_iff`, `mem_range_matM_iff`, `finrank_inf_range_matG_matM`,
  `matG_mul_matA_add_half_matM_mul_matL_apply`, `matG_mul_matA_eq_neg_half_matM_mul_matL`.
- **Two-dimensional cell-centered complex**: `divHat2D`, `Potential2D`, `extendPotential2D`,
  `curl2D`, `divHat2D_comp_curl2D`, `curl2D_injective`, `finrank_ker_divHat2D`,
  `range_curl2D_eq_ker_divHat2D`.

## Source correspondence

- `nearly-2g-arxiv.tex` (`arXiv:2609.38871`):
  - Section 3.1: `divHat2D_comp_curl2D`.
  - Section 4.2: `matG`, `matM`, `matR`, `matA`, `matL`,
    `finrank_inf_range_matG_matM`, `matG_mul_matA_eq_neg_half_matM_mul_matL`, `divHat2D`,
    `curl2D`, `curl2D_injective`, `finrank_ker_divHat2D`, `range_curl2D_eq_ker_divHat2D`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_38871

open Matrix Module

/-! ### Helper arithmetic, Fin sums, and 1D zero-extension -/

private lemma fin_sum_succ_sub_castSucc {n : ℕ} (f : Fin (n + 1) → ℝ) :
    ∑ j : Fin n, (f j.succ - f j.castSucc) = f (Fin.last n) - f 0 := by
  have h1 := Fin.sum_univ_succ f; have h2 := Fin.sum_univ_castSucc f
  rw [Finset.sum_sub_distrib]; linarith

private lemma fin_sum_ite_succ {n : ℕ} (x : Fin n → ℝ) (k : Fin (n + 1)) :
    ∑ j : Fin n, (if k = j.succ then (1 : ℝ) else 0) * x j =
      if hk : 0 < (k : ℕ) then x ⟨(k : ℕ) - 1, by omega⟩ else 0 := by
  split_ifs with hk
  · have hm : (⟨(k : ℕ) - 1, by omega⟩ : Fin n).succ = k := by ext; simp; omega
    rw [Finset.sum_eq_single ⟨(k : ℕ) - 1, by omega⟩]
    · simp [hm]
    · intro j _ hj; have hne : k ≠ j.succ := fun h ↦ by
        have hv : (k : ℕ) = (j : ℕ) + 1 := congrArg Fin.val h; exact hj (Fin.ext (by dsimp; omega))
      simp [hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · exact Finset.sum_eq_zero fun j _ ↦ by
      have hne : k ≠ j.succ := fun h ↦ by
        have hv : (k : ℕ) = (j : ℕ) + 1 := congrArg Fin.val h; omega
      simp [hne]

private lemma fin_sum_ite_castSucc {n : ℕ} (x : Fin n → ℝ) (k : Fin (n + 1)) :
    ∑ j : Fin n, (if k = j.castSucc then (1 : ℝ) else 0) * x j =
      if hk : (k : ℕ) < n then x ⟨(k : ℕ), hk⟩ else 0 := by
  split_ifs with hk
  · rw [Finset.sum_eq_single ⟨(k : ℕ), hk⟩]
    · have hm : k = (⟨(k : ℕ), hk⟩ : Fin n).castSucc := rfl
      rw [ite_eq_left_iff.2 (fun h ↦ absurd hm h), one_mul]
    · intro j _ hj; have hne : k ≠ j.castSucc := fun h ↦ by
        exact hj (Fin.ext (congrArg Fin.val h).symm)
      simp [hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · exact Finset.sum_eq_zero fun j _ ↦ by
      have hne : k ≠ j.castSucc := fun h ↦ by
        have hv : (k : ℕ) = (j : ℕ) := congrArg Fin.val h; omega
      simp [hne]

private lemma fin_prefix_sum_step {n : ℕ} (w : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    let S : Fin n → ℝ := fun j ↦ ∑ r : Fin (n + 1), if (r : ℕ) ≤ (j : ℕ) then w r else 0
    (if hk : 0 < (k : ℕ) then S ⟨(k : ℕ) - 1, by omega⟩ else 0) + w k =
      (if hk' : (k : ℕ) < n then S ⟨(k : ℕ), hk'⟩ else ∑ r : Fin (n + 1), w r) := by
  intro S; by_cases hkn : (k : ℕ) < n
  · simp only [hkn, ↓reduceDIte, S]; by_cases hk0 : 0 < (k : ℕ)
    · simp only [hk0, ↓reduceDIte]
      rw [← show ∑ r : Fin (n + 1), (if r = k then w r else 0) = w k by simp,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_; by_cases hr : r = k
      · subst hr; simp only [ite_true]
        rw [ite_eq_right_iff.2 (fun h ↦ by omega), ite_eq_left_iff.2 (fun h ↦ absurd (le_refl _) h),
          zero_add]
      · have hne : (r : ℕ) ≠ (k : ℕ) := fun h ↦ hr (Fin.ext h)
        simp [hr, show (r : ℕ) ≤ (k : ℕ) - 1 ↔ (r : ℕ) ≤ (k : ℕ) by omega]
    · have hk_eq : k = 0 := Fin.ext (by
        have h0 : ((0 : Fin (n + 1)) : ℕ) = 0 := rfl; omega)
      subst hk_eq; simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_add]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro r _ hr; exact ite_eq_right_iff.2 fun h ↦ absurd (Fin.ext (by
          change (r : ℕ) = 0; rw [Nat.le_zero] at h; exact h)) hr
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
  · have hklast : k = Fin.last n := Fin.ext (by have := k.isLt; rw [Fin.val_last]; omega)
    subst hklast; simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, S]
    by_cases hn0 : 0 < n
    · simp only [hn0, ↓reduceDIte]
      rw [← show ∑ r : Fin (n + 1), (if r = Fin.last n then w r else 0) = w (Fin.last n) by simp,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_; by_cases hr : r = Fin.last n
      · subst hr; simp [show ¬(n ≤ n - 1) by omega]
      · have hlt : (r : ℕ) ≤ n - 1 := by
          have := r.isLt
          have hne : (r : ℕ) ≠ n := fun h ↦ hr (Fin.ext (h.trans (Fin.val_last n).symm))
          omega
        simp [hr, hlt]
    · have hn_eq : n = 0 := by omega
      subst hn_eq; simp


/-- 1D zero-extension of `Fin (n - 1) → ℝ` into `Fin (n + 1) → ℝ` (zero at `0` and `Fin.last n`).
-/
def extend1D (n : ℕ) : (Fin (n - 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) where
  toFun u k := if hk : 0 < (k : ℕ) ∧ (k : ℕ) < n then u ⟨(k : ℕ) - 1, by omega⟩ else 0
  map_add' _ _ := funext fun k ↦ by dsimp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' _ _ := funext fun k ↦ by
    dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp

@[simp] theorem extend1D_zero (n : ℕ) (u : Fin (n - 1) → ℝ) : extend1D n u 0 = 0 := by
  simp [extend1D]
@[simp] theorem extend1D_last (n : ℕ) (u : Fin (n - 1) → ℝ) : extend1D n u (Fin.last n) = 0 := by
  simp [extend1D]
@[simp] theorem extend1D_interior (n : ℕ) (u : Fin (n - 1) → ℝ) (i : Fin (n - 1)) :
    extend1D n u ⟨(i : ℕ) + 1, by omega⟩ = u i := by
  have hi := i.isLt; simp [extend1D, show (i : ℕ) + 1 < n by omega]
/-- Injectivity of the one-dimensional zero-boundary extension `extend1D`. -/
theorem extend1D_injective (n : ℕ) : Function.Injective (extend1D n) := fun _ _ h ↦ by
  ext i; simpa using congrFun h ⟨(i : ℕ) + 1, by omega⟩

/-- Endpoint and interior case analysis for `extend1D n f k`. -/
theorem extend1D_cases (n : ℕ) (f : Fin (n - 1) → ℝ) (k : Fin (n + 1)) :
    (k = 0 ∧ extend1D n f k = 0) ∨ (k = Fin.last n ∧ extend1D n f k = 0) ∨
      ∃ i : Fin (n - 1), k = ⟨(i : ℕ) + 1, by omega⟩ ∧ extend1D n f k = f i := by
  by_cases h0 : (k : ℕ) = 0
  · have hk0 : k = 0 := Fin.ext h0; exact Or.inl ⟨hk0, by rw [hk0, extend1D_zero]⟩
  · by_cases hn : (k : ℕ) < n
    · right; right; have hk0 : 0 < (k : ℕ) := Nat.pos_of_ne_zero h0
      refine ⟨⟨(k : ℕ) - 1, by omega⟩, Fin.ext (by dsimp only; omega), ?_⟩
      dsimp only [extend1D, LinearMap.coe_mk, AddHom.coe_mk]
      exact dite_eq_left_of_eq_true (eq_true ⟨hk0, hn⟩)
    · right; left
      have hlast : k = Fin.last n := Fin.ext (by have := k.isLt; rw [Fin.val_last]; omega)
      exact ⟨hlast, by rw [hlast, extend1D_last]⟩

/-! ### 1. One-dimensional incidence and reversal matrices -/

/-- The 1D signed vertex–cell incidence matrix `G` with `G_{k, j} = δ_{k, j + 1} - δ_{k, j}`. -/
def matG (n : ℕ) : Matrix (Fin (n + 1)) (Fin n) ℝ :=
  Matrix.of fun k j ↦ (if k = j.succ then 1 else 0) - (if k = j.castSucc then 1 else 0)
/-- Definitional expansion of `matG`. -/
theorem matG_def (n : ℕ) : matG n = Matrix.of fun k j ↦
    (if k = j.succ then 1 else 0) - (if k = j.castSucc then 1 else 0) := rfl
@[simp] theorem matG_apply (n : ℕ) (k : Fin (n + 1)) (j : Fin n) :
    matG n k j = (if k = j.succ then 1 else 0) - (if k = j.castSucc then 1 else 0) := rfl

/-- The 1D unsigned vertex–cell incidence matrix `M` with `M_{k, j} = δ_{k, j + 1} + δ_{k, j}`.
-/
def matM (n : ℕ) : Matrix (Fin (n + 1)) (Fin n) ℝ :=
  Matrix.of fun k j ↦ (if k = j.succ then 1 else 0) + (if k = j.castSucc then 1 else 0)
/-- Definitional expansion of `matM`. -/
theorem matM_def (n : ℕ) : matM n = Matrix.of fun k j ↦
    (if k = j.succ then 1 else 0) + (if k = j.castSucc then 1 else 0) := rfl
@[simp] theorem matM_apply (n : ℕ) (k : Fin (n + 1)) (j : Fin n) :
    matM n k j = (if k = j.succ then 1 else 0) + (if k = j.castSucc then 1 else 0) := rfl

/-- The `(n + 1) × (n + 1)` reversal permutation matrix `R_{k, l} = δ_{k, Fin.rev l}`. -/
def matR (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun k l ↦ if k = Fin.rev l then 1 else 0
/-- Definitional expansion of `matR`. -/
theorem matR_def (n : ℕ) : matR n = Matrix.of fun k l ↦ if k = Fin.rev l then 1 else 0 := rfl
@[simp] theorem matR_apply (n : ℕ) (k l : Fin (n + 1)) :
    matR n k l = if k = Fin.rev l then 1 else 0 := rfl

/-- The 1D reversed-coordinate averaging matrix `A = (1 / 2) • (Mᵀ * R)`. -/
noncomputable def matA (n : ℕ) : Matrix (Fin n) (Fin (n + 1)) ℝ :=
  (1 / 2 : ℝ) • ((matM n)ᵀ * matR n)
/-- Definitional expansion of `matA`. -/
theorem matA_def (n : ℕ) : matA n = (1 / 2 : ℝ) • ((matM n)ᵀ * matR n) := rfl

/-- The 1D reversed-coordinate difference matrix `L = Gᵀ * R`. -/
def matL (n : ℕ) : Matrix (Fin n) (Fin (n + 1)) ℝ := (matG n)ᵀ * matR n
/-- Definitional expansion of `matL`. -/
theorem matL_def (n : ℕ) : matL n = (matG n)ᵀ * matR n := rfl

@[simp] theorem matR_transpose (n : ℕ) : (matR n)ᵀ = matR n := by
  ext k l; simp only [transpose_apply, matR_apply, show (l = Fin.rev k ↔ k = Fin.rev l) by
    exact ⟨fun e ↦ by rw [e, Fin.rev_rev], fun e ↦ by rw [e, Fin.rev_rev]⟩]

@[simp] theorem matR_mul_self (n : ℕ) : matR n * matR n = 1 := by
  ext k l; simp only [Matrix.mul_apply, matR_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (Fin.rev k)]
  · simp only [Matrix.one_apply]; by_cases h : k = l
    · subst h; simp
    · rw [ite_eq_right_iff.2 (fun e ↦ absurd (Fin.rev_injective e) h),
        ite_eq_right_iff.2 (fun e ↦ absurd e h)]
  · intro m _ hm; by_cases h1 : k = Fin.rev m
    · exact False.elim (hm (by rw [h1, Fin.rev_rev]))
    · simp [h1]
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

@[simp] theorem matR_mulVec_apply (n : ℕ) (v : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    (matR n *ᵥ v) k = v (Fin.rev k) := by
  simp only [mulVec, dotProduct, matR_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (Fin.rev k)]
  · simp
  · intro l _ hl; simp [show k ≠ Fin.rev l from fun h ↦ hl (by rw [h, Fin.rev_rev])]
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

@[simp] theorem matA_apply (n : ℕ) (j : Fin n) (l : Fin (n + 1)) :
    matA n j l = (1 / 2 : ℝ) * matM n (Fin.rev l) j := by
  rw [matA_def, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]; congr 1
  simp only [transpose_apply, matR_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (Fin.rev l)]
  · simp
  · intro k _ hk; simp [hk]
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

@[simp] theorem matL_apply (n : ℕ) (j : Fin n) (l : Fin (n + 1)) :
    matL n j l = matG n (Fin.rev l) j := by
  rw [matL_def, Matrix.mul_apply]
  simp only [transpose_apply, matR_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (Fin.rev l)]
  · simp
  · intro k _ hk; simp [hk]
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

/-- Entry formula for `(matG n)ᵀ *ᵥ y` as forward differences. -/
theorem matG_transpose_mulVec_apply (n : ℕ) (y : Fin (n + 1) → ℝ) (j : Fin n) :
    ((matG n)ᵀ *ᵥ y) j = y j.succ - y j.castSucc := by
  simp [mulVec, dotProduct, transpose_apply, matG_apply, sub_mul, Finset.sum_sub_distrib]

/-- Entry formula for `(matM n)ᵀ *ᵥ y` as pairwise sums. -/
theorem matM_transpose_mulVec_apply (n : ℕ) (y : Fin (n + 1) → ℝ) (j : Fin n) :
    ((matM n)ᵀ *ᵥ y) j = y j.succ + y j.castSucc := by
  simp [mulVec, dotProduct, transpose_apply, matM_apply, add_mul, Finset.sum_add_distrib]

/-- Entry formula for `matA n *ᵥ v` on reversed vertex indices. -/
theorem matA_mulVec_apply (n : ℕ) (v : Fin (n + 1) → ℝ) (j : Fin n) :
    (matA n *ᵥ v) j = (1 / 2 : ℝ) * (v (Fin.rev j.succ) + v (Fin.rev j.castSucc)) := by
  rw [matA_def, smul_mulVec, ← mulVec_mulVec]
  simp only [Pi.smul_apply, smul_eq_mul, matM_transpose_mulVec_apply, matR_mulVec_apply]

/-- Entry formula for `matL n *ᵥ v` on reversed vertex indices. -/
theorem matL_mulVec_apply (n : ℕ) (v : Fin (n + 1) → ℝ) (j : Fin n) :
    (matL n *ᵥ v) j = v (Fin.rev j.succ) - v (Fin.rev j.castSucc) := by
  rw [matL_def, ← mulVec_mulVec, matG_transpose_mulVec_apply, matR_mulVec_apply, matR_mulVec_apply]

/-- Evaluation of `matA n` against a reversed vertex vector `v ∘ Fin.rev`. -/
theorem matA_mulVec_comp_rev (n : ℕ) (v : Fin (n + 1) → ℝ) (j : Fin n) :
    ∑ a : Fin (n + 1), matA n j a * v (Fin.rev a) =
      (1 / 2 : ℝ) * (v j.succ + v j.castSucc) := by
  change (matA n *ᵥ (fun a ↦ v (Fin.rev a))) j = _; rw [matA_mulVec_apply, Fin.rev_rev, Fin.rev_rev]

/-- Evaluation of `matL n` against a reversed vertex vector `v ∘ Fin.rev`. -/
theorem matL_mulVec_comp_rev (n : ℕ) (v : Fin (n + 1) → ℝ) (j : Fin n) :
    ∑ a : Fin (n + 1), matL n j a * v (Fin.rev a) = v j.succ - v j.castSucc := by
  change (matL n *ᵥ (fun a ↦ v (Fin.rev a))) j = _; rw [matL_mulVec_apply, Fin.rev_rev, Fin.rev_rev]

/-- Entry formula for `matG n *ᵥ x` at interior and boundary vertices. -/
theorem matG_mulVec_apply (n : ℕ) (x : Fin n → ℝ) (k : Fin (n + 1)) :
    (matG n *ᵥ x) k = (if hk : 0 < (k : ℕ) then x ⟨(k : ℕ) - 1, by omega⟩ else 0) -
      (if hk' : (k : ℕ) < n then x ⟨(k : ℕ), hk'⟩ else 0) := by
  simp only [mulVec, dotProduct, matG_apply, sub_mul, Finset.sum_sub_distrib, fin_sum_ite_succ,
    fin_sum_ite_castSucc]

/-- Entry formula for `matM n *ᵥ x` at interior and boundary vertices. -/
theorem matM_mulVec_apply (n : ℕ) (x : Fin n → ℝ) (k : Fin (n + 1)) :
    (matM n *ᵥ x) k = (if hk : 0 < (k : ℕ) then x ⟨(k : ℕ) - 1, by omega⟩ else 0) +
      (if hk' : (k : ℕ) < n then x ⟨(k : ℕ), hk'⟩ else 0) := by
  simp only [mulVec, dotProduct, matM_apply, add_mul, Finset.sum_add_distrib, fin_sum_ite_succ,
    fin_sum_ite_castSucc]

private lemma zero_of_step_rec {n : ℕ} {x : Fin n → ℝ} (h0 : ∀ hm : 0 < n, x ⟨0, hm⟩ = 0)
    (hs : ∀ m (hm : m + 1 < n), x ⟨m, by omega⟩ = 0 → x ⟨m + 1, hm⟩ = 0) : x = 0 := by
  have hc : ∀ m (hm : m < n), x ⟨m, hm⟩ = 0 := fun m ↦ by
    induction m with | zero => exact h0 | succ m ih => exact fun hm ↦ hs m hm (ih (by omega))
  ext j; exact hc j.val j.isLt

/-- The 1D signed incidence matrix `matG n` has trivial kernel (full column rank `n`). -/
theorem matG_injective (n : ℕ) : Function.Injective (matG n).mulVec := by
  rw [← coe_mulVecLin, ← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro x hx
  rw [LinearMap.mem_ker] at hx; refine zero_of_step_rec (fun hm ↦ ?_) (fun m hm ihm ↦ ?_)
  · have h0 := congrFun hx 0; rw [mulVecLin_apply, matG_mulVec_apply] at h0
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, hm, zero_sub, Pi.zero_apply,
      neg_eq_zero] at h0; exact h0
  · have hm1 := congrFun hx ⟨m + 1, by omega⟩; rw [mulVecLin_apply, matG_mulVec_apply] at hm1
    simp only [Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel, hm, Pi.zero_apply] at hm1
    rw [ihm, zero_sub, neg_eq_zero] at hm1; exact hm1

/-- The 1D unsigned incidence matrix `matM n` has trivial kernel (full column rank `n`). -/
theorem matM_injective (n : ℕ) : Function.Injective (matM n).mulVec := by
  rw [← coe_mulVecLin, ← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro x hx
  rw [LinearMap.mem_ker] at hx; refine zero_of_step_rec (fun hm ↦ ?_) (fun m hm ihm ↦ ?_)
  · have h0 := congrFun hx 0; rw [mulVecLin_apply, matM_mulVec_apply] at h0
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, hm, zero_add, Pi.zero_apply] at h0
    exact h0
  · have hm1 := congrFun hx ⟨m + 1, by omega⟩; rw [mulVecLin_apply, matM_mulVec_apply] at hm1
    simp only [Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel, hm, Pi.zero_apply] at hm1
    rw [ihm, zero_add] at hm1; exact hm1

/-- The range of `matG n` is the hyperplane of vectors with zero entry sum. -/
theorem mem_range_matG_iff (n : ℕ) (v : Fin (n + 1) → ℝ) :
    v ∈ LinearMap.range (matG n).mulVecLin ↔ ∑ k : Fin (n + 1), v k = 0 := by
  constructor
  · rintro ⟨x, rfl⟩; simp only [mulVecLin_apply, mulVec, dotProduct]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [← Finset.sum_mul, matG_apply, Finset.sum_sub_distrib]
  · intro hv; let S : Fin n → ℝ := fun j ↦ ∑ r : Fin (n + 1), if (r : ℕ) ≤ (j : ℕ) then v r else 0
    refine ⟨-S, funext fun k ↦ ?_⟩; rw [mulVecLin_apply, matG_mulVec_apply]
    have hstep := fin_prefix_sum_step v k; dsimp only at hstep
    by_cases hkn : (k : ℕ) < n <;> by_cases hk0 : 0 < (k : ℕ) <;>
      simp only [hkn, hk0, ↓reduceDIte, Pi.neg_apply] at hstep ⊢ <;> linarith

/-- The range of `matM n` is the hyperplane of vectors orthogonal to `k ↦ (-1) ^ k`. -/
theorem mem_range_matM_iff (n : ℕ) (v : Fin (n + 1) → ℝ) :
    v ∈ LinearMap.range (matM n).mulVecLin ↔
      ∑ k : Fin (n + 1), (-1 : ℝ) ^ (k : ℕ) * v k = 0 := by
  constructor
  · rintro ⟨x, rfl⟩
    simp only [mulVecLin_apply, mulVec, dotProduct]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp only [matM_apply, add_mul, mul_add, Finset.sum_add_distrib]
    have h1 : ∑ k : Fin (n + 1), (-1 : ℝ) ^ (k : ℕ) * ((if k = j.succ then 1 else 0) * x j) =
        (-1 : ℝ) ^ (j.succ : ℕ) * x j := by simp
    have h2 : ∑ k : Fin (n + 1), (-1 : ℝ) ^ (k : ℕ) * ((if k = j.castSucc then 1 else 0) * x j) =
        (-1 : ℝ) ^ (j.castSucc : ℕ) * x j := by simp
    rw [h1, h2, Fin.val_succ, Fin.val_castSucc, pow_succ]; ring
  · intro hv; let w : Fin (n + 1) → ℝ := fun k ↦ (-1 : ℝ) ^ (k : ℕ) * v k
    let S : Fin n → ℝ := fun j ↦ ∑ r : Fin (n + 1), if (r : ℕ) ≤ (j : ℕ) then w r else 0
    refine ⟨fun j ↦ (-1 : ℝ) ^ (j : ℕ) * S j, funext fun k ↦ ?_⟩
    rw [mulVecLin_apply, matM_mulVec_apply]
    have hstep := fin_prefix_sum_step w k; dsimp only at hstep
    have hw_mul : (-1 : ℝ) ^ (k : ℕ) * w k = v k := by
      simp only [w, ← mul_assoc, ← mul_pow]; norm_num
    by_cases hk0 : 0 < (k : ℕ)
    · have hkpow : (-1 : ℝ) ^ (k : ℕ) = -((-1 : ℝ) ^ ((k : ℕ) - 1)) := by
        nth_rw 1 [show (k : ℕ) = ((k : ℕ) - 1) + 1 by omega]
        rw [pow_succ]; ring
      by_cases hkn : (k : ℕ) < n
      · simp only [hk0, hkn, ↓reduceDIte] at hstep ⊢
        rw [show S ⟨(k : ℕ), hkn⟩ = S ⟨(k : ℕ) - 1, by omega⟩ + w k from hstep.symm, mul_add,
          show (-1 : ℝ) ^ (k : ℕ) * S ⟨(k : ℕ) - 1, by omega⟩ =
            -((-1 : ℝ) ^ ((k : ℕ) - 1) * S ⟨(k : ℕ) - 1, by omega⟩) by rw [hkpow]; ring, hw_mul]
        ring
      · simp only [hk0, hkn, ↓reduceDIte, add_zero] at hstep ⊢
        rw [show S ⟨(k : ℕ) - 1, by omega⟩ = -w k by
            have : ∑ r : Fin (n + 1), w r = 0 := hv; linarith,
          show (-1 : ℝ) ^ ((k : ℕ) - 1) * (-w k) = (-1 : ℝ) ^ (k : ℕ) * w k by rw [hkpow]; ring,
          hw_mul]
    · have hk_eq : k = 0 := Fin.ext (by have h0 : ((0 : Fin (n + 1)) : ℕ) = 0 := rfl; omega)
      subst hk_eq; simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_add] at hstep ⊢
      by_cases h0n : 0 < n
      · simp only [h0n, ↓reduceDIte, pow_zero, one_mul] at hstep ⊢
        have h00 : S ⟨0, h0n⟩ = w 0 := hstep.symm
        change S ⟨0, h0n⟩ = v 0; rw [h00]
        change (-1 : ℝ) ^ (0 : ℕ) * v 0 = v 0; norm_num
      · have hn0 : n = 0 := by omega
        subst hn0; have hv0 : v 0 = 0 := by simpa [Fin.sum_univ_one] using hv
        simp [hv0]

/-- Equation (4.20): for `1 ≤ n`, `dim(range(G) ∩ range(M)) = n - 1`. -/
theorem finrank_inf_range_matG_matM {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank ℝ
      ↥(LinearMap.range (matG n).mulVecLin ⊓ LinearMap.range (matM n).mulVecLin) = n - 1 := by
  let f : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun v ↦ (∑ k : Fin (n + 1), v k, ∑ k : Fin (n + 1), (-1 : ℝ) ^ (k : ℕ) * v k)
      map_add' := fun u v ↦ by ext <;> simp [Finset.sum_add_distrib, mul_add]
      map_smul' := fun c v ↦ by ext <;> simp [Finset.mul_sum, mul_left_comm] }
  have hker : LinearMap.range (matG n).mulVecLin ⊓ LinearMap.range (matM n).mulVecLin =
      LinearMap.ker f := by
    ext v; simp only [Submodule.mem_inf, mem_range_matG_iff, mem_range_matM_iff, LinearMap.mem_ker,
      f, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_eq_zero]
  have hsurj : Function.Surjective f := by
    rintro ⟨a, b⟩
    let v : Fin (n + 1) → ℝ := fun k ↦
      if (k : ℕ) = 0 then (a + b) / 2 else if (k : ℕ) = 1 then (a - b) / 2 else 0
    refine ⟨v, ?_⟩; have hn1 : 1 < n + 1 := by omega
    have h01 : (0 : Fin (n + 1)) ≠ ⟨1, hn1⟩ := fun h ↦ by have := congrArg Fin.val h; simp at this
    have hrest : ∀ g : Fin (n + 1) → ℝ,
        (∀ k : Fin (n + 1), (k : ℕ) ≠ 0 → (k : ℕ) ≠ 1 → g k = 0) →
        ∑ k : Fin (n + 1), g k = g 0 + g ⟨1, hn1⟩ := fun g hg ↦ by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n + 1))),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩),
        Finset.sum_eq_zero fun k hk ↦ by
          rw [Finset.mem_erase, Finset.mem_erase] at hk
          exact hg k (fun h ↦ hk.2.1 (Fin.ext h)) (fun h ↦ hk.1 (Fin.ext h)),
        add_zero, add_comm]
    have hs1 := hrest v fun k hk0 hk1 ↦ by
      dsimp only [v]; rw [ite_eq_right_iff.2 (fun h ↦ absurd h hk0),
        ite_eq_right_iff.2 (fun h ↦ absurd h hk1)]
    have hs2 := hrest (fun k ↦ (-1 : ℝ) ^ (k : ℕ) * v k) fun k hk0 hk1 ↦ by
      dsimp only [v]; rw [ite_eq_right_iff.2 (fun h ↦ absurd h hk0),
        ite_eq_right_iff.2 (fun h ↦ absurd h hk1), mul_zero]
    have hv0 : v 0 = (a + b) / 2 := by simp [v]
    have hv1 : v ⟨1, hn1⟩ = (a - b) / 2 := by simp [v]
    ext <;> dsimp only [f, LinearMap.coe_mk, AddHom.coe_mk]
    · rw [hs1, hv0, hv1]; ring
    · rw [hs2, hv0, hv1]; simp only [Fin.val_zero, pow_zero, one_mul, pow_one, neg_one_mul]; ring
  have hrk := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_prod, finrank_self,
    Module.finrank_pi, Fintype.card_fin] at hrk; rw [hker]; omega

private lemma matG_mul_matM_transpose_add (n : ℕ) (k r : Fin (n + 1)) :
    (matG n * (matM n)ᵀ + matM n * (matG n)ᵀ) k r =
      2 * ((if k = Fin.last n ∧ r = Fin.last n then 1 else 0) -
        (if k = 0 ∧ r = 0 then 1 else 0)) := by
  change (matG n * (matM n)ᵀ) k r + (matM n * (matG n)ᵀ) k r = _
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hterm : ∀ j : Fin n,
      matG n k j * (matM n)ᵀ j r + matM n k j * (matG n)ᵀ j r =
        2 * ((if k = j.succ ∧ r = j.succ then 1 else 0) -
          (if k = j.castSucc ∧ r = j.castSucc then 1 else 0)) := fun j ↦ by
    have hne : j.succ ≠ j.castSucc := fun h ↦ by have := congrArg Fin.val h; simp at this
    simp only [transpose_apply, matG_apply, matM_apply]
    by_cases h1 : k = j.succ <;> by_cases h2 : k = j.castSucc <;>
      by_cases h3 : r = j.succ <;> by_cases h4 : r = j.castSucc <;>
      simp [h1, h2, h3, h4, hne, hne.symm] <;> ring
  rw [← Finset.sum_add_distrib]; simp_rw [hterm, ← Finset.mul_sum]
  rw [fin_sum_succ_sub_castSucc (fun t : Fin (n + 1) ↦ if k = t ∧ r = t then (1 : ℝ) else 0)]

/-- Entrywise identity for `G * A + (1 / 2) • (M * L)`, supported only at
`(0, Fin.last n)` and `(Fin.last n, 0)`. -/
theorem matG_mul_matA_add_half_matM_mul_matL_apply (n : ℕ) (k l : Fin (n + 1)) :
    (matG n * matA n + (1 / 2 : ℝ) • (matM n * matL n)) k l =
      (if k = Fin.last n ∧ l = 0 then 1 else 0) -
        (if k = 0 ∧ l = Fin.last n then 1 else 0) := by
  rw [show (matG n * matA n + (1 / 2 : ℝ) • (matM n * matL n)) k l =
      (1 / 2 : ℝ) * ((matG n * (matM n)ᵀ + matM n * (matG n)ᵀ) * matR n) k l by
    rw [matA_def, matL_def, Matrix.mul_smul, Matrix.add_apply, Matrix.smul_apply,
      Matrix.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_add, ← Matrix.add_apply,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.add_mul]]
  have hr : ((matG n * (matM n)ᵀ + matM n * (matG n)ᵀ) * matR n) k l =
      (matG n * (matM n)ᵀ + matM n * (matG n)ᵀ) k (Fin.rev l) := by
    simp only [Matrix.mul_apply, matR_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single (Fin.rev l)]
    · simp
    · intro m _ hm; simp [hm]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  have hlast : Fin.rev l = Fin.last n ↔ l = 0 :=
    ⟨fun hl ↦ by have := congrArg Fin.rev hl; simpa using this, fun hl ↦ by subst hl; simp⟩
  have hzero : Fin.rev l = 0 ↔ l = Fin.last n :=
    ⟨fun hl ↦ by have := congrArg Fin.rev hl; simpa using this, fun hl ↦ by subst hl; simp⟩
  rw [hr, matG_mul_matM_transpose_add]; simp only [hlast, hzero]; ring

/-- Equation (4.23): `G * A = -(1 / 2) • (M * L)` on vectors vanishing at `0` and `Fin.last n`. -/
theorem matG_mul_matA_eq_neg_half_matM_mul_matL (n : ℕ) {v : Fin (n + 1) → ℝ}
    (hv0 : v 0 = 0) (hvn : v (Fin.last n) = 0) :
    (matG n * matA n) *ᵥ v = -((1 / 2 : ℝ) • ((matM n * matL n) *ᵥ v)) := by
  ext k
  have hsum : ((matG n * matA n + (1 / 2 : ℝ) • (matM n * matL n)) *ᵥ v) k = 0 := by
    simp only [mulVec, dotProduct, matG_mul_matA_add_half_matM_mul_matL_apply, sub_mul,
      Finset.sum_sub_distrib]
    have h1 : ∑ l : Fin (n + 1), (if k = Fin.last n ∧ l = 0 then (1 : ℝ) else 0) * v l = 0 :=
      Finset.sum_eq_zero fun l _ ↦ by by_cases hl : l = 0 <;> simp [hl, hv0]
    have h2 : ∑ l : Fin (n + 1), (if k = 0 ∧ l = Fin.last n then (1 : ℝ) else 0) * v l = 0 :=
      Finset.sum_eq_zero fun l _ ↦ by by_cases hl : l = Fin.last n <;> simp [hl, hvn]
    rw [h1, h2, sub_zero]
  rw [add_mulVec, smul_mulVec] at hsum
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply] at hsum ⊢; linarith

/-! ### 2. Two-dimensional cell-centered complex -/

/-- The unweighted 2D cell-centered divergence operator `[G ⊗ M, M ⊗ G]`. -/
def divHat2D (n : ℕ) :
    ((Fin n × Fin n) × Fin 2 → ℝ) →ₗ[ℝ] (Fin (n + 1) × Fin (n + 1) → ℝ) where
  toFun v p := ∑ i : Fin n, ∑ j : Fin n,
    (matG n p.1 i * matM n p.2 j * v ((i, j), 0) + matM n p.1 i * matG n p.2 j * v ((i, j), 1))
  map_add' u v := funext fun p ↦ by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; rw [add_add_add_comm]
  map_smul' c v := funext fun p ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Definitional expansion of `divHat2D`. -/
theorem divHat2D_def (n : ℕ) (v : (Fin n × Fin n) × Fin 2 → ℝ) (p : Fin (n + 1) × Fin (n + 1)) :
    divHat2D n v p = ∑ i : Fin n, ∑ j : Fin n,
      (matG n p.1 i * matM n p.2 j * v ((i, j), 0) +
        matM n p.1 i * matG n p.2 j * v ((i, j), 1)) := rfl

@[simp] theorem divHat2D_apply (n : ℕ) (v : (Fin n × Fin n) × Fin 2 → ℝ) (a b : Fin (n + 1)) :
    divHat2D n v (a, b) = ∑ i : Fin n, ∑ j : Fin n,
      (matG n a i * matM n b j * v ((i, j), 0) + matM n a i * matG n b j * v ((i, j), 1)) := rfl

/-- Space of zero-boundary 2D interior scalar potentials on an `n × n` grid. -/
abbrev Potential2D (n : ℕ) := Fin (n - 1) × Fin (n - 1) → ℝ

/-- Zero-extension of an interior 2D scalar potential to all grid vertices. -/
def extendPotential2D (n : ℕ) : Potential2D n →ₗ[ℝ] (Fin (n + 1) × Fin (n + 1) → ℝ) where
  toFun ψ p := extend1D n (fun a ↦ extend1D n (fun b ↦ ψ (a, b)) p.2) p.1
  map_add' _ _ := funext fun p ↦ by
    dsimp only [Pi.add_apply]; simp only [extend1D, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs <;> simp
  map_smul' _ _ := funext fun p ↦ by
    dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    simp only [extend1D, LinearMap.coe_mk, AddHom.coe_mk]; split_ifs <;> simp

@[simp] theorem extendPotential2D_zero_left (n : ℕ) (ψ : Potential2D n) (b : Fin (n + 1)) :
    extendPotential2D n ψ (0, b) = 0 := by simp [extendPotential2D, extend1D]
@[simp] theorem extendPotential2D_last_left (n : ℕ) (ψ : Potential2D n) (b : Fin (n + 1)) :
    extendPotential2D n ψ (Fin.last n, b) = 0 := by simp [extendPotential2D, extend1D]
@[simp] theorem extendPotential2D_zero_right (n : ℕ) (ψ : Potential2D n) (a : Fin (n + 1)) :
    extendPotential2D n ψ (a, 0) = 0 := by simp [extendPotential2D, extend1D]
@[simp] theorem extendPotential2D_last_right (n : ℕ) (ψ : Potential2D n) (a : Fin (n + 1)) :
    extendPotential2D n ψ (a, Fin.last n) = 0 := by simp [extendPotential2D, extend1D]
@[simp] theorem extendPotential2D_interior (n : ℕ) (ψ : Potential2D n) (a b : Fin (n - 1)) :
    extendPotential2D n ψ (⟨(a : ℕ) + 1, by omega⟩, ⟨(b : ℕ) + 1, by omega⟩) = ψ (a, b) := by
  change extend1D n (fun x ↦ extend1D n (fun y ↦ ψ (x, y)) ⟨(b : ℕ) + 1, by omega⟩)
    ⟨(a : ℕ) + 1, by omega⟩ = ψ (a, b)
  rw [extend1D_interior, extend1D_interior]

/-- Injectivity of the two-dimensional zero-boundary potential extension. -/
theorem extendPotential2D_injective (n : ℕ) : Function.Injective (extendPotential2D n) :=
  fun _ _ h ↦ by
    ext ⟨a, b⟩; simpa using congrFun h (⟨(a : ℕ) + 1, by omega⟩, ⟨(b : ℕ) + 1, by omega⟩)

/-- The 2D cell-centered discrete curl `K_h : Potential2D n →ₗ[ℝ] ((Fin n × Fin n) × Fin 2 → ℝ)`.
-/
noncomputable def curl2D (n : ℕ) (h : ℝ) :
    Potential2D n →ₗ[ℝ] ((Fin n × Fin n) × Fin 2 → ℝ) where
  toFun ψ q :=
    let ψExt := extendPotential2D n ψ; let i := q.1.1; let j := q.1.2
    if q.2 = 0 then
      (ψExt (i.castSucc, j.succ) + ψExt (i.succ, j.succ) -
        ψExt (i.castSucc, j.castSucc) - ψExt (i.succ, j.castSucc)) / (2 * h)
    else
      -(ψExt (i.succ, j.castSucc) + ψExt (i.succ, j.succ) -
        ψExt (i.castSucc, j.castSucc) - ψExt (i.castSucc, j.succ)) / (2 * h)
  map_add' _ _ := funext fun q ↦ by
    rcases q with ⟨⟨i, j⟩, d⟩; simp only [Pi.add_apply, map_add]; split_ifs <;> ring
  map_smul' _ _ := funext fun q ↦ by
    rcases q with ⟨⟨i, j⟩, d⟩
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, map_smul]; split_ifs <;> ring

@[simp] theorem curl2D_apply_zero (n : ℕ) (h : ℝ) (ψ : Potential2D n) (i j : Fin n) :
    curl2D n h ψ ((i, j), 0) = (extendPotential2D n ψ (i.castSucc, j.succ) +
      extendPotential2D n ψ (i.succ, j.succ) - extendPotential2D n ψ (i.castSucc, j.castSucc) -
      extendPotential2D n ψ (i.succ, j.castSucc)) / (2 * h) := rfl

@[simp] theorem curl2D_apply_one (n : ℕ) (h : ℝ) (ψ : Potential2D n) (i j : Fin n) :
    curl2D n h ψ ((i, j), 1) = -(extendPotential2D n ψ (i.succ, j.castSucc) +
      extendPotential2D n ψ (i.succ, j.succ) - extendPotential2D n ψ (i.castSucc, j.castSucc) -
      extendPotential2D n ψ (i.castSucc, j.succ)) / (2 * h) := by simp [curl2D]

private lemma sum_matG_add_sum_matM_eq_zero {n : ℕ} (h : Fin (n + 1) → ℝ)
    (h0 : h 0 = 0) (hn : h (Fin.last n) = 0) (a : Fin (n + 1)) :
    ∑ i : Fin n, (matG n a i * (h i.succ + h i.castSucc) +
      matM n a i * (h i.succ - h i.castSucc)) = 0 := by
  have hterm : ∀ i : Fin n, matG n a i * (h i.succ + h i.castSucc) +
      matM n a i * (h i.succ - h i.castSucc) =
      2 * ((if a = i.succ then h i.succ else 0) -
        (if a = i.castSucc then h i.castSucc else 0)) := fun i ↦ by
    have hne : i.succ ≠ i.castSucc := fun h' ↦ by have := congrArg Fin.val h'; simp at this
    simp only [matG_apply, matM_apply]
    by_cases h1 : a = i.succ <;> by_cases h2 : a = i.castSucc <;>
      simp [h1, h2, hne, hne.symm] <;> ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [fin_sum_succ_sub_castSucc (fun t ↦ if a = t then h t else 0)]
  by_cases ha_last : a = Fin.last n
  · subst ha_last; by_cases ha0 : Fin.last n = 0 <;> simp [ha0, hn]
  · by_cases ha0 : a = 0
    · subst ha0
      rw [ite_eq_right_iff.2 (fun h ↦ absurd h ha_last),
        ite_eq_left_iff.2 (fun h ↦ absurd rfl h), h0]
      ring
    · simp [ha_last, ha0]

/-- Bilinear `G` and `M` cancellation identity on functions vanishing along the boundary of an
`n × n` grid. -/
theorem sum_GM_MG_cancel {n : ℕ} (f : Fin (n + 1) → Fin (n + 1) → ℝ)
    (hf0l : ∀ s, f 0 s = 0) (hfnl : ∀ s, f (Fin.last n) s = 0)
    (hf0r : ∀ r, f r 0 = 0) (hfnr : ∀ r, f r (Fin.last n) = 0) (a b : Fin (n + 1)) :
    ∑ i : Fin n, ∑ j : Fin n,
      (matG n a i * matM n b j *
        (f i.castSucc j.succ + f i.succ j.succ - f i.castSucc j.castSucc - f i.succ j.castSucc) -
       matM n a i * matG n b j *
        (f i.succ j.castSucc + f i.succ j.succ - f i.castSucc j.castSucc - f i.castSucc j.succ)) =
      0 := by
  have hi_flip : ∀ j : Fin n, ∑ i : Fin n, matG n a i * ((f i.succ j.succ - f i.succ j.castSucc) +
      (f i.castSucc j.succ - f i.castSucc j.castSucc)) = - ∑ i : Fin n, matM n a i *
      ((f i.succ j.succ - f i.succ j.castSucc) - (f i.castSucc j.succ - f i.castSucc j.castSucc)) :=
    fun j ↦ by
      have hz := sum_matG_add_sum_matM_eq_zero (fun r ↦ f r j.succ - f r j.castSucc)
        (by simp [hf0l]) (by simp [hfnl]) a
      rw [Finset.sum_add_distrib] at hz; linarith
  have hj_flip : ∀ i : Fin n, ∑ j : Fin n, matM n b j * ((f i.succ j.succ - f i.castSucc j.succ) -
      (f i.succ j.castSucc - f i.castSucc j.castSucc)) = - ∑ j : Fin n, matG n b j *
      ((f i.succ j.succ - f i.castSucc j.succ) + (f i.succ j.castSucc - f i.castSucc j.castSucc)) :=
    fun i ↦ by
      have hz := sum_matG_add_sum_matM_eq_zero (fun s ↦ f i.succ s - f i.castSucc s)
        (by simp [hf0r]) (by simp [hfnr]) b
      rw [Finset.sum_add_distrib] at hz; linarith
  have ht1 : ∑ i : Fin n, ∑ j : Fin n, matG n a i * matM n b j * (f i.castSucc j.succ +
      f i.succ j.succ - f i.castSucc j.castSucc - f i.succ j.castSucc) = ∑ j : Fin n, matM n b j *
      ∑ i : Fin n, matG n a i * ((f i.succ j.succ - f i.succ j.castSucc) +
        (f i.castSucc j.succ - f i.castSucc j.castSucc)) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have ht2 : ∑ i : Fin n, ∑ j : Fin n, matM n a i * matG n b j * (f i.succ j.castSucc +
      f i.succ j.succ - f i.castSucc j.castSucc - f i.castSucc j.succ) = ∑ i : Fin n, matM n a i *
      ∑ j : Fin n, matG n b j * ((f i.succ j.succ - f i.castSucc j.succ) +
        (f i.succ j.castSucc - f i.castSucc j.castSucc)) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hsub : ∑ i : Fin n, ∑ j : Fin n, (matG n a i * matM n b j * (f i.castSucc j.succ +
      f i.succ j.succ - f i.castSucc j.castSucc - f i.succ j.castSucc) - matM n a i * matG n b j *
      (f i.succ j.castSucc + f i.succ j.succ - f i.castSucc j.castSucc - f i.castSucc j.succ)) =
      (∑ i, ∑ j, matG n a i * matM n b j * (f i.castSucc j.succ + f i.succ j.succ -
        f i.castSucc j.castSucc - f i.succ j.castSucc)) -
      (∑ i, ∑ j, matM n a i * matG n b j * (f i.succ j.castSucc + f i.succ j.succ -
        f i.castSucc j.castSucc - f i.castSucc j.succ)) := by simp_rw [Finset.sum_sub_distrib]
  rw [hsub, ht1, ht2]; simp_rw [hi_flip, mul_neg, Finset.sum_neg_distrib]
  have hswap : ∑ j : Fin n, matM n b j * ∑ i : Fin n, matM n a i *
        ((f i.succ j.succ - f i.succ j.castSucc) -
          (f i.castSucc j.succ - f i.castSucc j.castSucc)) =
      ∑ i : Fin n, matM n a i * ∑ j : Fin n, matM n b j *
        ((f i.succ j.succ - f i.castSucc j.succ) -
          (f i.succ j.castSucc - f i.castSucc j.castSucc)) := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hswap]; simp_rw [hj_flip, mul_neg, Finset.sum_neg_distrib]; ring

/-- Exact complex property `D̂_h K_h = 0` in 2D. -/
theorem divHat2D_comp_curl2D (n : ℕ) (h : ℝ) : (divHat2D n).comp (curl2D n h) = 0 := by
  refine LinearMap.ext fun ψ ↦ funext fun p ↦ ?_; rcases p with ⟨a, b⟩
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply, divHat2D_apply,
    curl2D_apply_zero, curl2D_apply_one]
  have hz := sum_GM_MG_cancel (fun r s ↦ extendPotential2D n ψ (r, s))
    (fun s ↦ extendPotential2D_zero_left n ψ s) (fun s ↦ extendPotential2D_last_left n ψ s)
    (fun r ↦ extendPotential2D_zero_right n ψ r) (fun r ↦ extendPotential2D_last_right n ψ r) a b
  rw [show ∑ i : Fin n, ∑ j : Fin n,
        (matG n a i * matM n b j * ((extendPotential2D n ψ (i.castSucc, j.succ) +
            extendPotential2D n ψ (i.succ, j.succ) -
            extendPotential2D n ψ (i.castSucc, j.castSucc) -
            extendPotential2D n ψ (i.succ, j.castSucc)) / (2 * h)) +
          matM n a i * matG n b j * (-(extendPotential2D n ψ (i.succ, j.castSucc) +
            extendPotential2D n ψ (i.succ, j.succ) -
            extendPotential2D n ψ (i.castSucc, j.castSucc) -
            extendPotential2D n ψ (i.castSucc, j.succ)) / (2 * h))) =
      (2 * h)⁻¹ * ∑ i : Fin n, ∑ j : Fin n,
        (matG n a i * matM n b j * (extendPotential2D n ψ (i.castSucc, j.succ) +
            extendPotential2D n ψ (i.succ, j.succ) -
            extendPotential2D n ψ (i.castSucc, j.castSucc) -
            extendPotential2D n ψ (i.succ, j.castSucc)) -
          matM n a i * matG n b j * (extendPotential2D n ψ (i.succ, j.castSucc) +
            extendPotential2D n ψ (i.succ, j.succ) -
            extendPotential2D n ψ (i.castSucc, j.castSucc) -
            extendPotential2D n ψ (i.castSucc, j.succ))) by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring, hz, mul_zero]

/-- Injectivity of `curl2D n h` on zero-boundary 2D potentials when `h ≠ 0`. -/
theorem curl2D_injective (n : ℕ) {h : ℝ} (hh : h ≠ 0) : Function.Injective (curl2D n h) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro ψ hcurl; rw [LinearMap.mem_ker] at hcurl
  have h2h : 2 * h ≠ 0 := mul_ne_zero two_ne_zero hh
  have hdiag : ∀ i j : Fin n, extendPotential2D n ψ (i.succ, j.succ) =
      extendPotential2D n ψ (i.castSucc, j.castSucc) := fun i j ↦ by
    have h0 := congrFun hcurl ((i, j), 0); have h1 := congrFun hcurl ((i, j), 1)
    simp only [curl2D_apply_zero, curl2D_apply_one, Pi.zero_apply, div_eq_zero_iff, h2h,
      or_false] at h0 h1; linarith
  have hzero : ∀ a (ha : a < n + 1) b (hb : b < n + 1),
      extendPotential2D n ψ (⟨a, ha⟩, ⟨b, hb⟩) = 0 := fun a ↦ by
    induction a with
    | zero => intro _ b hb; exact extendPotential2D_zero_left n ψ ⟨b, hb⟩
    | succ a ih =>
      intro ha b hb; cases b with
      | zero => exact extendPotential2D_zero_right n ψ ⟨a + 1, ha⟩
      | succ b =>
        have hd := hdiag ⟨a, by omega⟩ ⟨b, by omega⟩
        change extendPotential2D n ψ (⟨a + 1, ha⟩, ⟨b + 1, hb⟩) =
          extendPotential2D n ψ (⟨a, by omega⟩, ⟨b, by omega⟩) at hd
        rw [hd]; exact ih (by omega) b (by omega)
  apply extendPotential2D_injective n; ext ⟨a, b⟩
  rw [map_zero, Pi.zero_apply]; exact hzero a.val a.isLt b.val b.isLt

private def divHat2DMat (n : ℕ) :
    Matrix (Fin (n + 1) × Fin (n + 1)) ((Fin n × Fin n) × Fin 2) ℝ :=
  Matrix.of fun p q ↦
    if q.2 = 0 then matG n p.1 q.1.1 * matM n p.2 q.1.2 else matM n p.1 q.1.1 * matG n p.2 q.1.2

private lemma divHat2DMat_mulVecLin (n : ℕ) : (divHat2DMat n).mulVecLin = divHat2D n := by
  refine LinearMap.ext fun v ↦ funext fun p ↦ ?_; rcases p with ⟨a, b⟩
  simp [mulVec, dotProduct, divHat2DMat, Fintype.sum_prod_type, Fin.sum_univ_two]

private lemma divHat2DMat_transpose_apply (n : ℕ) (w : Fin (n + 1) × Fin (n + 1) → ℝ)
    (i j : Fin n) :
    ((divHat2DMat n)ᵀ *ᵥ w) ((i, j), 0) = (w (i.succ, j.succ) + w (i.succ, j.castSucc)) -
      (w (i.castSucc, j.succ) + w (i.castSucc, j.castSucc)) ∧
    ((divHat2DMat n)ᵀ *ᵥ w) ((i, j), 1) = (w (i.succ, j.succ) + w (i.castSucc, j.succ)) -
      (w (i.succ, j.castSucc) + w (i.castSucc, j.castSucc)) := by
  refine ⟨?_, ?_⟩
  · simp only [mulVec, dotProduct, transpose_apply, divHat2DMat, Matrix.of_apply, ↓reduceIte,
      Fintype.sum_prod_type]
    have hi : ∀ a, ∑ b, matG n a i * matM n b j * w (a, b) =
        matG n a i * (w (a, j.succ) + w (a, j.castSucc)) := fun a ↦ by
      simp_rw [mul_assoc, ← Finset.mul_sum]
      exact congrArg (matG n a i * ·) (matM_transpose_mulVec_apply n (fun b ↦ w (a, b)) j)
    simp_rw [hi]; exact matG_transpose_mulVec_apply n (fun a ↦ w (a, j.succ) + w (a, j.castSucc)) i
  · simp only [mulVec, dotProduct, transpose_apply, divHat2DMat, Matrix.of_apply,
      Fin.one_eq_zero_iff, Nat.succ_ne_self, ↓reduceIte, Fintype.sum_prod_type]
    have hi : ∀ a, ∑ b, matM n a i * matG n b j * w (a, b) =
        matM n a i * (w (a, j.succ) - w (a, j.castSucc)) := fun a ↦ by
      simp_rw [mul_assoc, ← Finset.mul_sum]
      exact congrArg (matM n a i * ·) (matG_transpose_mulVec_apply n (fun b ↦ w (a, b)) j)
    simp_rw [hi]
    have h := matM_transpose_mulVec_apply n (fun a ↦ w (a, j.succ) - w (a, j.castSucc)) i
    change ∑ x, matM n x i * (w (x, j.succ) - w (x, j.castSucc)) = _ at h; rw [h]; ring

private lemma finrank_ker_divHat2DMat_transpose_le {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank ℝ (LinearMap.ker (divHat2DMat n)ᵀ.mulVecLin) ≤ 2 := by
  have hn1 : 1 < n + 1 := by omega
  let proj : LinearMap.ker (divHat2DMat n)ᵀ.mulVecLin →ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun w ↦ (w.1 (0, 0), w.1 (⟨1, hn1⟩, 0)), map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective proj := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; rintro ⟨w, hw⟩ h0
    rw [LinearMap.mem_ker] at hw h0
    have hw00 : w (⟨0, by omega⟩, ⟨0, by omega⟩) = 0 := congrArg Prod.fst h0
    have hw10 : w (⟨1, hn1⟩, ⟨0, by omega⟩) = 0 := congrArg Prod.snd h0
    have hsteps : ∀ i j (hi : i < n) (hj : j < n),
        w (⟨i + 1, by omega⟩, ⟨j + 1, by omega⟩) = w (⟨i, by omega⟩, ⟨j, by omega⟩) ∧
        w (⟨i + 1, by omega⟩, ⟨j, by omega⟩) = w (⟨i, by omega⟩, ⟨j + 1, by omega⟩) :=
      fun i j hi hj ↦ by
        obtain ⟨e0, e1⟩ := divHat2DMat_transpose_apply n w ⟨i, hi⟩ ⟨j, hj⟩
        have ha0 : ((divHat2DMat n)ᵀ *ᵥ w) ((⟨i, hi⟩, ⟨j, hj⟩), 0) = 0 :=
          congrFun hw ((⟨i, hi⟩, ⟨j, hj⟩), 0)
        have ha1 : ((divHat2DMat n)ᵀ *ᵥ w) ((⟨i, hi⟩, ⟨j, hj⟩), 1) = 0 :=
          congrFun hw ((⟨i, hi⟩, ⟨j, hj⟩), 1)
        rw [e0] at ha0; rw [e1] at ha1
        simp only [Fin.succ_mk, Fin.castSucc_mk] at ha0 ha1
        exact ⟨by linarith, by linarith⟩
    have hcol : ∀ b (hb : b < n + 1),
        w (⟨0, by omega⟩, ⟨b, hb⟩) = 0 ∧ w (⟨1, hn1⟩, ⟨b, hb⟩) = 0 := fun b ↦ by
      induction b with | zero => intro _; exact ⟨hw00, hw10⟩ | succ b ih =>
        intro hb; obtain ⟨ih0, ih1⟩ := ih (by omega)
        obtain ⟨hc, ha⟩ := hsteps 0 b hn (by omega)
        exact ⟨ha.symm.trans ih1, hc.trans ih0⟩
    have hrow : ∀ a (ha : a < n + 1) b (hb : b < n + 1), w (⟨a, ha⟩, ⟨b, hb⟩) = 0 := fun a ↦ by
      induction a with | zero => intro _ b hb; exact (hcol b hb).1 | succ a ih =>
        intro ha b hb; cases b with
        | zero => rw [(hsteps a 0 (by omega) hn).2]; exact ih (by omega) 1 hn1
        | succ b => rw [(hsteps a b (by omega) (by omega)).1]; exact ih (by omega) b (by omega)
    ext ⟨a, b⟩; exact hrow a.val a.isLt b.val b.isLt
  calc Module.finrank ℝ (LinearMap.ker (divHat2DMat n)ᵀ.mulVecLin) ≤ Module.finrank ℝ (ℝ × ℝ) :=
        LinearMap.finrank_le_finrank_of_injective hinj
    _ = 2 := by rw [Module.finrank_prod, finrank_self]

/-- For `1 ≤ n`, the kernel of the two-dimensional unweighted divergence `divHat2D n` has
dimension `(n - 1)^2`. -/
theorem finrank_ker_divHat2D {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank ℝ (LinearMap.ker (divHat2D n)) = (n - 1) ^ 2 := by
  have hle_curl : LinearMap.range (curl2D n 1) ≤ LinearMap.ker (divHat2D n) := by
    rintro v ⟨ψ, rfl⟩
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, divHat2D_comp_curl2D, LinearMap.zero_apply]
  have hlower : (n - 1) ^ 2 ≤ Module.finrank ℝ (LinearMap.ker (divHat2D n)) := by
    have hdim : Module.finrank ℝ (LinearMap.range (curl2D n 1)) = (n - 1) ^ 2 := by
      rw [LinearMap.finrank_range_of_inj (curl2D_injective n one_ne_zero), Module.finrank_pi,
        Fintype.card_prod, Fintype.card_fin, sq]
    rw [← hdim]; exact Submodule.finrank_mono hle_curl
  have hrk := LinearMap.finrank_range_add_finrank_ker (divHat2D n)
  have hrkAdj := LinearMap.finrank_range_add_finrank_ker (divHat2DMat n)ᵀ.mulVecLin
  have htr : Module.finrank ℝ (LinearMap.range (divHat2D n)) =
      Module.finrank ℝ (LinearMap.range (divHat2DMat n)ᵀ.mulVecLin) := by
    rw [← divHat2DMat_mulVecLin]; exact (Matrix.rank_transpose (divHat2DMat n)).symm
  rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin] at hrk
  rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin] at hrkAdj
  have hAdj := finrank_ker_divHat2DMat_transpose_le hn
  cases n with | zero => omega | succ k =>
    simp only [Nat.add_sub_cancel, sq] at hlower hrk hrkAdj ⊢
    have hsq : 2 * ((k + 1) * (k + 1)) + 2 = (k + 1 + 1) * (k + 1 + 1) + k * k := by ring
    omega

/-- Exactness `range(curl2D n h) = ker(divHat2D n)` in two dimensions for `1 ≤ n` and `h ≠ 0`. -/
theorem range_curl2D_eq_ker_divHat2D {n : ℕ} (hn : 1 ≤ n) {h : ℝ} (hh : h ≠ 0) :
    LinearMap.range (curl2D n h) = LinearMap.ker (divHat2D n) := by
  have hle : LinearMap.range (curl2D n h) ≤ LinearMap.ker (divHat2D n) := by
    rintro v ⟨ψ, rfl⟩
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, divHat2D_comp_curl2D, LinearMap.zero_apply]
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  rw [LinearMap.finrank_range_of_inj (curl2D_injective n hh), Module.finrank_pi,
    Fintype.card_prod, Fintype.card_fin, ← sq, finrank_ker_divHat2D hn]


end Papers.arxiv_2609_38871
