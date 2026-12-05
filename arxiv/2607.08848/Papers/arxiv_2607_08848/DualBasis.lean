module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Hofmann, Thomas F. Eibert,
   Francesco P. Andriulli, and Simon B. Adrian, "An Explicit Higher-Order Dual Basis for a
   Multiplicatively Calderón Preconditioned Electric Field Integral Equation",
   arXiv:2607.08848 (v1), https://arxiv.org/abs/2607.08848v1. Original paper copyright (c) 2026
   the authors, retained under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/);
   legal code and Section 5 disclaimer of warranties (work provided without warranties):
   https://creativecommons.org/licenses/by/4.0/legalcode. Modifications: mathematical
   statements, constructions, and proofs formalized in Lean 4; no endorsement by the original
   authors or copyright holders is implied. See README.md. -/

public import Papers.arxiv_2607_08848.PrimalBasis
public import Papers.arxiv_2607_08848.KnotRefinement

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Explicit Higher-Order Interior and Open-Surface Dual B-Spline Basis

Formalizes Section III.B (Interior Dual Basis, 9-loop Greville-vertex solenoidality, and
Open-Surface Boundary Dual Basis, `\eqref{dualAll}` and `\eqref{dualOpen}`) of Hofmann, Eibert,
Andriulli, and Adrian (`arXiv:2607.08848v1`):

1. **Interior dual basis (`dualLongWeight`, `stencilWeight`, `interiorDualBasisU`,
   `interiorDualBasisV`, `interiorDualBasis`, `dualRefinedMatrixInterior`)**: explicit 6-term
   sparse linear combinations of `refinedBasis` with weights `{1, 1/2}`, matrix-vector expansion,
   exact 6-entry row support (`card_support_dualRefinedMatrixInterior`), pointwise divergence
   agreement (`deriv_interiorDualBasis_eq_interiorDualBasisDiv`), zero net charge over `[0, 1]^2`
   (`integral_interiorDualBasisDiv_eq_zero`), and 9-loop Greville-vertex solenoidality with weights
   `{2, 1, 1/2}` (`interiorDualBasis_greville_loop_eq_nine_refinedLocalLoops`,
   `interiorDualBasisDiv_greville_loop_eq_zero`).
2. **Open-surface dual basis (`openDualLongWeight`, `openDualBasisU`, `openDualBasisV`,
   `openDualBasis`, `dualRefinedMatrixOpen`)**: promotion of boundary half-splines to weight `1`
   instead of `1/2`, matrix-vector expansion, pointwise divergence agreement, and exact pointwise
   and net-charge solenoidality of the 3-dual-function boundary edge loop and 2-dual-function
   boundary corner loop.

## Main declarations

* `Papers.arxiv_2607_08848.dualLongWeight`, `Papers.arxiv_2607_08848.openDualLongWeight`,
  `Papers.arxiv_2607_08848.stencilWeight`
* `Papers.arxiv_2607_08848.interiorDualBasisU`, `Papers.arxiv_2607_08848.interiorDualBasisV`,
  `Papers.arxiv_2607_08848.interiorDualBasis`,
  `Papers.arxiv_2607_08848.dualRefinedMatrixInterior`,
  `Papers.arxiv_2607_08848.interiorDualBasis_eq_sum_dualRefinedMatrixInterior`,
  `Papers.arxiv_2607_08848.card_support_dualRefinedMatrixInterior`,
  `Papers.arxiv_2607_08848.interiorDualDivU`, `Papers.arxiv_2607_08848.interiorDualDivV`,
  `Papers.arxiv_2607_08848.interiorDualBasisDiv`,
  `Papers.arxiv_2607_08848.deriv_interiorDualBasis_eq_interiorDualBasisDiv`,
  `Papers.arxiv_2607_08848.integral_interiorDualBasisDiv_eq_zero`
* `Papers.arxiv_2607_08848.refinedLocalLoop`,
  `Papers.arxiv_2607_08848.interiorDualBasis_greville_loop_eq_nine_refinedLocalLoops`,
  `Papers.arxiv_2607_08848.interiorDualBasisDiv_greville_loop_eq_zero`
* `Papers.arxiv_2607_08848.openDualBasisU`, `Papers.arxiv_2607_08848.openDualBasisV`,
  `Papers.arxiv_2607_08848.openDualBasis`, `Papers.arxiv_2607_08848.dualRefinedMatrixOpen`,
  `Papers.arxiv_2607_08848.openDualBasisDiv`,
  `Papers.arxiv_2607_08848.deriv_openDualBasis_eq_openDualBasisDiv`,
  `Papers.arxiv_2607_08848.openDualBasisDiv_boundary_edge_loop_eq_zero`,
  `Papers.arxiv_2607_08848.openDualBasisDiv_boundary_corner_loop_eq_zero`

## Source correspondence & errata

* `main.tex`, Section III.B (`\eqref{dualAll}`–`\eqref{dualOpen}`).
  Source discrepancies: None.
-/

@[expose] public section

open Finset Matrix MeasureTheory
open scoped BigOperators Matrix

namespace Papers.arxiv_2607_08848

/-! ### 1. Interior Dual Basis and 9-Loop Greville Vertex Solenoidality -/

/-- Interior 3-point longitudinal dual stencil weight `(1/2, 1, 1/2)` at `t ∈ {2*j, 2*j + 1,
2*j + 2}` for `N` primal splines. -/
noncomputable def dualLongWeight (_N j t : ℕ) : ℝ :=
  if t = 2 * j ∨ t = 2 * j + 2 then (1 / 2 : ℝ) else if t = 2 * j + 1 then 1 else 0
@[simp, grind =] theorem dualLongWeight_apply (N j t : ℕ) : dualLongWeight N j t =
    if t = 2 * j ∨ t = 2 * j + 2 then (1 / 2 : ℝ) else if t = 2 * j + 1 then 1 else 0 := rfl
theorem dualLongWeight_two_mul (N j : ℕ) :
    dualLongWeight N j (2 * j) = 1 / 2 := by simp
theorem dualLongWeight_two_mul_add_one (N j : ℕ) :
    dualLongWeight N j (2 * j + 1) = 1 := by simp
theorem dualLongWeight_two_mul_add_two (N j : ℕ) :
    dualLongWeight N j (2 * j + 2) = 1 / 2 := by simp
theorem dualLongWeight_eq_zero_of_notMem {N j t : ℕ}
    (ht : t ≠ 2 * j ∧ t ≠ 2 * j + 1 ∧ t ≠ 2 * j + 2) : dualLongWeight N j t = 0 := by
  rw [dualLongWeight_apply, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Open-surface longitudinal dual stencil weight promoting boundary half-splines `t = 0` and
`t = 2 * N - 2` to weight `1` instead of `1/2`. -/
noncomputable def openDualLongWeight (N j t : ℕ) : ℝ :=
  if (t = 2 * j ∨ t = 2 * j + 2) ∧ (t = 0 ∨ t = 2 * N - 2) then 1 else dualLongWeight N j t
@[simp, grind =] theorem openDualLongWeight_apply (N j t : ℕ) : openDualLongWeight N j t =
    if (t = 2 * j ∨ t = 2 * j + 2) ∧ (t = 0 ∨ t = 2 * N - 2) then 1 else dualLongWeight N j t := rfl
theorem openDualLongWeight_eq_dualLongWeight_of_interior {N j t : ℕ} (hj1 : 1 ≤ j)
    (hj2 : j + 3 ≤ N) : openDualLongWeight N j t = dualLongWeight N j t := by
  rw [openDualLongWeight_apply]; split_ifs with h
  · exfalso; rcases h with ⟨h1 | h1, h2 | h2⟩ <;> omega
  · rfl
theorem openDualLongWeight_eq_zero_of_notMem {N j t : ℕ}
    (ht : t ≠ 2 * j ∧ t ≠ 2 * j + 1 ∧ t ≠ 2 * j + 2) : openDualLongWeight N j t = 0 := by
  rw [openDualLongWeight_apply, ite_eq_right (by omega), dualLongWeight_eq_zero_of_notMem ht]
theorem openDualLongWeight_zero_zero (N : ℕ) :
    openDualLongWeight N 0 0 = 1 := by simp
theorem openDualLongWeight_zero_one (N : ℕ) :
    openDualLongWeight N 0 1 = 1 := by simp
private lemma openDualLongWeight_zero_two {N : ℕ} (hN : 3 ≤ N) :
    openDualLongWeight N 0 2 = 1 / 2 := by
  rw [openDualLongWeight_apply, ite_eq_right (by omega), dualLongWeight_apply]; simp

/-- 3-point stencil weight `(1/2, 1, 1/2)` indexed by `σ : Fin 3`. -/
noncomputable def stencilWeight (σ : Fin 3) : ℝ := if σ.val = 1 then 1 else (1 / 2 : ℝ)
@[simp, grind =] theorem stencilWeight_apply (σ : Fin 3) :
    stencilWeight σ = if σ.val = 1 then 1 else (1 / 2 : ℝ) := rfl
theorem stencilWeight_zero : stencilWeight ⟨0, by decide⟩ = 1 / 2 := rfl
theorem stencilWeight_one : stencilWeight ⟨1, by decide⟩ = 1 := rfl
theorem stencilWeight_two : stencilWeight ⟨2, by decide⟩ = 1 / 2 := rfl
theorem dualLongWeight_two_mul_add_fin (N j : ℕ) (σ : Fin 3) :
    dualLongWeight N j (2 * j + σ.val) = stencilWeight σ := by fin_cases σ <;> simp

/-- `$v$`-directed interior dual basis function dual to `primalBasis (.uDir i j)`. -/
noncomputable def interiorDualBasisU (kbarU kbarV : ℕ → ℝ) (pu pv _Nv i j : ℕ)
    (uv : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ∑ σ : Fin 2, ∑ τ : Fin 3,
    stencilWeight τ • primalBasisV kbarU kbarV pu pv (2 * i + 2 + σ.val) (2 * j + τ.val) uv
theorem interiorDualBasisU_def (kbarU kbarV : ℕ → ℝ) (pu pv Nv i j : ℕ) (uv : Fin 2 → ℝ) :
    interiorDualBasisU kbarU kbarV pu pv Nv i j uv = ∑ σ : Fin 2, ∑ τ : Fin 3,
      stencilWeight τ • primalBasisV kbarU kbarV pu pv (2 * i + 2 + σ.val) (2 * j + τ.val) uv := rfl

/-- `$u$`-directed interior dual basis function dual to `primalBasis (.vDir i j)`. -/
noncomputable def interiorDualBasisV (kbarU kbarV : ℕ → ℝ) (pu pv _Nu i j : ℕ)
    (uv : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ∑ σ : Fin 3, ∑ τ : Fin 2,
    stencilWeight σ • primalBasisU kbarU kbarV pu pv (2 * i + σ.val) (2 * j + 2 + τ.val) uv
theorem interiorDualBasisV_def (kbarU kbarV : ℕ → ℝ) (pu pv Nu i j : ℕ) (uv : Fin 2 → ℝ) :
    interiorDualBasisV kbarU kbarV pu pv Nu i j uv = ∑ σ : Fin 3, ∑ τ : Fin 2,
      stencilWeight σ • primalBasisU kbarU kbarV pu pv (2 * i + σ.val) (2 * j + 2 + τ.val) uv := rfl

/-- Interior higher-order dual basis family `d ↦ \tilde{\mathbf{f}}_d` (`\eqref{dualAll}`). -/
noncomputable def interiorDualBasis (kbarU kbarV : ℕ → ℝ) (pu pv : ℕ) {Nu Nv : ℕ}
    (d : PrimalDof Nu Nv) (uv : Fin 2 → ℝ) : Fin 2 → ℝ := match d with
  | .uDir i j => interiorDualBasisU kbarU kbarV pu pv Nv i.val j.val uv
  | .vDir i j => interiorDualBasisV kbarU kbarV pu pv Nu i.val j.val uv
theorem interiorDualBasis_def (kbarU kbarV : ℕ → ℝ) (pu pv : ℕ) {Nu Nv : ℕ}
    (d : PrimalDof Nu Nv) (uv : Fin 2 → ℝ) :
    interiorDualBasis kbarU kbarV pu pv d uv = match d with
      | .uDir i j => interiorDualBasisU kbarU kbarV pu pv Nv i.val j.val uv
      | .vDir i j => interiorDualBasisV kbarU kbarV pu pv Nu i.val j.val uv := rfl
@[simp, grind =] theorem interiorDualBasis_uDir (kbarU kbarV : ℕ → ℝ) (pu pv : ℕ) {Nu Nv : ℕ}
    (i : Fin (Nu - 2)) (j : Fin (Nv - 1)) (uv : Fin 2 → ℝ) :
    interiorDualBasis kbarU kbarV pu pv (.uDir i j) uv =
      interiorDualBasisU kbarU kbarV pu pv Nv i.val j.val uv := rfl
@[simp, grind =] theorem interiorDualBasis_vDir (kbarU kbarV : ℕ → ℝ) (pu pv : ℕ) {Nu Nv : ℕ}
    (i : Fin (Nu - 1)) (j : Fin (Nv - 2)) (uv : Fin 2 → ℝ) :
    interiorDualBasis kbarU kbarV pu pv (.vDir i j) uv =
      interiorDualBasisV kbarU kbarV pu pv Nu i.val j.val uv := rfl

/-- Sparse interior dual-to-refined coefficient matrix `\mathbf{B}_{\mathrm{int}}` relating
`interiorDualBasis` to `refinedBasis`. -/
noncomputable def dualRefinedMatrixInterior (Nu Nv : ℕ) :
    Matrix (PrimalDof Nu Nv) (RefinedDof (refinedBasisCount Nu) (refinedBasisCount Nv)) ℝ :=
  Matrix.of fun d r ↦ match d, r with
    | .uDir i j, .vDir s t =>
        if s.val = 2 * i.val + 1 ∨ s.val = 2 * i.val + 2 then dualLongWeight Nv j.val t.val else 0
    | .vDir i j, .uDir s t =>
        if t.val = 2 * j.val + 1 ∨ t.val = 2 * j.val + 2 then dualLongWeight Nu i.val s.val else 0
    | _, _ => 0
theorem dualRefinedMatrixInterior_def (Nu Nv : ℕ) (d : PrimalDof Nu Nv)
    (r : RefinedDof (refinedBasisCount Nu) (refinedBasisCount Nv)) :
    dualRefinedMatrixInterior Nu Nv d r = match d, r with
      | .uDir i j, .vDir s t =>
          if s.val = 2 * i.val + 1 ∨ s.val = 2 * i.val + 2 then dualLongWeight Nv j.val t.val else 0
      | .vDir i j, .uDir s t =>
          if t.val = 2 * j.val + 1 ∨ t.val = 2 * j.val + 2 then dualLongWeight Nu i.val s.val else 0
      | _, _ => 0 := rfl

private lemma sum_fin_two_of_ne {n : ℕ} {E : Type*} [AddCommMonoid E] (f : Fin n → E)
    {a0 a1 : Fin n} (hne : a0 ≠ a1) (hzero : ∀ s : Fin n, s ≠ a0 ∧ s ≠ a1 → f s = 0) :
    ∑ s : Fin n, f s = f a0 + f a1 := by
  rw [← Finset.sum_subset (Finset.subset_univ ({a0, a1} : Finset (Fin n))) fun s _ hs ↦ by
      rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hs; exact hzero s hs,
    Finset.sum_pair hne]

private lemma sum_fin_three_of_ne {n : ℕ} {E : Type*} [AddCommMonoid E] (f : Fin n → E)
    {a0 a1 a2 : Fin n} (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h12 : a1 ≠ a2)
    (hzero : ∀ s : Fin n, s ≠ a0 ∧ s ≠ a1 ∧ s ≠ a2 → f s = 0) :
    ∑ s : Fin n, f s = f a0 + f a1 + f a2 := by
  rw [← Finset.sum_subset (Finset.subset_univ ({a0, a1, a2} : Finset (Fin n))) fun s _ hs ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs; exact hzero s hs,
    Finset.sum_insert
      (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h01, h02⟩),
    Finset.sum_pair h12, add_assoc]

private lemma sum_three_stencil {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (w : ℕ → ℝ) (hw : ∀ t, t ≠ 2 * n ∧ t ≠ 2 * n + 1 ∧ t ≠ 2 * n + 2 → w t = 0)
    (m : ℕ) (hm : 2 * n + 2 < m) (f : Fin m → E) :
    (∑ t : Fin m, w t.val • f t) =
      ∑ τ : Fin 3, w (2 * n + τ.val) • f ⟨2 * n + τ.val, by omega⟩ := by
  let t0 : Fin m := ⟨2 * n, by omega⟩; let t1 : Fin m := ⟨2 * n + 1, by omega⟩
  let t2 : Fin m := ⟨2 * n + 2, by omega⟩
  rw [sum_fin_three_of_ne _ (a0 := t0) (a1 := t1) (a2 := t2)
      (fun h ↦ by have := congrArg Fin.val h; dsimp [t0, t1] at this; omega)
      (fun h ↦ by have := congrArg Fin.val h; dsimp [t0, t2] at this; omega)
      (fun h ↦ by have := congrArg Fin.val h; dsimp [t1, t2] at this; omega)
      fun t ht ↦ by rw [hw t.val ⟨fun h ↦ ht.1 (Fin.ext h), fun h ↦ ht.2.1 (Fin.ext h),
        fun h ↦ ht.2.2 (Fin.ext h)⟩, zero_smul], Fin.sum_univ_three]
  simp only [t0, t1, t2, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.add_zero]

private lemma sum_six_uDir_helper {Nu Nv : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (i : Fin (Nu - 2)) (j : Fin (Nv - 1)) (w : ℕ → ℕ → ℝ)
    (hw : ∀ t, t ≠ 2 * j.val ∧ t ≠ 2 * j.val + 1 ∧ t ≠ 2 * j.val + 2 → w j.val t = 0)
    (g : RefinedDof (refinedBasisCount Nu) (refinedBasisCount Nv) → E) :
    (∑ r : RefinedDof (refinedBasisCount Nu) (refinedBasisCount Nv),
      (match r with
        | .uDir _ _ => (0 : ℝ)
        | .vDir s t => if s.val = 2 * i.val + 1 ∨ s.val = 2 * i.val + 2 then w j.val t.val else 0) •
        g r) =
      ∑ σ : Fin 2, ∑ τ : Fin 3, w j.val (2 * j.val + τ.val) •
        g (.vDir ⟨2 * i.val + 1 + σ.val, by have := i.isLt; rw [refinedBasisCount_def]; omega⟩
          ⟨2 * j.val + τ.val, by have := j.isLt; rw [refinedBasisCount_def]; omega⟩) := by
  have hi := i.isLt; have hj := j.isLt
  have hNu : refinedBasisCount Nu - 1 = 2 * Nu - 2 := refinedCurryCount_eq_two_mul_sub_two Nu
  have hNv : refinedBasisCount Nv = 2 * Nv - 1 := refinedBasisCount_apply Nv
  rw [RefinedDof.sum_univ]; simp only [zero_smul, Finset.sum_const_zero, zero_add]
  let s0 : Fin (refinedBasisCount Nu - 1) := ⟨2 * i.val + 1, by omega⟩
  let s1 : Fin (refinedBasisCount Nu - 1) := ⟨2 * i.val + 2, by omega⟩
  rw [sum_fin_two_of_ne (a0 := s0) (a1 := s1) _
      (fun h ↦ by have := congrArg Fin.val h; dsimp [s0, s1] at this; omega)
      fun s hs ↦ by simp [show s.val ≠ 2 * i.val + 1 from fun h ↦ hs.1 (Fin.ext h),
        show s.val ≠ 2 * i.val + 2 from fun h ↦ hs.2 (Fin.ext h)], Fin.sum_univ_two]
  have inner_eq (s : Fin (refinedBasisCount Nu - 1))
      (hs : s.val = 2 * i.val + 1 ∨ s.val = 2 * i.val + 2) :
      (∑ t : Fin (refinedBasisCount Nv),
        (if s.val = 2 * i.val + 1 ∨ s.val = 2 * i.val + 2 then w j.val t.val else 0) •
          g (.vDir s t)) =
      ∑ τ : Fin 3, w j.val (2 * j.val + τ.val) • g (.vDir s ⟨2 * j.val + τ.val, by omega⟩) := by
    simp only [hs, ↓reduceIte]; exact sum_three_stencil (w j.val) hw _ (by omega) _
  rw [inner_eq s0 (Or.inl rfl), inner_eq s1 (Or.inr rfl)]; congr 1

private lemma sum_six_vDir_helper {Nu Nv : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (i : Fin (Nu - 1)) (j : Fin (Nv - 2)) (w : ℕ → ℕ → ℝ)
    (hw : ∀ s, s ≠ 2 * i.val ∧ s ≠ 2 * i.val + 1 ∧ s ≠ 2 * i.val + 2 → w i.val s = 0)
    (g : RefinedDof (refinedBasisCount Nu) (refinedBasisCount Nv) → E) :
    (∑ r : RefinedDof (refinedBasisCount Nu) (refinedBasisCount Nv),
      (match r with
        | .uDir s t => if t.val = 2 * j.val + 1 ∨ t.val = 2 * j.val + 2 then w i.val s.val else 0
        | .vDir _ _ => (0 : ℝ)) • g r) =
      ∑ σ : Fin 3, ∑ τ : Fin 2, w i.val (2 * i.val + σ.val) •
        g (.uDir ⟨2 * i.val + σ.val, by have := i.isLt; rw [refinedBasisCount_def]; omega⟩
          ⟨2 * j.val + 1 + τ.val, by have := j.isLt; rw [refinedBasisCount_def]; omega⟩) := by
  let swap : RefinedDof (refinedBasisCount Nv) (refinedBasisCount Nu) →
      RefinedDof (refinedBasisCount Nu) (refinedBasisCount Nv) := fun r ↦ match r with
    | .uDir s t => .vDir t s
    | .vDir s t => .uDir t s
  have h1 := sum_six_uDir_helper (Nu := Nv) (Nv := Nu) j i w hw (fun r ↦ g (swap r))
  rw [Finset.sum_comm]
  convert h1 using 1
  rw [RefinedDof.sum_univ, RefinedDof.sum_univ, add_comm]
  congr 1
  · simp [swap]
  · rw [Finset.sum_comm]

private lemma dual_eq_sum_matrix_helper {Nu Nv : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (w : ℕ → ℕ → ℕ → ℝ) (hw : ∀ N j t, t ≠ 2 * j ∧ t ≠ 2 * j + 1 ∧ t ≠ 2 * j + 2 → w N j t = 0)
    (gU gV : ℕ → ℕ → E) (g : RefinedDof (refinedBasisCount Nu) (refinedBasisCount Nv) → E)
    (hgU : ∀ s t, g (.uDir s t) = gU s.val (t.val + 1))
    (hgV : ∀ s t, g (.vDir s t) = gV (s.val + 1) t.val) (d : PrimalDof Nu Nv) :
    (match d with
      | .uDir i j => ∑ σ : Fin 2, ∑ τ : Fin 3,
          w Nv j.val (2 * j.val + τ.val) • gV (2 * i.val + 2 + σ.val) (2 * j.val + τ.val)
      | .vDir i j => ∑ σ : Fin 3, ∑ τ : Fin 2,
          w Nu i.val (2 * i.val + σ.val) • gU (2 * i.val + σ.val) (2 * j.val + 2 + τ.val)) =
      ∑ r : RefinedDof (refinedBasisCount Nu) (refinedBasisCount Nv),
        (match d, r with
          | .uDir i j, .vDir s t =>
              if s.val = 2 * i.val + 1 ∨ s.val = 2 * i.val + 2 then w Nv j.val t.val else 0
          | .vDir i j, .uDir s t =>
              if t.val = 2 * j.val + 1 ∨ t.val = 2 * j.val + 2 then w Nu i.val s.val else 0
          | _, _ => 0) • g r := by
  cases d with
  | uDir i j =>
      dsimp only
      have hmatch : (∑ r : RefinedDof (refinedBasisCount Nu) (refinedBasisCount Nv),
          (match PrimalDof.uDir i j, r with
            | .uDir i j, .vDir s t =>
                if s.val = 2 * i.val + 1 ∨ s.val = 2 * i.val + 2 then w Nv j.val t.val else 0
            | .vDir i j, .uDir s t =>
                if t.val = 2 * j.val + 1 ∨ t.val = 2 * j.val + 2 then w Nu i.val s.val else 0
            | _, _ => 0) • g r) =
          ∑ r : RefinedDof (refinedBasisCount Nu) (refinedBasisCount Nv),
            (match r with
              | .uDir _ _ => (0 : ℝ)
              | .vDir s t =>
                  if s.val = 2 * i.val + 1 ∨ s.val = 2 * i.val + 2 then w Nv j.val t.val else 0) •
              g r := Finset.sum_congr rfl fun r _ ↦ by cases r <;> rfl
      rw [hmatch, sum_six_uDir_helper i j (w Nv) (hw Nv j.val) g]
      refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [hgV]; congr 2; dsimp only; omega
  | vDir i j =>
      dsimp only
      have hmatch : (∑ r : RefinedDof (refinedBasisCount Nu) (refinedBasisCount Nv),
          (match PrimalDof.vDir i j, r with
            | .uDir i j, .vDir s t =>
                if s.val = 2 * i.val + 1 ∨ s.val = 2 * i.val + 2 then w Nv j.val t.val else 0
            | .vDir i j, .uDir s t =>
                if t.val = 2 * j.val + 1 ∨ t.val = 2 * j.val + 2 then w Nu i.val s.val else 0
            | _, _ => 0) • g r) =
          ∑ r : RefinedDof (refinedBasisCount Nu) (refinedBasisCount Nv),
            (match r with
              | .uDir s t =>
                  if t.val = 2 * j.val + 1 ∨ t.val = 2 * j.val + 2 then w Nu i.val s.val else 0
              | .vDir _ _ => (0 : ℝ)) • g r := Finset.sum_congr rfl fun r _ ↦ by cases r <;> rfl
      rw [hmatch, sum_six_vDir_helper i j (w Nu) (hw Nu i.val) g]
      refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [hgU]; congr 2; dsimp only; omega

/-- **Matrix-vector expansion of `interiorDualBasis`**: every interior dual basis function is the
sparse linear combination of `refinedBasis` weighted by `dualRefinedMatrixInterior`. -/
theorem interiorDualBasis_eq_sum_dualRefinedMatrixInterior (kbarU kbarV : ℕ → ℝ) (pu pv : ℕ)
    {Nu Nv : ℕ} (d : PrimalDof Nu Nv) (uv : Fin 2 → ℝ) :
    interiorDualBasis kbarU kbarV pu pv d uv =
      ∑ r : RefinedDof (refinedBasisCount Nu) (refinedBasisCount Nv),
        dualRefinedMatrixInterior Nu Nv d r • refinedBasis kbarU kbarV pu pv r uv := by
  simp only [interiorDualBasis_def, interiorDualBasisU_def, interiorDualBasisV_def,
    dualRefinedMatrixInterior_def]
  cases d with
  | uDir i j =>
      simp_rw [← dualLongWeight_two_mul_add_fin Nv j.val]
      exact dual_eq_sum_matrix_helper dualLongWeight
        (fun _ _ _ ht ↦ dualLongWeight_eq_zero_of_notMem ht)
        (fun s t ↦ primalBasisU kbarU kbarV pu pv s t uv)
        (fun s t ↦ primalBasisV kbarU kbarV pu pv s t uv)
        (fun r ↦ refinedBasis kbarU kbarV pu pv r uv) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (.uDir i j)
  | vDir i j =>
      simp_rw [← dualLongWeight_two_mul_add_fin Nu i.val]
      exact dual_eq_sum_matrix_helper dualLongWeight
        (fun _ _ _ ht ↦ dualLongWeight_eq_zero_of_notMem ht)
        (fun s t ↦ primalBasisU kbarU kbarV pu pv s t uv)
        (fun s t ↦ primalBasisV kbarU kbarV pu pv s t uv)
        (fun r ↦ refinedBasis kbarU kbarV pu pv r uv) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (.vDir i j)

private lemma card_support_uDir_aux {Nu Nv : ℕ} (hNu : 3 ≤ Nu) (hNv : 3 ≤ Nv)
    (i : Fin (Nu - 2)) (j : Fin (Nv - 1)) :
    (Finset.univ.filter (fun r ↦ dualRefinedMatrixInterior Nu Nv (.uDir i j) r ≠ 0)).card = 6 := by
  have hi := i.isLt; have hj := j.isLt
  have hNu_b : refinedBasisCount Nu = 2 * Nu - 1 := refinedBasisCount_apply Nu
  have hNv_b : refinedBasisCount Nv = 2 * Nv - 1 := refinedBasisCount_apply Nv
  let f : Fin 2 × Fin 3 → RefinedDof (refinedBasisCount Nu) (refinedBasisCount Nv) := fun στ ↦
    .vDir ⟨2 * i.val + 1 + στ.1.val, by omega⟩ ⟨2 * j.val + στ.2.val, by omega⟩
  have hfilter : Finset.univ.filter (fun r ↦ dualRefinedMatrixInterior Nu Nv (.uDir i j) r ≠ 0) =
      Finset.univ.image f := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
    cases r with
    | uDir s t =>
        refine ⟨fun h ↦ absurd rfl h, fun ⟨_, hEq⟩ ↦ nomatch hEq⟩
    | vDir s t =>
        change (if s.val = 2 * i.val + 1 ∨ s.val = 2 * i.val + 2 then
          dualLongWeight Nv j.val t.val else 0) ≠ 0 ↔ _
        split_ifs with hs
        · refine ⟨fun hne ↦ ?_, fun ⟨⟨σ, τ⟩, hEq⟩ ↦ ?_⟩
          · have ht_mem : t.val = 2 * j.val ∨ t.val = 2 * j.val + 1 ∨ t.val = 2 * j.val + 2 := by
              by_contra hnot; push Not at hnot; exact hne (dualLongWeight_eq_zero_of_notMem hnot)
            refine ⟨(if s.val = 2 * i.val + 1 then ⟨0, by decide⟩ else ⟨1, by decide⟩,
              if t.val = 2 * j.val then ⟨0, by decide⟩
              else if t.val = 2 * j.val + 1 then ⟨1, by decide⟩ else ⟨2, by decide⟩), ?_⟩
            congr 1 <;> ext <;> dsimp <;> split_ifs <;> omega
          · injection hEq with _ htEq
            have htV : t.val = 2 * j.val + τ.val := congrArg Fin.val htEq.symm
            rw [htV, dualLongWeight_two_mul_add_fin]; fin_cases τ <;> norm_num
        · refine ⟨fun h0 ↦ absurd rfl h0, fun ⟨⟨σ, _⟩, hEq⟩ ↦ ?_⟩
          injection hEq with hsEq _
          have hsV : s.val = 2 * i.val + 1 + σ.val := congrArg Fin.val hsEq.symm
          exfalso; apply hs; fin_cases σ <;> omega
  rw [hfilter, Finset.card_image_of_injective _ (fun ⟨σ₁, τ₁⟩ ⟨σ₂, τ₂⟩ hEq ↦ by
    injection hEq with hsEq htEq
    exact Prod.ext (Fin.ext (by have := congrArg Fin.val hsEq; simp at this; omega))
      (Fin.ext (by have := congrArg Fin.val htEq; simp at this; omega))),
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- **Exact 6-term support bound**: for `3 ≤ Nu` and `3 ≤ Nv`, every row `d` of
`dualRefinedMatrixInterior Nu Nv` has exactly `6` nonzero entries. -/
theorem card_support_dualRefinedMatrixInterior {Nu Nv : ℕ} (hNu : 3 ≤ Nu) (hNv : 3 ≤ Nv)
    (d : PrimalDof Nu Nv) :
    (Finset.univ.filter (fun r ↦ dualRefinedMatrixInterior Nu Nv d r ≠ 0)).card = 6 := by
  cases d with
  | uDir i j => exact card_support_uDir_aux hNu hNv i j
  | vDir i j =>
      let e : RefinedDof (refinedBasisCount Nv) (refinedBasisCount Nu) ≃
          RefinedDof (refinedBasisCount Nu) (refinedBasisCount Nv) :=
        { toFun := fun r ↦ match r with | .uDir s t => .vDir t s | .vDir s t => .uDir t s
          invFun := fun r ↦ match r with | .uDir s t => .vDir t s | .vDir s t => .uDir t s
          left_inv := fun r ↦ by cases r <;> rfl
          right_inv := fun r ↦ by cases r <;> rfl }
      rw [← card_support_uDir_aux hNv hNu j i]
      refine Finset.card_bij (fun r _ ↦ e.symm r)
        (fun r hr ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
          cases r <;> exact hr)
        (fun _ _ _ _ hab ↦ e.symm.injective hab)
        (fun b hb ↦ ⟨e b, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
          cases b <;> exact hb, e.symm_apply_apply b⟩)

/-- Piecewise-polynomial `$L^2$` parametric divergence density of `interiorDualBasisU`. -/
noncomputable def interiorDualDivU (kbarU kbarV : ℕ → ℝ) (pu pv _Nv i j : ℕ) (uv : Fin 2 → ℝ) : ℝ :=
  ∑ σ : Fin 2, ∑ τ : Fin 3,
    stencilWeight τ * primalDivV kbarU kbarV pu pv (2 * i + 2 + σ.val) (2 * j + τ.val) uv
theorem interiorDualDivU_def (kbarU kbarV : ℕ → ℝ) (pu pv Nv i j : ℕ) (uv : Fin 2 → ℝ) :
    interiorDualDivU kbarU kbarV pu pv Nv i j uv = ∑ σ : Fin 2, ∑ τ : Fin 3,
      stencilWeight τ * primalDivV kbarU kbarV pu pv (2 * i + 2 + σ.val) (2 * j + τ.val) uv := rfl

/-- Piecewise-polynomial `$L^2$` parametric divergence density of `interiorDualBasisV`. -/
noncomputable def interiorDualDivV (kbarU kbarV : ℕ → ℝ) (pu pv _Nu i j : ℕ) (uv : Fin 2 → ℝ) : ℝ :=
  ∑ σ : Fin 3, ∑ τ : Fin 2,
    stencilWeight σ * primalDivU kbarU kbarV pu pv (2 * i + σ.val) (2 * j + 2 + τ.val) uv
theorem interiorDualDivV_def (kbarU kbarV : ℕ → ℝ) (pu pv Nu i j : ℕ) (uv : Fin 2 → ℝ) :
    interiorDualDivV kbarU kbarV pu pv Nu i j uv = ∑ σ : Fin 3, ∑ τ : Fin 2,
      stencilWeight σ * primalDivU kbarU kbarV pu pv (2 * i + σ.val) (2 * j + 2 + τ.val) uv := rfl

/-- Piecewise-polynomial `$L^2$` parametric divergence density of `interiorDualBasis`. -/
noncomputable def interiorDualBasisDiv (kbarU kbarV : ℕ → ℝ) (pu pv : ℕ) {Nu Nv : ℕ}
    (d : PrimalDof Nu Nv) (uv : Fin 2 → ℝ) : ℝ := match d with
  | .uDir i j => interiorDualDivU kbarU kbarV pu pv Nv i.val j.val uv
  | .vDir i j => interiorDualDivV kbarU kbarV pu pv Nu i.val j.val uv
theorem interiorDualBasisDiv_def (kbarU kbarV : ℕ → ℝ) (pu pv : ℕ) {Nu Nv : ℕ}
    (d : PrimalDof Nu Nv) (uv : Fin 2 → ℝ) :
    interiorDualBasisDiv kbarU kbarV pu pv d uv = match d with
      | .uDir i j => interiorDualDivU kbarU kbarV pu pv Nv i.val j.val uv
      | .vDir i j => interiorDualDivV kbarU kbarV pu pv Nu i.val j.val uv := rfl
@[simp, grind =] theorem interiorDualBasisDiv_uDir (kbarU kbarV : ℕ → ℝ) (pu pv : ℕ) {Nu Nv : ℕ}
    (i : Fin (Nu - 2)) (j : Fin (Nv - 1)) (uv : Fin 2 → ℝ) :
    interiorDualBasisDiv kbarU kbarV pu pv (.uDir i j) uv =
      interiorDualDivU kbarU kbarV pu pv Nv i.val j.val uv := rfl
@[simp, grind =] theorem interiorDualBasisDiv_vDir (kbarU kbarV : ℕ → ℝ) (pu pv : ℕ) {Nu Nv : ℕ}
    (i : Fin (Nu - 1)) (j : Fin (Nv - 2)) (uv : Fin 2 → ℝ) :
    interiorDualBasisDiv kbarU kbarV pu pv (.vDir i j) uv =
      interiorDualDivV kbarU kbarV pu pv Nu i.val j.val uv := rfl

/-- Matrix-vector expansion of `interiorDualBasisDiv` in terms of `refinedBasisDiv`. -/
theorem interiorDualBasisDiv_eq_sum_dualRefinedMatrixInterior (kbarU kbarV : ℕ → ℝ) (pu pv : ℕ)
    {Nu Nv : ℕ} (d : PrimalDof Nu Nv) (uv : Fin 2 → ℝ) :
    interiorDualBasisDiv kbarU kbarV pu pv d uv =
      ∑ r : RefinedDof (refinedBasisCount Nu) (refinedBasisCount Nv),
        dualRefinedMatrixInterior Nu Nv d r * refinedBasisDiv kbarU kbarV pu pv r uv := by
  have hsmul : ∀ a b : ℝ, a * b = a • b := fun a b ↦ (smul_eq_mul a b).symm
  simp only [interiorDualBasisDiv_def, interiorDualDivU_def, interiorDualDivV_def,
    dualRefinedMatrixInterior_def]
  simp_rw [hsmul]
  cases d with
  | uDir i j =>
      simp_rw [← dualLongWeight_two_mul_add_fin Nv j.val]
      exact dual_eq_sum_matrix_helper dualLongWeight
        (fun _ _ _ ht ↦ dualLongWeight_eq_zero_of_notMem ht)
        (fun s t ↦ primalDivU kbarU kbarV pu pv s t uv)
        (fun s t ↦ primalDivV kbarU kbarV pu pv s t uv)
        (fun r ↦ refinedBasisDiv kbarU kbarV pu pv r uv) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (.uDir i j)
  | vDir i j =>
      simp_rw [← dualLongWeight_two_mul_add_fin Nu i.val]
      exact dual_eq_sum_matrix_helper dualLongWeight
        (fun _ _ _ ht ↦ dualLongWeight_eq_zero_of_notMem ht)
        (fun s t ↦ primalDivU kbarU kbarV pu pv s t uv)
        (fun s t ↦ primalDivV kbarU kbarV pu pv s t uv)
        (fun r ↦ refinedBasisDiv kbarU kbarV pu pv r uv) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (.vDir i j)

private lemma deriv_eq_of_eq_sum_refinedBasis {kbarU kbarV : ℕ → ℝ} (hkU : Monotone kbarU)
    (hkV : Monotone kbarV) {pu pv : ℕ} (hpu : 1 ≤ pu) (hpv : 1 ≤ pv) {NbarU NbarV : ℕ}
    (f : (Fin 2 → ℝ) → Fin 2 → ℝ) (fdiv : (Fin 2 → ℝ) → ℝ) (w : RefinedDof NbarU NbarV → ℝ)
    (hf : ∀ uv, f uv = ∑ r, w r • refinedBasis kbarU kbarV pu pv r uv)
    (hfdiv : ∀ uv, fdiv uv = ∑ r, w r * refinedBasisDiv kbarU kbarV pu pv r uv)
    {u v : ℝ} (hu : ∀ m, u ≠ kbarU m) (hv : ∀ m, v ≠ kbarV m) :
    deriv (fun u' ↦ f ![u', v] 0) u + deriv (fun v' ↦ f ![u, v'] 1) v = fdiv ![u, v] := by
  have hu_eq : (fun u' ↦ f ![u', v] 0) =
      ∑ r : RefinedDof NbarU NbarV, fun u' ↦ w r * refinedBasis kbarU kbarV pu pv r ![u', v] 0 := by
    ext u'; simp [hf, Finset.sum_apply]
  have hv_eq : (fun v' ↦ f ![u, v'] 1) =
      ∑ r : RefinedDof NbarU NbarV, fun v' ↦ w r * refinedBasis kbarU kbarV pu pv r ![u, v'] 1 := by
    ext v'; simp [hf, Finset.sum_apply]
  have hdu : HasDerivAt (∑ r : RefinedDof NbarU NbarV,
      fun u' ↦ w r * refinedBasis kbarU kbarV pu pv r ![u', v] 0)
      (∑ r, w r * deriv (fun u' ↦ refinedBasis kbarU kbarV pu pv r ![u', v] 0) u) u := by
    refine HasDerivAt.sum fun r _ ↦ ?_
    cases r with
    | uDir s t =>
        rw [deriv_refinedBasis_uDir hkU kbarV hpu pv s t hu v, refinedBasisDiv_uDir]
        exact (hasDerivAt_primalBasisU hkU kbarV hpu pv s.val (t.val + 1) hu v).const_mul (w _)
    | vDir s t => simp [hasDerivAt_const]
  have hdv : HasDerivAt (∑ r : RefinedDof NbarU NbarV,
      fun v' ↦ w r * refinedBasis kbarU kbarV pu pv r ![u, v'] 1)
      (∑ r, w r * deriv (fun v' ↦ refinedBasis kbarU kbarV pu pv r ![u, v'] 1) v) v := by
    refine HasDerivAt.sum fun r _ ↦ ?_
    cases r with
    | uDir s t => simp [hasDerivAt_const]
    | vDir s t =>
        rw [deriv_refinedBasis_vDir kbarU hkV pu hpv s t u hv, refinedBasisDiv_vDir]
        exact (hasDerivAt_primalBasisV kbarU hkV pu hpv (s.val + 1) t.val u hv).const_mul (w _)
  rw [hu_eq, hv_eq, hfdiv, hdu.deriv, hdv.deriv, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← mul_add, deriv_refinedBasis_eq_refinedBasisDiv hkU hkV hpu hpv r hu hv]

/-- Pointwise divergence agreement away from knot lines for `interiorDualBasis` (`1 ≤ pu`,
`1 ≤ pv`). -/
theorem deriv_interiorDualBasis_eq_interiorDualBasisDiv {kbarU kbarV : ℕ → ℝ}
    (hkU : Monotone kbarU) (hkV : Monotone kbarV) {pu pv : ℕ} (hpu : 1 ≤ pu) (hpv : 1 ≤ pv)
    {Nu Nv : ℕ} (d : PrimalDof Nu Nv) {u v : ℝ} (hu : ∀ m, u ≠ kbarU m) (hv : ∀ m, v ≠ kbarV m) :
    deriv (fun u' ↦ interiorDualBasis kbarU kbarV pu pv d ![u', v] 0) u +
      deriv (fun v' ↦ interiorDualBasis kbarU kbarV pu pv d ![u, v'] 1) v =
      interiorDualBasisDiv kbarU kbarV pu pv d ![u, v] :=
  deriv_eq_of_eq_sum_refinedBasis hkU hkV hpu hpv _ _ _
    (interiorDualBasis_eq_sum_dualRefinedMatrixInterior kbarU kbarV pu pv d)
    (interiorDualBasisDiv_eq_sum_dualRefinedMatrixInterior kbarU kbarV pu pv d) hu hv

private lemma integral_primalDivU {kbarU kbarV : ℕ → ℝ} {pu pv NbarU NbarV s t : ℕ}
    (hkU : IsOpenUnitKnot kbarU pu NbarU) (hkV : IsOpenUnitKnot kbarV pv NbarV)
    (hs : s < NbarU) (ht1 : 1 ≤ t) (ht2 : t + 1 ≤ NbarV) :
    (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, primalDivU kbarU kbarV pu pv s t ![u, v]) =
      if s = 0 then -1 else if s = NbarU - 1 then 1 else 0 := by
  have h := integral_refinedBasisDiv_uDir hkU hkV ⟨s, hs⟩ ⟨t - 1, by omega⟩
  rw [refinedBasisDiv_uDir, show t - 1 + 1 = t by omega] at h; exact h

private lemma integral_primalDivV {kbarU kbarV : ℕ → ℝ} {pu pv NbarU NbarV s t : ℕ}
    (hkU : IsOpenUnitKnot kbarU pu NbarU) (hkV : IsOpenUnitKnot kbarV pv NbarV)
    (hs1 : 1 ≤ s) (hs2 : s + 1 ≤ NbarU) (ht : t < NbarV) :
    (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, primalDivV kbarU kbarV pu pv s t ![u, v]) =
      if t = 0 then -1 else if t = NbarV - 1 then 1 else 0 := by
  have h := integral_refinedBasisDiv_vDir hkU hkV ⟨s - 1, by omega⟩ ⟨t, ht⟩
  rw [refinedBasisDiv_vDir, show s - 1 + 1 = s by omega] at h; exact h

private lemma integral_sum_fin2_fin3 {f : Fin 2 → Fin 3 → ℝ → ℝ → ℝ}
    (hiv : ∀ σ τ u, IntervalIntegrable (fun v ↦ f σ τ u v) volume 0 1)
    (hiu : ∀ σ τ, IntervalIntegrable (fun u ↦ ∫ v in (0 : ℝ)..1, f σ τ u v) volume 0 1) :
    (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, ∑ σ : Fin 2, ∑ τ : Fin 3, f σ τ u v) =
      ∑ σ : Fin 2, ∑ τ : Fin 3, ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, f σ τ u v := by
  simp only [Fin.sum_univ_two, Fin.sum_univ_three]
  have hv : ∀ u, (∫ v in (0 : ℝ)..1,
      ((f 0 0 u v + f 0 1 u v + f 0 2 u v) + (f 1 0 u v + f 1 1 u v + f 1 2 u v))) =
      ((∫ v in (0 : ℝ)..1, f 0 0 u v) + (∫ v in (0 : ℝ)..1, f 0 1 u v) +
        (∫ v in (0 : ℝ)..1, f 0 2 u v)) +
      ((∫ v in (0 : ℝ)..1, f 1 0 u v) + (∫ v in (0 : ℝ)..1, f 1 1 u v) +
        (∫ v in (0 : ℝ)..1, f 1 2 u v)) := fun u ↦ by
    rw [intervalIntegral.integral_add (((hiv 0 0 u).add (hiv 0 1 u)).add (hiv 0 2 u))
        (((hiv 1 0 u).add (hiv 1 1 u)).add (hiv 1 2 u)),
      intervalIntegral.integral_add ((hiv 0 0 u).add (hiv 0 1 u)) (hiv 0 2 u),
      intervalIntegral.integral_add (hiv 0 0 u) (hiv 0 1 u),
      intervalIntegral.integral_add ((hiv 1 0 u).add (hiv 1 1 u)) (hiv 1 2 u),
      intervalIntegral.integral_add (hiv 1 0 u) (hiv 1 1 u)]
  simp_rw [hv]
  rw [intervalIntegral.integral_add (((hiu 0 0).add (hiu 0 1)).add (hiu 0 2))
      (((hiu 1 0).add (hiu 1 1)).add (hiu 1 2)),
    intervalIntegral.integral_add ((hiu 0 0).add (hiu 0 1)) (hiu 0 2),
    intervalIntegral.integral_add (hiu 0 0) (hiu 0 1),
    intervalIntegral.integral_add ((hiu 1 0).add (hiu 1 1)) (hiu 1 2),
    intervalIntegral.integral_add (hiu 1 0) (hiu 1 1)]

private lemma hiv_primalDiv {kbarU kbarV : ℕ → ℝ} (hkV : Monotone kbarV) (pu pv s t : ℕ) (u : ℝ) :
    IntervalIntegrable (fun v ↦ primalDivV kbarU kbarV pu pv s t ![u, v]) volume 0 1 ∧
      IntervalIntegrable (fun v ↦ primalDivU kbarU kbarV pu pv s t ![u, v]) volume 0 1 := by
  have hi := BSpline.intervalIntegrable_currySchoenberg hkV (pv - 1)
  simp only [primalDivV_apply, primalDivU_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨((hi t 0 1).sub (hi (t + 1) 0 1)).const_mul _, (hi t 0 1).const_mul _⟩

private lemma hiu_primalDiv {kbarU kbarV : ℕ → ℝ} (hkU : Monotone kbarU) (pu pv s t : ℕ) :
    IntervalIntegrable (fun u ↦ ∫ v in (0 : ℝ)..1, primalDivV kbarU kbarV pu pv s t ![u, v])
        volume 0 1 ∧
      IntervalIntegrable (fun u ↦ ∫ v in (0 : ℝ)..1, primalDivU kbarU kbarV pu pv s t ![u, v])
        volume 0 1 := by
  have hi := BSpline.intervalIntegrable_currySchoenberg hkU (pu - 1)
  simp only [primalDivV_apply, primalDivU_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    intervalIntegral.integral_const_mul]
  exact ⟨(hi s 0 1).mul_const _, ((hi s 0 1).sub (hi (s + 1) 0 1)).mul_const _⟩

/-- Net charge over `[0, 1]^2` of `$u$`-indexed `interiorDualBasisDiv`: `-1` at `j = 0`, `+1` at
`j = Nv - 2` (`3 ≤ Nv`), and `0` for `1 ≤ j ≤ Nv - 3`. -/
theorem integral_interiorDualBasisDiv_uDir {kbarU kbarV : ℕ → ℝ} {pu pv Nu Nv : ℕ}
    (hkU : IsOpenUnitKnot kbarU pu (refinedBasisCount Nu))
    (hkV : IsOpenUnitKnot kbarV pv (refinedBasisCount Nv))
    (hNv : 3 ≤ Nv) (i : Fin (Nu - 2)) (j : Fin (Nv - 1)) :
    (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
      interiorDualBasisDiv kbarU kbarV pu pv (.uDir i j) ![u, v]) =
      if j.val = 0 then -1 else if j.val = Nv - 2 then 1 else 0 := by
  have hi := i.isLt; have hj := j.isLt
  have hNu_bar : refinedBasisCount Nu = 2 * Nu - 1 := refinedBasisCount_apply Nu
  have hNv_bar : refinedBasisCount Nv = 2 * Nv - 1 := refinedBasisCount_apply Nv
  simp_rw [interiorDualBasisDiv_uDir, interiorDualDivU_def]
  rw [integral_sum_fin2_fin3 (fun _ _ u ↦ (hiv_primalDiv hkV.monotone pu pv _ _ u).1.const_mul _)
    (fun σ τ ↦ by
      simp_rw [intervalIntegral.integral_const_mul]
      exact (hiu_primalDiv (kbarV := kbarV) hkU.monotone pu pv
        (2 * i.val + 2 + σ.val) (2 * j.val + τ.val)).1.const_mul (stencilWeight τ))]
  simp_rw [intervalIntegral.integral_const_mul]
  rw [Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ by
    have := σ.isLt; have := τ.isLt
    rw [integral_primalDivV hkU hkV (by omega) (by omega) (by omega)]]
  simp only [Fin.sum_univ_two, Fin.sum_univ_three, stencilWeight_apply, ↓reduceIte, zero_ne_one,
    OfNat.ofNat_ne_one, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.add_zero, hNv_bar]
  split_ifs <;> simp only [not_false_eq_true] at * <;> first | omega | norm_num

/-- Net charge over `[0, 1]^2` of `$v$`-indexed `interiorDualBasisDiv`: `-1` at `i = 0`, `+1` at
`i = Nu - 2` (`3 ≤ Nu`), and `0` for `1 ≤ i ≤ Nu - 3`. -/
theorem integral_interiorDualBasisDiv_vDir {kbarU kbarV : ℕ → ℝ} {pu pv Nu Nv : ℕ}
    (hkU : IsOpenUnitKnot kbarU pu (refinedBasisCount Nu))
    (hkV : IsOpenUnitKnot kbarV pv (refinedBasisCount Nv))
    (hNu : 3 ≤ Nu) (i : Fin (Nu - 1)) (j : Fin (Nv - 2)) :
    (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
      interiorDualBasisDiv kbarU kbarV pu pv (.vDir i j) ![u, v]) =
      if i.val = 0 then -1 else if i.val = Nu - 2 then 1 else 0 := by
  have hi := i.isLt; have hj := j.isLt
  have hNu_bar : refinedBasisCount Nu = 2 * Nu - 1 := refinedBasisCount_apply Nu
  have hNv_bar : refinedBasisCount Nv = 2 * Nv - 1 := refinedBasisCount_apply Nv
  simp_rw [interiorDualBasisDiv_vDir, interiorDualDivV_def]
  have hcomm : (fun u ↦ ∫ v in (0 : ℝ)..1, ∑ σ : Fin 3, ∑ τ : Fin 2,
      stencilWeight σ * primalDivU kbarU kbarV pu pv (2 * i.val + σ.val) (2 * j.val + 2 + τ.val)
        ![u, v]) = fun u ↦ ∫ v in (0 : ℝ)..1, ∑ τ : Fin 2, ∑ σ : Fin 3,
      stencilWeight σ * primalDivU kbarU kbarV pu pv (2 * i.val + σ.val) (2 * j.val + 2 + τ.val)
        ![u, v] := by ext u; congr 1; ext v; exact Finset.sum_comm
  rw [hcomm,
    integral_sum_fin2_fin3 (fun _ _ u ↦ (hiv_primalDiv hkV.monotone pu pv _ _ u).2.const_mul _)
      (fun τ σ ↦ by
        simp_rw [intervalIntegral.integral_const_mul]
        exact (hiu_primalDiv (kbarV := kbarV) hkU.monotone pu pv
          (2 * i.val + σ.val) (2 * j.val + 2 + τ.val)).2.const_mul (stencilWeight σ))]
  simp_rw [intervalIntegral.integral_const_mul]
  rw [Finset.sum_congr rfl fun τ _ ↦ Finset.sum_congr rfl fun σ _ ↦ by
    have := σ.isLt; have := τ.isLt
    rw [integral_primalDivU hkU hkV (by omega) (by omega) (by omega)]]
  simp only [Fin.sum_univ_two, Fin.sum_univ_three, stencilWeight_apply, ↓reduceIte, zero_ne_one,
    OfNat.ofNat_ne_one, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.add_zero, hNu_bar]
  split_ifs <;> simp only [not_false_eq_true] at * <;> first | omega | norm_num

/-- **Zero net charge of interior dual basis functions** over `[0, 1]^2` (`1 ≤ j ≤ Nv - 3` for
`uDir`, `1 ≤ i ≤ Nu - 3` for `vDir`). -/
theorem integral_interiorDualBasisDiv_eq_zero {kbarU kbarV : ℕ → ℝ} {pu pv Nu Nv : ℕ}
    (hkU : IsOpenUnitKnot kbarU pu (refinedBasisCount Nu))
    (hkV : IsOpenUnitKnot kbarV pv (refinedBasisCount Nv)) (d : PrimalDof Nu Nv)
    (hd : match d with
      | .uDir _ j => 1 ≤ j.val ∧ j.val ≤ Nv - 3
      | .vDir i _ => 1 ≤ i.val ∧ i.val ≤ Nu - 3) :
    ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
      interiorDualBasisDiv kbarU kbarV pu pv d ![u, v] = 0 := by
  cases d with
  | uDir i j =>
      have hj := j.isLt; rw [integral_interiorDualBasisDiv_uDir hkU hkV (by omega)]
      split_ifs <;> first | omega | rfl
  | vDir i j =>
      have hi := i.isLt; rw [integral_interiorDualBasisDiv_vDir hkU hkV (by omega)]
      split_ifs <;> first | omega | rfl

/-- Elementary counterclockwise refined loop around the refined Greville vertex `(s + 1, t + 1)`. -/
noncomputable def refinedLocalLoop (kbarU kbarV : ℕ → ℝ) (pu pv s t : ℕ)
    (uv : Fin 2 → ℝ) : Fin 2 → ℝ :=
  primalBasisU kbarU kbarV pu pv (s + 1) (t + 1) uv -
    primalBasisU kbarU kbarV pu pv (s + 1) (t + 2) uv -
    primalBasisV kbarU kbarV pu pv (s + 1) (t + 1) uv +
    primalBasisV kbarU kbarV pu pv (s + 2) (t + 1) uv
theorem refinedLocalLoop_def (kbarU kbarV : ℕ → ℝ) (pu pv s t : ℕ) (uv : Fin 2 → ℝ) :
    refinedLocalLoop kbarU kbarV pu pv s t uv =
      primalBasisU kbarU kbarV pu pv (s + 1) (t + 1) uv -
        primalBasisU kbarU kbarV pu pv (s + 1) (t + 2) uv -
        primalBasisV kbarU kbarV pu pv (s + 1) (t + 1) uv +
        primalBasisV kbarU kbarV pu pv (s + 2) (t + 1) uv := rfl

/-- Expression of `refinedLocalLoop` in terms of `refinedBasis` on `RefinedDof NbarU NbarV`. -/
theorem refinedLocalLoop_eq_refinedBasis (kbarU kbarV : ℕ → ℝ) (pu pv : ℕ) {NbarU NbarV s t : ℕ}
    (hs : s + 2 < NbarU) (ht : t + 2 < NbarV) (uv : Fin 2 → ℝ) :
    refinedLocalLoop kbarU kbarV pu pv s t uv =
      refinedBasis (NbarU := NbarU) (NbarV := NbarV) kbarU kbarV pu pv
          (.uDir ⟨s + 1, by omega⟩ ⟨t, by omega⟩) uv -
        refinedBasis (NbarU := NbarU) (NbarV := NbarV) kbarU kbarV pu pv
          (.uDir ⟨s + 1, by omega⟩ ⟨t + 1, by omega⟩) uv -
        refinedBasis (NbarU := NbarU) (NbarV := NbarV) kbarU kbarV pu pv
          (.vDir ⟨s, by omega⟩ ⟨t + 1, by omega⟩) uv +
        refinedBasis (NbarU := NbarU) (NbarV := NbarV) kbarU kbarV pu pv
          (.vDir ⟨s + 1, by omega⟩ ⟨t + 1, by omega⟩) uv := by
  simp [refinedLocalLoop_def]

/-- Exact pointwise divergence vanishing of `refinedLocalLoop` away from knot lines. -/
theorem deriv_refinedLocalLoop_eq_zero {kbarU kbarV : ℕ → ℝ} (hkU : Monotone kbarU)
    (hkV : Monotone kbarV) {pu pv : ℕ} (hpu : 1 ≤ pu) (hpv : 1 ≤ pv) (s t : ℕ) {u v : ℝ}
    (hu : ∀ m, u ≠ kbarU m) (hv : ∀ m, v ≠ kbarV m) :
    deriv (fun u' ↦ refinedLocalLoop kbarU kbarV pu pv s t ![u', v] 0) u +
      deriv (fun v' ↦ refinedLocalLoop kbarU kbarV pu pv s t ![u, v'] 1) v = 0 := by
  have hu_eq : (fun u' ↦ refinedLocalLoop kbarU kbarV pu pv s t ![u', v] 0) =
      (fun u' ↦ primalBasisU kbarU kbarV pu pv (s + 1) (t + 1) ![u', v] 0) -
        (fun u' ↦ primalBasisU kbarU kbarV pu pv (s + 1) (t + 2) ![u', v] 0) := by
    ext u'; simp [refinedLocalLoop_def]
  have hv_eq : (fun v' ↦ refinedLocalLoop kbarU kbarV pu pv s t ![u, v'] 1) =
      (fun v' ↦ primalBasisV kbarU kbarV pu pv (s + 2) (t + 1) ![u, v'] 1) -
        (fun v' ↦ primalBasisV kbarU kbarV pu pv (s + 1) (t + 1) ![u, v'] 1) := by
    ext v'; simp [refinedLocalLoop_def]; ring
  rw [hu_eq, hv_eq,
    ((hasDerivAt_primalBasisU hkU kbarV hpu pv (s + 1) (t + 1) hu v).sub
      (hasDerivAt_primalBasisU hkU kbarV hpu pv (s + 1) (t + 2) hu v)).deriv,
    ((hasDerivAt_primalBasisV kbarU hkV pu hpv (s + 2) (t + 1) u hv).sub
      (hasDerivAt_primalBasisV kbarU hkV pu hpv (s + 1) (t + 1) u hv)).deriv]
  have h0 := primalDivU_sub_sub_primalDivV_add_eq_zero kbarU kbarV pu pv (s + 1) (t + 1) ![u, v]
  simp only [primalDivU_apply, primalDivV_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0
  linarith

/-- **9-loop Greville-vertex solenoidality identity (Section III.B)**: around every interior
Greville vertex `(a, b) : Fin (Nu - 3) × Fin (Nv - 3)`, the alternating sum of the four surrounding
interior dual basis functions equals the weighted sum of the 9 refined Greville loops with weights
`{2, 1, 1/2}`. -/
theorem interiorDualBasis_greville_loop_eq_nine_refinedLocalLoops (kbarU kbarV : ℕ → ℝ)
    (pu pv : ℕ) {Nu Nv : ℕ} (a : Fin (Nu - 3)) (b : Fin (Nv - 3)) (uv : Fin 2 → ℝ) :
    interiorDualBasis (Nu := Nu) (Nv := Nv) kbarU kbarV pu pv
        (.uDir ⟨a.val + 1, by omega⟩ ⟨b.val + 1, by omega⟩) uv -
      interiorDualBasis (Nu := Nu) (Nv := Nv) kbarU kbarV pu pv
        (.uDir ⟨a.val, by omega⟩ ⟨b.val + 1, by omega⟩) uv -
      interiorDualBasis (Nu := Nu) (Nv := Nv) kbarU kbarV pu pv
        (.vDir ⟨a.val + 1, by omega⟩ ⟨b.val + 1, by omega⟩) uv +
      interiorDualBasis (Nu := Nu) (Nv := Nv) kbarU kbarV pu pv
        (.vDir ⟨a.val + 1, by omega⟩ ⟨b.val, by omega⟩) uv =
    (2 : ℝ) • ∑ σ : Fin 3, ∑ τ : Fin 3,
      (stencilWeight σ * stencilWeight τ) •
        refinedLocalLoop kbarU kbarV pu pv (2 * a.val + 1 + σ.val) (2 * b.val + 1 + τ.val) uv := by
  simp only [interiorDualBasis_uDir, interiorDualBasis_vDir, interiorDualBasisU_def,
    interiorDualBasisV_def, Fin.sum_univ_two, Fin.sum_univ_three, Fin.val_zero, Fin.val_one,
    Fin.val_two, stencilWeight_apply, ↓reduceIte, zero_ne_one, OfNat.ofNat_ne_one, Nat.mul_add,
    Nat.mul_one, Nat.add_assoc, Nat.reduceAdd, refinedLocalLoop_def]
  ext c; fin_cases c <;> simp only [Fin.zero_eta, Fin.mk_one, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, primalBasisU_zero, primalBasisU_one, primalBasisV_zero,
    primalBasisV_one] <;> ring_nf

/-- **Exact pointwise parametric divergence vanishing of the 9-loop Greville-vertex combination**
for every `(a, b) : Fin (Nu - 3) × Fin (Nv - 3)` and every `uv : Fin 2 → ℝ`. -/
theorem interiorDualBasisDiv_greville_loop_eq_zero (kbarU kbarV : ℕ → ℝ) (pu pv : ℕ) {Nu Nv : ℕ}
    (a : Fin (Nu - 3)) (b : Fin (Nv - 3)) (uv : Fin 2 → ℝ) :
    interiorDualBasisDiv (Nu := Nu) (Nv := Nv) kbarU kbarV pu pv
        (.uDir ⟨a.val + 1, by omega⟩ ⟨b.val + 1, by omega⟩) uv -
      interiorDualBasisDiv (Nu := Nu) (Nv := Nv) kbarU kbarV pu pv
        (.uDir ⟨a.val, by omega⟩ ⟨b.val + 1, by omega⟩) uv -
      interiorDualBasisDiv (Nu := Nu) (Nv := Nv) kbarU kbarV pu pv
        (.vDir ⟨a.val + 1, by omega⟩ ⟨b.val + 1, by omega⟩) uv +
      interiorDualBasisDiv (Nu := Nu) (Nv := Nv) kbarU kbarV pu pv
        (.vDir ⟨a.val + 1, by omega⟩ ⟨b.val, by omega⟩) uv = 0 := by
  simp only [interiorDualBasisDiv_uDir, interiorDualBasisDiv_vDir, interiorDualDivU_def,
    interiorDualDivV_def, Fin.sum_univ_two, Fin.sum_univ_three, Fin.val_zero, Fin.val_one,
    Fin.val_two, stencilWeight_apply, ↓reduceIte, zero_ne_one, OfNat.ofNat_ne_one, Nat.mul_add,
    Nat.mul_one, Nat.add_assoc, Nat.reduceAdd, primalDivU_apply, primalDivV_apply]
  ring_nf

/-! ### 2. Open-Surface Dual Basis and Boundary Loop Solenoidality -/

/-- `$v$`-directed open-surface dual basis function dual to `primalBasis (.uDir i j)`. -/
noncomputable def openDualBasisU (kbarU kbarV : ℕ → ℝ) (pu pv Nv i j : ℕ) (uv : Fin 2 → ℝ) :
    Fin 2 → ℝ := ∑ σ : Fin 2, ∑ τ : Fin 3, openDualLongWeight Nv j (2 * j + τ.val) •
  primalBasisV kbarU kbarV pu pv (2 * i + 2 + σ.val) (2 * j + τ.val) uv
theorem openDualBasisU_def (kbarU kbarV : ℕ → ℝ) (pu pv Nv i j : ℕ) (uv : Fin 2 → ℝ) :
    openDualBasisU kbarU kbarV pu pv Nv i j uv = ∑ σ : Fin 2, ∑ τ : Fin 3,
      openDualLongWeight Nv j (2 * j + τ.val) •
        primalBasisV kbarU kbarV pu pv (2 * i + 2 + σ.val) (2 * j + τ.val) uv := rfl

/-- `$u$`-directed open-surface dual basis function dual to `primalBasis (.vDir i j)`. -/
noncomputable def openDualBasisV (kbarU kbarV : ℕ → ℝ) (pu pv Nu i j : ℕ) (uv : Fin 2 → ℝ) :
    Fin 2 → ℝ := ∑ σ : Fin 3, ∑ τ : Fin 2, openDualLongWeight Nu i (2 * i + σ.val) •
  primalBasisU kbarU kbarV pu pv (2 * i + σ.val) (2 * j + 2 + τ.val) uv
theorem openDualBasisV_def (kbarU kbarV : ℕ → ℝ) (pu pv Nu i j : ℕ) (uv : Fin 2 → ℝ) :
    openDualBasisV kbarU kbarV pu pv Nu i j uv = ∑ σ : Fin 3, ∑ τ : Fin 2,
      openDualLongWeight Nu i (2 * i + σ.val) •
        primalBasisU kbarU kbarV pu pv (2 * i + σ.val) (2 * j + 2 + τ.val) uv := rfl

/-- Open-surface higher-order dual basis family promoting boundary
half-splines to weight `1`. -/
noncomputable def openDualBasis (kbarU kbarV : ℕ → ℝ) (pu pv : ℕ) {Nu Nv : ℕ}
    (d : PrimalDof Nu Nv) (uv : Fin 2 → ℝ) : Fin 2 → ℝ := match d with
  | .uDir i j => openDualBasisU kbarU kbarV pu pv Nv i.val j.val uv
  | .vDir i j => openDualBasisV kbarU kbarV pu pv Nu i.val j.val uv
theorem openDualBasis_def (kbarU kbarV : ℕ → ℝ) (pu pv : ℕ) {Nu Nv : ℕ}
    (d : PrimalDof Nu Nv) (uv : Fin 2 → ℝ) :
    openDualBasis kbarU kbarV pu pv d uv = match d with
      | .uDir i j => openDualBasisU kbarU kbarV pu pv Nv i.val j.val uv
      | .vDir i j => openDualBasisV kbarU kbarV pu pv Nu i.val j.val uv := rfl
@[simp, grind =] theorem openDualBasis_uDir (kbarU kbarV : ℕ → ℝ) (pu pv : ℕ) {Nu Nv : ℕ}
    (i : Fin (Nu - 2)) (j : Fin (Nv - 1)) (uv : Fin 2 → ℝ) :
    openDualBasis kbarU kbarV pu pv (.uDir i j) uv =
      openDualBasisU kbarU kbarV pu pv Nv i.val j.val uv := rfl
@[simp, grind =] theorem openDualBasis_vDir (kbarU kbarV : ℕ → ℝ) (pu pv : ℕ) {Nu Nv : ℕ}
    (i : Fin (Nu - 1)) (j : Fin (Nv - 2)) (uv : Fin 2 → ℝ) :
    openDualBasis kbarU kbarV pu pv (.vDir i j) uv =
      openDualBasisV kbarU kbarV pu pv Nu i.val j.val uv := rfl

/-- Sparse open-surface dual-to-refined coefficient matrix `\mathbf{B}_{\mathrm{open}}`. -/
noncomputable def dualRefinedMatrixOpen (Nu Nv : ℕ) :
    Matrix (PrimalDof Nu Nv) (RefinedDof (refinedBasisCount Nu) (refinedBasisCount Nv)) ℝ :=
  Matrix.of fun d r ↦ match d, r with
    | .uDir i j, .vDir s t =>
        if s.val = 2 * i.val + 1 ∨ s.val = 2 * i.val + 2 then openDualLongWeight Nv j.val t.val
        else 0
    | .vDir i j, .uDir s t =>
        if t.val = 2 * j.val + 1 ∨ t.val = 2 * j.val + 2 then openDualLongWeight Nu i.val s.val
        else 0
    | _, _ => 0
theorem dualRefinedMatrixOpen_def (Nu Nv : ℕ) (d : PrimalDof Nu Nv)
    (r : RefinedDof (refinedBasisCount Nu) (refinedBasisCount Nv)) :
    dualRefinedMatrixOpen Nu Nv d r = match d, r with
      | .uDir i j, .vDir s t =>
          if s.val = 2 * i.val + 1 ∨ s.val = 2 * i.val + 2 then openDualLongWeight Nv j.val t.val
          else 0
      | .vDir i j, .uDir s t =>
          if t.val = 2 * j.val + 1 ∨ t.val = 2 * j.val + 2 then openDualLongWeight Nu i.val s.val
          else 0
      | _, _ => 0 := rfl

/-- Matrix-vector expansion of `openDualBasis` in terms of `refinedBasis`. -/
theorem openDualBasis_eq_sum_dualRefinedMatrixOpen (kbarU kbarV : ℕ → ℝ) (pu pv : ℕ) {Nu Nv : ℕ}
    (d : PrimalDof Nu Nv) (uv : Fin 2 → ℝ) :
    openDualBasis kbarU kbarV pu pv d uv =
      ∑ r : RefinedDof (refinedBasisCount Nu) (refinedBasisCount Nv),
        dualRefinedMatrixOpen Nu Nv d r • refinedBasis kbarU kbarV pu pv r uv := by
  simp only [openDualBasis_def, openDualBasisU_def, openDualBasisV_def, dualRefinedMatrixOpen_def]
  exact dual_eq_sum_matrix_helper (Nu := Nu) (Nv := Nv) openDualLongWeight
    (fun _ _ _ ht ↦ openDualLongWeight_eq_zero_of_notMem ht)
    (fun s t ↦ primalBasisU kbarU kbarV pu pv s t uv)
    (fun s t ↦ primalBasisV kbarU kbarV pu pv s t uv)
    (fun r ↦ refinedBasis kbarU kbarV pu pv r uv) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) d

/-- Piecewise-polynomial `$L^2$` parametric divergence density of `openDualBasisU`. -/
noncomputable def openDualDivU (kbarU kbarV : ℕ → ℝ) (pu pv Nv i j : ℕ) (uv : Fin 2 → ℝ) : ℝ :=
  ∑ σ : Fin 2, ∑ τ : Fin 3, openDualLongWeight Nv j (2 * j + τ.val) *
    primalDivV kbarU kbarV pu pv (2 * i + 2 + σ.val) (2 * j + τ.val) uv
theorem openDualDivU_def (kbarU kbarV : ℕ → ℝ) (pu pv Nv i j : ℕ) (uv : Fin 2 → ℝ) :
    openDualDivU kbarU kbarV pu pv Nv i j uv = ∑ σ : Fin 2, ∑ τ : Fin 3,
      openDualLongWeight Nv j (2 * j + τ.val) *
        primalDivV kbarU kbarV pu pv (2 * i + 2 + σ.val) (2 * j + τ.val) uv := rfl

/-- Piecewise-polynomial `$L^2$` parametric divergence density of `openDualBasisV`. -/
noncomputable def openDualDivV (kbarU kbarV : ℕ → ℝ) (pu pv Nu i j : ℕ) (uv : Fin 2 → ℝ) : ℝ :=
  ∑ σ : Fin 3, ∑ τ : Fin 2, openDualLongWeight Nu i (2 * i + σ.val) *
    primalDivU kbarU kbarV pu pv (2 * i + σ.val) (2 * j + 2 + τ.val) uv
theorem openDualDivV_def (kbarU kbarV : ℕ → ℝ) (pu pv Nu i j : ℕ) (uv : Fin 2 → ℝ) :
    openDualDivV kbarU kbarV pu pv Nu i j uv = ∑ σ : Fin 3, ∑ τ : Fin 2,
      openDualLongWeight Nu i (2 * i + σ.val) *
        primalDivU kbarU kbarV pu pv (2 * i + σ.val) (2 * j + 2 + τ.val) uv := rfl

/-- Piecewise-polynomial `$L^2$` parametric divergence density of `openDualBasis`. -/
noncomputable def openDualBasisDiv (kbarU kbarV : ℕ → ℝ) (pu pv : ℕ) {Nu Nv : ℕ}
    (d : PrimalDof Nu Nv) (uv : Fin 2 → ℝ) : ℝ := match d with
  | .uDir i j => openDualDivU kbarU kbarV pu pv Nv i.val j.val uv
  | .vDir i j => openDualDivV kbarU kbarV pu pv Nu i.val j.val uv
theorem openDualBasisDiv_def (kbarU kbarV : ℕ → ℝ) (pu pv : ℕ) {Nu Nv : ℕ}
    (d : PrimalDof Nu Nv) (uv : Fin 2 → ℝ) :
    openDualBasisDiv kbarU kbarV pu pv d uv = match d with
      | .uDir i j => openDualDivU kbarU kbarV pu pv Nv i.val j.val uv
      | .vDir i j => openDualDivV kbarU kbarV pu pv Nu i.val j.val uv := rfl
@[simp, grind =] theorem openDualBasisDiv_uDir (kbarU kbarV : ℕ → ℝ) (pu pv : ℕ) {Nu Nv : ℕ}
    (i : Fin (Nu - 2)) (j : Fin (Nv - 1)) (uv : Fin 2 → ℝ) :
    openDualBasisDiv kbarU kbarV pu pv (.uDir i j) uv =
      openDualDivU kbarU kbarV pu pv Nv i.val j.val uv := rfl
@[simp, grind =] theorem openDualBasisDiv_vDir (kbarU kbarV : ℕ → ℝ) (pu pv : ℕ) {Nu Nv : ℕ}
    (i : Fin (Nu - 1)) (j : Fin (Nv - 2)) (uv : Fin 2 → ℝ) :
    openDualBasisDiv kbarU kbarV pu pv (.vDir i j) uv =
      openDualDivV kbarU kbarV pu pv Nu i.val j.val uv := rfl

/-- Matrix-vector expansion of `openDualBasisDiv` in terms of `refinedBasisDiv`. -/
theorem openDualBasisDiv_eq_sum_dualRefinedMatrixOpen (kbarU kbarV : ℕ → ℝ) (pu pv : ℕ)
    {Nu Nv : ℕ} (d : PrimalDof Nu Nv) (uv : Fin 2 → ℝ) :
    openDualBasisDiv kbarU kbarV pu pv d uv =
      ∑ r : RefinedDof (refinedBasisCount Nu) (refinedBasisCount Nv),
        dualRefinedMatrixOpen Nu Nv d r * refinedBasisDiv kbarU kbarV pu pv r uv := by
  have hsmul : ∀ a b : ℝ, a * b = a • b := fun a b ↦ (smul_eq_mul a b).symm
  simp only [openDualBasisDiv_def, openDualDivU_def, openDualDivV_def, dualRefinedMatrixOpen_def]
  simp_rw [hsmul]
  exact dual_eq_sum_matrix_helper (Nu := Nu) (Nv := Nv) openDualLongWeight
    (fun _ _ _ ht ↦ openDualLongWeight_eq_zero_of_notMem ht)
    (fun s t ↦ primalDivU kbarU kbarV pu pv s t uv)
    (fun s t ↦ primalDivV kbarU kbarV pu pv s t uv)
    (fun r ↦ refinedBasisDiv kbarU kbarV pu pv r uv) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) d

/-- Pointwise divergence agreement away from knot lines for `openDualBasis` (`1 ≤ pu`, `1 ≤ pv`). -/
theorem deriv_openDualBasis_eq_openDualBasisDiv {kbarU kbarV : ℕ → ℝ} (hkU : Monotone kbarU)
    (hkV : Monotone kbarV) {pu pv : ℕ} (hpu : 1 ≤ pu) (hpv : 1 ≤ pv) {Nu Nv : ℕ}
    (d : PrimalDof Nu Nv) {u v : ℝ} (hu : ∀ m, u ≠ kbarU m) (hv : ∀ m, v ≠ kbarV m) :
    deriv (fun u' ↦ openDualBasis kbarU kbarV pu pv d ![u', v] 0) u +
      deriv (fun v' ↦ openDualBasis kbarU kbarV pu pv d ![u, v'] 1) v =
      openDualBasisDiv kbarU kbarV pu pv d ![u, v] :=
  deriv_eq_of_eq_sum_refinedBasis hkU hkV hpu hpv _ _ _
    (openDualBasis_eq_sum_dualRefinedMatrixOpen kbarU kbarV pu pv d)
    (openDualBasisDiv_eq_sum_dualRefinedMatrixOpen kbarU kbarV pu pv d) hu hv

/-- **3-dual-function boundary edge loop solenoidality**: along the bottom
boundary `v = 0` at `a : Fin (Nu - 3)` (`3 ≤ Nv`), the 3 surrounding open-surface dual functions
have identically zero pointwise parametric divergence everywhere on `Fin 2 → ℝ`. -/
theorem openDualBasisDiv_boundary_edge_loop_eq_zero {kbarU kbarV : ℕ → ℝ} {pu pv Nu Nv : ℕ}
    (hkV : IsOpenUnitKnot kbarV pv (refinedBasisCount Nv)) (hNv : 3 ≤ Nv) (a : Fin (Nu - 3))
    (uv : Fin 2 → ℝ) :
    openDualBasisDiv (Nu := Nu) (Nv := Nv) kbarU kbarV pu pv
        (.uDir ⟨a.val + 1, by omega⟩ ⟨0, by omega⟩) uv -
      openDualBasisDiv (Nu := Nu) (Nv := Nv) kbarU kbarV pu pv
        (.uDir ⟨a.val, by omega⟩ ⟨0, by omega⟩) uv -
      openDualBasisDiv (Nu := Nu) (Nv := Nv) kbarU kbarV pu pv
        (.vDir ⟨a.val + 1, by omega⟩ ⟨0, by omega⟩) uv = 0 := by
  have ha := a.isLt
  have hint : ∀ t, openDualLongWeight Nu (a.val + 1) t = dualLongWeight Nu (a.val + 1) t :=
    fun _ ↦ openDualLongWeight_eq_dualLongWeight_of_interior (by omega) (by omega)
  have hb0 : BSpline.currySchoenberg kbarV (pv - 1) 0 (uv 1) = 0 :=
    congr_fun hkV.currySchoenberg_zero (uv 1)
  simp only [openDualBasisDiv_uDir, openDualBasisDiv_vDir, openDualDivU_def, openDualDivV_def,
    Fin.sum_univ_two, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
    Nat.mul_zero, Nat.zero_add, Nat.add_zero, openDualLongWeight_zero_zero,
    openDualLongWeight_zero_one, openDualLongWeight_zero_two hNv, hint, dualLongWeight_two_mul,
    dualLongWeight_two_mul_add_one, dualLongWeight_two_mul_add_two, primalDivU_apply,
    primalDivV_apply, hb0]
  ring_nf

/-- Zero net charge over `[0, 1]^2` for the 3-dual-function boundary edge loop. -/
theorem integral_openDualBasisDiv_boundary_edge_loop_eq_zero {kbarU kbarV : ℕ → ℝ}
    {pu pv Nu Nv : ℕ} (hkV : IsOpenUnitKnot kbarV pv (refinedBasisCount Nv)) (hNv : 3 ≤ Nv)
    (a : Fin (Nu - 3)) :
    ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
      (openDualBasisDiv (Nu := Nu) (Nv := Nv) kbarU kbarV pu pv
          (.uDir ⟨a.val + 1, by omega⟩ ⟨0, by omega⟩) ![u, v] -
        openDualBasisDiv (Nu := Nu) (Nv := Nv) kbarU kbarV pu pv
          (.uDir ⟨a.val, by omega⟩ ⟨0, by omega⟩) ![u, v] -
        openDualBasisDiv (Nu := Nu) (Nv := Nv) kbarU kbarV pu pv
          (.vDir ⟨a.val + 1, by omega⟩ ⟨0, by omega⟩) ![u, v]) = 0 := by
  simp_rw [openDualBasisDiv_boundary_edge_loop_eq_zero hkV hNv a]; simp

/-- **2-dual-function boundary corner loop solenoidality**: at corner
`(0, 0)` (`3 ≤ Nu`, `3 ≤ Nv`), `openDualBasis (.vDir 0 0) - openDualBasis (.uDir 0 0)` has
identically zero pointwise parametric divergence everywhere on `Fin 2 → ℝ`. -/
theorem openDualBasisDiv_boundary_corner_loop_eq_zero {kbarU kbarV : ℕ → ℝ} {pu pv Nu Nv : ℕ}
    (hkU : IsOpenUnitKnot kbarU pu (refinedBasisCount Nu))
    (hkV : IsOpenUnitKnot kbarV pv (refinedBasisCount Nv)) (hNu : 3 ≤ Nu) (hNv : 3 ≤ Nv)
    (uv : Fin 2 → ℝ) :
    openDualBasisDiv (Nu := Nu) (Nv := Nv) kbarU kbarV pu pv
        (.vDir ⟨0, by omega⟩ ⟨0, by omega⟩) uv -
      openDualBasisDiv (Nu := Nu) (Nv := Nv) kbarU kbarV pu pv
        (.uDir ⟨0, by omega⟩ ⟨0, by omega⟩) uv = 0 := by
  have hbu0 : BSpline.currySchoenberg kbarU (pu - 1) 0 (uv 0) = 0 :=
    congr_fun hkU.currySchoenberg_zero (uv 0)
  have hbv0 : BSpline.currySchoenberg kbarV (pv - 1) 0 (uv 1) = 0 :=
    congr_fun hkV.currySchoenberg_zero (uv 1)
  simp only [openDualBasisDiv_uDir, openDualBasisDiv_vDir, openDualDivU_def, openDualDivV_def,
    Fin.sum_univ_two, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
    Nat.mul_zero, Nat.zero_add, openDualLongWeight_zero_zero, openDualLongWeight_zero_one,
    openDualLongWeight_zero_two hNu, openDualLongWeight_zero_two hNv, primalDivU_apply,
    primalDivV_apply, hbu0, hbv0]
  ring_nf

/-- Zero net charge over `[0, 1]^2` for the 2-dual-function boundary corner loop. -/
theorem integral_openDualBasisDiv_boundary_corner_loop_eq_zero {kbarU kbarV : ℕ → ℝ}
    {pu pv Nu Nv : ℕ} (hkU : IsOpenUnitKnot kbarU pu (refinedBasisCount Nu))
    (hkV : IsOpenUnitKnot kbarV pv (refinedBasisCount Nv)) (hNu : 3 ≤ Nu) (hNv : 3 ≤ Nv) :
    ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
      (openDualBasisDiv (Nu := Nu) (Nv := Nv) kbarU kbarV pu pv
          (.vDir ⟨0, by omega⟩ ⟨0, by omega⟩) ![u, v] -
        openDualBasisDiv (Nu := Nu) (Nv := Nv) kbarU kbarV pu pv
          (.uDir ⟨0, by omega⟩ ⟨0, by omega⟩) ![u, v]) = 0 := by
  simp_rw [openDualBasisDiv_boundary_corner_loop_eq_zero hkU hkV hNu hNv]; simp

end Papers.arxiv_2607_08848
