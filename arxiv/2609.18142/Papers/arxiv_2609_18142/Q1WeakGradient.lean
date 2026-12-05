/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Ji, Kai Sheng, "Sharp Born--Infeld
   Sobolev inequality and extremal functions on the lattice graph $\mathbb Z^N$",
   arXiv:2609.18142, https://arxiv.org/abs/2609.18142. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_18142.Q1Interpolation
public import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# One-Dimensional Illustration and Weak Gradient of the $Q_1$ Interpolant

This module formalizes the one-dimensional illustration and the classical and weak differentiability
of the multilinear $Q_1$ interpolant `q1Interpolant` ($Iu$) on $\mathbb{R}^N$ under standard Lean
axioms:

1. **One-dimensional illustration**: explicit piecewise constant and piecewise affine formulas for
   $u(0) = 1$, $u(1) = 3$, $u(2) = 2$, $u(3) = 4$ (`exampleProfile1D`).
2. **Face weights, classical a.e. gradient, and weak derivative**: codimension-1 face weights
   `q1WeightFace`, base face `q1FaceSet`, classical interior gradient vector field `q1GradVec`,
   pointwise linearity of `q1GradVec`, measurability, null Lebesgue measure of cell boundary
   hyperplanes, Fréchet differentiability at all interior points and a.e., and weak Fréchet
   differentiability `hasWeakFDerivOn_q1Interpolant`.

## Main declarations

- `Papers.arxiv_2609_18142.exampleProfile1D`,
  `Papers.arxiv_2609_18142.piecewiseConstExt_example1D_eq`,
  `Papers.arxiv_2609_18142.q1Interpolant_example1D_eq`,
  `Papers.arxiv_2609_18142.piecewiseConstExt_exampleProfile1D`,
  `Papers.arxiv_2609_18142.q1Interpolant_exampleProfile1D`.
- `Papers.arxiv_2609_18142.q1WeightFace`, `Papers.arxiv_2609_18142.q1FaceSet`,
  `Papers.arxiv_2609_18142.q1GradVec`, `Papers.arxiv_2609_18142.q1GradVec_zero`,
  `Papers.arxiv_2609_18142.q1GradVec_add`, `Papers.arxiv_2609_18142.q1GradVec_sub`,
  `Papers.arxiv_2609_18142.q1GradVec_smul`.
- `Papers.arxiv_2609_18142.measurable_q1GradVec`,
  `Papers.arxiv_2609_18142.volume_latticeBoundary_eq_zero`,
  `Papers.arxiv_2609_18142.hasFDerivAt_q1Interpolant_of_fract_pos`,
  `Papers.arxiv_2609_18142.ae_hasFDerivAt_q1Interpolant`,
  `Papers.arxiv_2609_18142.hasWeakFDerivOn_q1Interpolant`.

## Source correspondence

Formalizes the 1D example and the gradient formula / weak differentiability of $Iu$ in Section 4.2
of `Sharp_Born-Infeld_Sobolev_Inequality_and_Extremal_Functions_on_the_Lattice_Graph_ZN.tex`
(`arXiv:2609.18142`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_18142

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal NNReal Pointwise

/-! ### 1. One-dimensional example (`u(0) = 1, u(1) = 3, u(2) = 2, u(3) = 4`) -/

section Example1D

/-- Concrete 1D lattice profile realizing `u(0) = 1, u(1) = 3, u(2) = 2, u(3) = 4` (and `0`
elsewhere). -/
def exampleProfile1D (x : Fin 1 → ℤ) : ℝ :=
  match x 0 with
  | 0 => 1
  | 1 => 3
  | 2 => 2
  | 3 => 4
  | _ => 0

/-- Definitional unfolding of `exampleProfile1D`. -/
lemma exampleProfile1D_def :
    exampleProfile1D = fun x ↦
      match x 0 with
      | 0 => 1
      | 1 => 3
      | 2 => 2
      | 3 => 4
      | _ => 0 := by
  rfl

/-- Evaluation of `exampleProfile1D` at `0`. -/
@[simp]
lemma exampleProfile1D_zero : exampleProfile1D (fun _ ↦ 0) = 1 := by
  rfl

/-- Evaluation of `exampleProfile1D` at `1`. -/
@[simp]
lemma exampleProfile1D_one : exampleProfile1D (fun _ ↦ 1) = 3 := by
  rfl

/-- Evaluation of `exampleProfile1D` at `2`. -/
@[simp]
lemma exampleProfile1D_two : exampleProfile1D (fun _ ↦ 2) = 2 := by
  rfl

/-- Evaluation of `exampleProfile1D` at `3`. -/
@[simp]
lemma exampleProfile1D_three : exampleProfile1D (fun _ ↦ 3) = 4 := by
  rfl

private lemma piecewiseConstExt_1D_Ico (u : (Fin 1 → ℤ) → ℝ) (k : ℤ)
    {ξ : EuclideanSpace ℝ (Fin 1)} (hξ : ξ 0 ∈ Set.Ico (k : ℝ) ((k : ℝ) + 1)) :
    piecewiseConstExt u ξ = u (fun _ ↦ k) := by
  have hθ : ξ - zLatticeVec (fun _ : Fin 1 ↦ k) ∈ unitCubeIco 1 := by
    intro i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    simp only [PiLp.sub_apply, zLatticeVec_apply, Set.mem_Ico]
    exact ⟨sub_nonneg.mpr hξ.1, by linarith [hξ.2]⟩
  have hadd : zLatticeVec (fun _ : Fin 1 ↦ k) + (ξ - zLatticeVec (fun _ : Fin 1 ↦ k)) = ξ :=
    add_sub_cancel _ _
  rw [← hadd, piecewiseConstExt_zLatticeVec_add u (fun _ ↦ k) hθ]

private lemma q1Interpolant_1D_Icc (u : (Fin 1 → ℤ) → ℝ) (k : ℤ)
    {ξ : EuclideanSpace ℝ (Fin 1)} (hξ : ξ 0 ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1)) :
    q1Interpolant u ξ =
      (1 - (ξ 0 - (k : ℝ))) * u (fun _ ↦ k) + (ξ 0 - (k : ℝ)) * u (fun _ ↦ k + 1) := by
  let θ : EuclideanSpace ℝ (Fin 1) := ξ - zLatticeVec (fun _ : Fin 1 ↦ k)
  have hθ : θ ∈ unitCube 1 := by
    intro i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    simp only [θ, PiLp.sub_apply, zLatticeVec_apply, Set.mem_Icc]
    exact ⟨sub_nonneg.mpr hξ.1, by linarith [hξ.2]⟩
  have hadd : zLatticeVec (fun _ : Fin 1 ↦ k) + θ = ξ := add_sub_cancel _ _
  rw [← hadd, q1Interpolant_zLatticeVec_add_of_mem_unitCube u (fun _ ↦ k) hθ]
  let e : (Fin 1 → Fin 2) ≃ Fin 2 := Equiv.funUnique (Fin 1) (Fin 2)
  rw [Fintype.sum_equiv e _
    (fun b : Fin 2 ↦ q1Weight (fun _ ↦ b) (fun j ↦ θ j) *
      u ((fun _ ↦ k) + fun _ ↦ ((b : ℕ) : ℤ))) (fun ν ↦ by
      have hν : (fun _ : Fin 1 ↦ e ν) = ν := funext fun j ↦ by
        rw [Subsingleton.elim j 0]; rfl
      have hval : (fun j : Fin 1 ↦ ((ν j : ℕ) : ℤ)) = fun _ ↦ ((e ν : ℕ) : ℤ) :=
        funext fun j ↦ by rw [Subsingleton.elim j 0]; rfl
      rw [hν, hval])]
  rw [Fin.sum_univ_two]
  have ha0 : ((fun _ : Fin 1 ↦ k) + fun _ : Fin 1 ↦ (0 : ℤ)) = fun _ ↦ k := by ext j; simp
  have ha1 : ((fun _ : Fin 1 ↦ k) + fun _ : Fin 1 ↦ (1 : ℤ)) = fun _ ↦ k + 1 := by ext j; simp
  have hθ0 : θ 0 = ξ 0 - (k : ℝ) := by simp [θ]
  simp only [q1Weight_apply, Fin.prod_univ_one, Fin.val_zero, ↓reduceIte, Fin.val_one,
    one_ne_zero, Nat.cast_zero, Nat.cast_one, ha0, ha1, hθ0]
  have hadd0 : (zLatticeVec (fun _ : Fin 1 ↦ k) + θ) 0 = ξ 0 := congrArg (fun v ↦ v 0) hadd
  rw [hadd0]

/-- For any 1D profile satisfying `u(0) = 1, u(1) = 3, u(2) = 2, u(3) = 4`, the piecewise constant
extension `Pu` takes the values `1, 3, 2, 4` on `[0, 1)`, `[1, 2)`, `[2, 3)`, `[3, 4)`. -/
theorem piecewiseConstExt_example1D_eq {u : (Fin 1 → ℤ) → ℝ}
    (hu0 : u (fun _ ↦ 0) = 1) (hu1 : u (fun _ ↦ 1) = 3)
    (hu2 : u (fun _ ↦ 2) = 2) (hu3 : u (fun _ ↦ 3) = 4) (ξ : EuclideanSpace ℝ (Fin 1)) :
    (ξ 0 ∈ Set.Ico (0 : ℝ) 1 → piecewiseConstExt u ξ = 1) ∧
    (ξ 0 ∈ Set.Ico (1 : ℝ) 2 → piecewiseConstExt u ξ = 3) ∧
    (ξ 0 ∈ Set.Ico (2 : ℝ) 3 → piecewiseConstExt u ξ = 2) ∧
    (ξ 0 ∈ Set.Ico (3 : ℝ) 4 → piecewiseConstExt u ξ = 4) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa [hu0] using piecewiseConstExt_1D_Ico u 0 (by simpa using h)
  · simpa [hu1] using piecewiseConstExt_1D_Ico u 1 (by norm_num; exact h)
  · simpa [hu2] using piecewiseConstExt_1D_Ico u 2 (by norm_num; exact h)
  · simpa [hu3] using piecewiseConstExt_1D_Ico u 3 (by norm_num; exact h)

/-- For any 1D profile satisfying `u(0) = 1, u(1) = 3, u(2) = 2, u(3) = 4`, the `Q₁` interpolant
`Iu` equals `1 + 2ξ` on `[0, 1]`, `4 - ξ` on `[1, 2]`, and `2ξ - 2` on `[2, 3]`. -/
theorem q1Interpolant_example1D_eq {u : (Fin 1 → ℤ) → ℝ}
    (hu0 : u (fun _ ↦ 0) = 1) (hu1 : u (fun _ ↦ 1) = 3)
    (hu2 : u (fun _ ↦ 2) = 2) (hu3 : u (fun _ ↦ 3) = 4) (ξ : EuclideanSpace ℝ (Fin 1)) :
    (ξ 0 ∈ Set.Icc (0 : ℝ) 1 → q1Interpolant u ξ = 1 + 2 * ξ 0) ∧
    (ξ 0 ∈ Set.Icc (1 : ℝ) 2 → q1Interpolant u ξ = 4 - ξ 0) ∧
    (ξ 0 ∈ Set.Icc (2 : ℝ) 3 → q1Interpolant u ξ = 2 * ξ 0 - 2) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [q1Interpolant_1D_Icc u 0 (by simpa using h)]
    simp only [Int.cast_zero, zero_add, hu0, hu1]; ring
  · rw [q1Interpolant_1D_Icc u 1 (by norm_num; exact h)]
    have h2 : (fun _ : Fin 1 ↦ (1 : ℤ) + 1) = fun _ ↦ 2 := rfl
    rw [h2, hu1, hu2]; push_cast; ring
  · rw [q1Interpolant_1D_Icc u 2 (by norm_num; exact h)]
    have h3 : (fun _ : Fin 1 ↦ (2 : ℤ) + 1) = fun _ ↦ 3 := rfl
    rw [h3, hu2, hu3]; push_cast; ring

/-- Instantiation of the 1D piecewise constant example on `exampleProfile1D`. -/
theorem piecewiseConstExt_exampleProfile1D (ξ : EuclideanSpace ℝ (Fin 1)) :
    (ξ 0 ∈ Set.Ico (0 : ℝ) 1 → piecewiseConstExt exampleProfile1D ξ = 1) ∧
    (ξ 0 ∈ Set.Ico (1 : ℝ) 2 → piecewiseConstExt exampleProfile1D ξ = 3) ∧
    (ξ 0 ∈ Set.Ico (2 : ℝ) 3 → piecewiseConstExt exampleProfile1D ξ = 2) ∧
    (ξ 0 ∈ Set.Ico (3 : ℝ) 4 → piecewiseConstExt exampleProfile1D ξ = 4) :=
  piecewiseConstExt_example1D_eq exampleProfile1D_zero exampleProfile1D_one
    exampleProfile1D_two exampleProfile1D_three ξ

/-- Instantiation of the 1D `Q₁` interpolant example on `exampleProfile1D`. -/
theorem q1Interpolant_exampleProfile1D (ξ : EuclideanSpace ℝ (Fin 1)) :
    (ξ 0 ∈ Set.Icc (0 : ℝ) 1 → q1Interpolant exampleProfile1D ξ = 1 + 2 * ξ 0) ∧
    (ξ 0 ∈ Set.Icc (1 : ℝ) 2 → q1Interpolant exampleProfile1D ξ = 4 - ξ 0) ∧
    (ξ 0 ∈ Set.Icc (2 : ℝ) 3 → q1Interpolant exampleProfile1D ξ = 2 * ξ 0 - 2) :=
  q1Interpolant_example1D_eq exampleProfile1D_zero exampleProfile1D_one
    exampleProfile1D_two exampleProfile1D_three ξ

end Example1D

/-! ### 2. Face weights, classical a.e. gradient, and weak derivative -/

section WeakGradient

/-- Codimension-1 face weight `λ_μ^{(i)}(θ) = ∏_{j ≠ i} θ_j^{μ_j} (1 - θ_j)^{1 - μ_j}`. -/
def q1WeightFace {N : ℕ} (i : Fin N) (μ : Fin N → Fin 2) (θ : Fin N → ℝ) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, if (μ j : ℕ) = 0 then 1 - θ j else θ j

/-- Definitional unfolding of `q1WeightFace`. -/
lemma q1WeightFace_def {N : ℕ} (i : Fin N) (μ : Fin N → Fin 2) :
    q1WeightFace i μ =
      fun θ ↦ ∏ j ∈ Finset.univ.erase i, if (μ j : ℕ) = 0 then 1 - θ j else θ j := by
  rfl

/-- Pointwise evaluation of `q1WeightFace`. -/
@[simp, grind =]
lemma q1WeightFace_apply {N : ℕ} (i : Fin N) (μ : Fin N → Fin 2) (θ : Fin N → ℝ) :
    q1WeightFace i μ θ =
      ∏ j ∈ Finset.univ.erase i, if (μ j : ℕ) = 0 then 1 - θ j else θ j := by
  rfl

/-- Set of cube vertices `μ ∈ {0, 1}^N` lying on the `i`-th base face `μ_i = 0`. -/
def q1FaceSet (N : ℕ) (i : Fin N) : Finset (Fin N → Fin 2) :=
  Finset.univ.filter (fun μ ↦ (μ i : ℕ) = 0)

/-- Definitional unfolding of `q1FaceSet`. -/
lemma q1FaceSet_def (N : ℕ) (i : Fin N) :
    q1FaceSet N i = Finset.univ.filter (fun μ : Fin N → Fin 2 ↦ (μ i : ℕ) = 0) := by
  rfl

/-- Membership characterization for `q1FaceSet`. -/
@[simp, grind =]
lemma mem_q1FaceSet_iff {N : ℕ} {i : Fin N} {μ : Fin N → Fin 2} :
    μ ∈ q1FaceSet N i ↔ (μ i : ℕ) = 0 := by
  simp [q1FaceSet_def]

/-- `q1WeightFace i μ θ` is nonnegative on `[0, 1]^N`. -/
theorem q1WeightFace_nonneg {N : ℕ} (i : Fin N) (μ : Fin N → Fin 2) {θ : Fin N → ℝ}
    (hθ : ∀ j, θ j ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ q1WeightFace i μ θ := by
  rw [q1WeightFace_apply]
  refine Finset.prod_nonneg fun j _ ↦ ?_
  split_ifs
  · linarith [(hθ j).2]
  · exact (hθ j).1

private lemma sum_q1FaceSet_equiv {N : ℕ} {α : Type*} [AddCommMonoid α] (i : Fin N)
    (g : (Fin N → Fin 2) → α) :
    ∑ μ ∈ q1FaceSet N i, g μ =
      ∑ ρ : {j : Fin N // j ≠ i} → Fin 2,
        g ((Equiv.piSplitAt i (fun _ : Fin N ↦ Fin 2)).symm (0, ρ)) := by
  let e := Equiv.piSplitAt i (fun _ : Fin N ↦ Fin 2)
  refine Finset.sum_bij (fun μ _ ↦ (e μ).2) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro μ₁ hμ₁ μ₂ hμ₂ h2
    apply e.injective
    refine Prod.ext ?_ h2
    have h1 : (μ₁ i : ℕ) = 0 := mem_q1FaceSet_iff.mp hμ₁
    have h2' : (μ₂ i : ℕ) = 0 := mem_q1FaceSet_iff.mp hμ₂
    change μ₁ i = μ₂ i
    exact Fin.ext (h1.trans h2'.symm)
  · intro ρ _
    refine ⟨e.symm (0, ρ), ?_, ?_⟩
    · rw [mem_q1FaceSet_iff]
      change ((e (e.symm (0, ρ))).1 : ℕ) = 0
      simp
    · change (e (e.symm (0, ρ))).2 = ρ
      simp
  · intro μ hμ
    have h0 : (e μ).1 = 0 := Fin.ext (mem_q1FaceSet_iff.mp hμ)
    have hpair : e μ = (0, (e μ).2) := Prod.ext h0 rfl
    have hrec : e.symm (0, (e μ).2) = μ := by rw [← hpair, e.symm_apply_apply]
    exact congrArg g hrec.symm

/-- The `i`-th base face `q1FaceSet N i` has cardinality `2 ^ (N - 1)`. -/
theorem card_q1FaceSet {N : ℕ} (i : Fin N) :
    (q1FaceSet N i).card = 2 ^ (N - 1) := by
  have h1 : (q1FaceSet N i).card = ∑ _μ ∈ q1FaceSet N i, (1 : ℕ) := by simp
  rw [h1, sum_q1FaceSet_equiv]
  simp [Fintype.card_subtype_compl]

/-- The face weights form a partition of unity `∑_{μ_i = 0} λ_μ^{(i)}(θ) = 1`. -/
theorem sum_q1WeightFace {N : ℕ} (i : Fin N) (θ : Fin N → ℝ) :
    ∑ μ ∈ q1FaceSet N i, q1WeightFace i μ θ = 1 := by
  rw [sum_q1FaceSet_equiv]
  have hrewrite : ∀ ρ : {j : Fin N // j ≠ i} → Fin 2,
      q1WeightFace i ((Equiv.piSplitAt i (fun _ : Fin N ↦ Fin 2)).symm (0, ρ)) θ =
        ∏ j : {j : Fin N // j ≠ i}, if (ρ j : ℕ) = 0 then 1 - θ j.1 else θ j.1 := by
    intro ρ
    rw [q1WeightFace_apply]
    refine Finset.prod_bij (fun j hj ↦ ⟨j, Finset.ne_of_mem_erase hj⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun j _ ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩)
      fun j hj ↦ ?_
    have hval : (Equiv.piSplitAt i (fun _ : Fin N ↦ Fin 2)).symm (0, ρ) j =
        ρ ⟨j, Finset.ne_of_mem_erase hj⟩ := by
      simp [Equiv.piSplitAt_symm_apply, Finset.ne_of_mem_erase hj]
    rw [hval]
  simp_rw [hrewrite]
  have h := (Fintype.prod_sum (fun (j : {j : Fin N // j ≠ i}) (b : Fin 2) ↦
    if (b : ℕ) = 0 then 1 - θ j.1 else θ j.1)).symm
  simpa [Fin.sum_univ_two] using h

/-- Each face weight integrates to `(1 / 2) ^ (N - 1)` over the closed unit cube. -/
theorem setIntegral_unitCube_q1WeightFace {N : ℕ} (i : Fin N) (μ : Fin N → Fin 2) :
    ∫ θ in unitCube N, q1WeightFace i μ (fun j ↦ θ j) = (1 / 2 : ℝ) ^ (N - 1) := by
  have hprod : ∀ θ : EuclideanSpace ℝ (Fin N),
      q1WeightFace i μ (fun j ↦ θ j) =
        ∏ j : Fin N, if j = i then (1 : ℝ) else (if (μ j : ℕ) = 0 then 1 - θ j else θ j) := by
    intro θ
    rw [q1WeightFace_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [↓reduceIte, one_mul]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hj)]
  simp_rw [hprod]
  rw [setIntegral_unitCube_prod (fun j t ↦
    if j = i then (1 : ℝ) else (if (μ j : ℕ) = 0 then 1 - t else t))]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hi_int : ∫ t in Set.Icc (0 : ℝ) 1,
      (if i = i then (1 : ℝ) else (if (μ i : ℕ) = 0 then 1 - t else t)) = 1 := by
    simp [Measure.real_def]
  rw [hi_int, one_mul]
  have hrest : ∀ j ∈ Finset.univ.erase i,
      ∫ t in Set.Icc (0 : ℝ) 1,
        (if j = i then (1 : ℝ) else (if (μ j : ℕ) = 0 then 1 - t else t)) = (1 / 2 : ℝ) := by
    intro j hj
    have hne : j ≠ i := Finset.ne_of_mem_erase hj
    simp only [hne, ↓reduceIte]
    split_ifs
    · exact setIntegral_Icc_zero_one_one_sub
    · exact setIntegral_Icc_zero_one_id
  rw [Finset.prod_congr rfl hrest, Finset.prod_const]
  simp

/-- Classical interior gradient vector field `∇Iu` of `q1Interpolant u`. -/
noncomputable def q1GradVec {N : ℕ} (u : (Fin N → ℤ) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun i : Fin N ↦
    ∑ μ ∈ q1FaceSet N i, q1WeightFace i μ (latticeFract ξ) *
      (u (latticeFloor ξ + (fun j ↦ ((μ j : ℕ) : ℤ)) + Pi.single i (1 : ℤ)) -
        u (latticeFloor ξ + fun j ↦ ((μ j : ℕ) : ℤ)))

/-- Definitional unfolding of `q1GradVec`. -/
lemma q1GradVec_def {N : ℕ} (u : (Fin N → ℤ) → ℝ) :
    q1GradVec u = fun ξ ↦ WithLp.toLp 2 fun i : Fin N ↦
      ∑ μ ∈ q1FaceSet N i, q1WeightFace i μ (latticeFract ξ) *
        (u (latticeFloor ξ + (fun j ↦ ((μ j : ℕ) : ℤ)) + Pi.single i (1 : ℤ)) -
          u (latticeFloor ξ + fun j ↦ ((μ j : ℕ) : ℤ))) := by
  rfl

/-- Coordinatewise evaluation of `q1GradVec`. -/
@[simp, grind =]
lemma q1GradVec_apply {N : ℕ} (u : (Fin N → ℤ) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    q1GradVec u ξ i =
      ∑ μ ∈ q1FaceSet N i, q1WeightFace i μ (latticeFract ξ) *
        (u (latticeFloor ξ + (fun j ↦ ((μ j : ℕ) : ℤ)) + Pi.single i (1 : ℤ)) -
          u (latticeFloor ξ + fun j ↦ ((μ j : ℕ) : ℤ))) := by
  rfl

/-- `q1GradVec` vanishes on the zero lattice function. -/
theorem q1GradVec_zero {N : ℕ} (ξ : EuclideanSpace ℝ (Fin N)) :
    q1GradVec (0 : (Fin N → ℤ) → ℝ) ξ = 0 := by
  ext i
  simp [q1GradVec_apply]

/-- Additivity of `q1GradVec` in the lattice function. -/
theorem q1GradVec_add {N : ℕ} (u v : (Fin N → ℤ) → ℝ) (ξ : EuclideanSpace ℝ (Fin N)) :
    q1GradVec (u + v) ξ = q1GradVec u ξ + q1GradVec v ξ := by
  ext i
  simp only [q1GradVec_apply, PiLp.add_apply, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  ring

/-- Subtractivity of `q1GradVec` in the lattice function. -/
theorem q1GradVec_sub {N : ℕ} (u v : (Fin N → ℤ) → ℝ) (ξ : EuclideanSpace ℝ (Fin N)) :
    q1GradVec (u - v) ξ = q1GradVec u ξ - q1GradVec v ξ := by
  ext i
  simp only [q1GradVec_apply, PiLp.sub_apply, Pi.sub_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  ring

/-- Scalar homogeneity of `q1GradVec` in the lattice function. -/
theorem q1GradVec_smul {N : ℕ} (c : ℝ) (u : (Fin N → ℤ) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin N)) :
    q1GradVec (c • u) ξ = c • q1GradVec u ξ := by
  ext i
  simp only [q1GradVec_apply, PiLp.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  ring

/-- `q1GradVec u` is measurable on `ℝ^N`. -/
theorem measurable_q1GradVec {N : ℕ} (u : (Fin N → ℤ) → ℝ) :
    Measurable (q1GradVec u) := by
  have hpi : Measurable (fun ξ : EuclideanSpace ℝ (Fin N) ↦ fun i : Fin N ↦ q1GradVec u ξ i) := by
    refine Measurable.of_eval fun i ↦ ?_
    simp_rw [q1GradVec_apply]
    refine Finset.measurable_sum _ fun μ _ ↦ Measurable.mul ?_ ?_
    · simp_rw [q1WeightFace_apply]
      refine Finset.measurable_prod _ fun j _ ↦ ?_
      have hj : Measurable (fun ξ : EuclideanSpace ℝ (Fin N) ↦ latticeFract ξ j) :=
        (measurable_pi_apply j).comp measurable_latticeFract
      split_ifs
      · exact measurable_const.sub hj
      · exact hj
    · exact (measurable_of_countable fun x : Fin N → ℤ ↦
        u (x + (fun j ↦ ((μ j : ℕ) : ℤ)) + Pi.single i (1 : ℤ)) -
          u (x + fun j ↦ ((μ j : ℕ) : ℤ))).comp measurable_latticeFloor
  exact (MeasurableEquiv.toLp 2 (Fin N → ℝ)).measurable.comp hpi

/-- The union of all unit-cube boundary hyperplanes `{ξ | ∃ i, Int.fract (ξ i) = 0}` has
Lebesgue measure zero. -/
theorem volume_latticeBoundary_eq_zero (N : ℕ) :
    volume {ξ : EuclideanSpace ℝ (Fin N) | ∃ i : Fin N, Int.fract (ξ i) = 0} = 0 := by
  have hsub : {ξ : EuclideanSpace ℝ (Fin N) | ∃ i : Fin N, Int.fract (ξ i) = 0} =
      ⋃ i : Fin N, ⋃ k : ℤ, {ξ : EuclideanSpace ℝ (Fin N) | ξ i = (k : ℝ)} := by
    ext ξ
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Int.fract_eq_zero_iff]
    constructor
    · rintro ⟨i, k, hk⟩; exact ⟨i, k, hk.symm⟩
    · rintro ⟨i, k, hk⟩; exact ⟨i, k, hk.symm⟩
  rw [hsub]
  refine measure_iUnion_null fun i ↦ measure_iUnion_null fun k ↦ ?_
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin N)) :=
    LinearMap.ker (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).toLinearMap
  have hne : K ≠ ⊤ := by
    intro htop
    have hmem : EuclideanSpace.single i (1 : ℝ) ∈ K := htop ▸ Submodule.mem_top
    have h1 : (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin N)) i = 0 := hmem
    simp at h1
  have hshift : {ξ : EuclideanSpace ℝ (Fin N) | ξ i = (k : ℝ)} =
      ((k : ℝ) • EuclideanSpace.single i (1 : ℝ)) +ᵥ (K : Set (EuclideanSpace ℝ (Fin N))) := by
    ext ξ
    have hproj : ∀ v : EuclideanSpace ℝ (Fin N),
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) v = v i := fun _ ↦ rfl
    have hsingle : (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin N)) i = 1 := by
      simp [EuclideanSpace.single]
    simp only [Set.mem_ofPred_eq, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add,
      SetLike.mem_coe, K, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hproj,
      PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, hsingle, mul_one]
    constructor <;> intro h <;> linarith
  rw [hshift, measure_vadd]
  exact Measure.addHaar_submodule volume K hne

private lemma hasFDerivAt_finset_prod {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq ι] (s : Finset ι) (f : ι → E → ℝ) (f' : ι → E →L[ℝ] ℝ) (x : E)
    (hf : ∀ i ∈ s, HasFDerivAt (f i) (f' i) x) :
    HasFDerivAt (fun y ↦ ∏ i ∈ s, f i y)
      (∑ i ∈ s, (∏ j ∈ s.erase i, f j x) • f' i) x := by
  induction s using Finset.induction_on with
  | empty => simpa using hasFDerivAt_const (1 : ℝ) x
  | insert i s hi ih =>
    have hfi : HasFDerivAt (f i) (f' i) x := hf i (Finset.mem_insert_self i s)
    have hfs := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hmul := hfi.mul hfs
    have heq_fn : (fun y ↦ ∏ j ∈ insert i s, f j y) = fun y ↦ f i y * ∏ j ∈ s, f j y := by
      ext y; exact Finset.prod_insert hi
    rw [heq_fn]
    convert hmul using 1
    rw [Finset.sum_insert hi, Finset.erase_insert hi, Finset.smul_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hne : i ≠ j := fun h ↦ hi (h ▸ hj)
    rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [hi]), mul_smul]

private lemma euclideanProj_eq_innerSL {N : ℕ} (j : Fin N) :
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) =
      innerSL ℝ (EuclideanSpace.single j (1 : ℝ)) := by
  ext v
  simp [EuclideanSpace.inner_single_left]

private lemma hasFDerivAt_q1CellTerm {N : ℕ} (u : (Fin N → ℤ) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin N)) (ν : Fin N → Fin 2) :
    HasFDerivAt
      (fun η : EuclideanSpace ℝ (Fin N) ↦
        q1Weight ν (fun j ↦ η j - (latticeFloor ξ j : ℝ)) *
          u (latticeFloor ξ + fun j ↦ ((ν j : ℕ) : ℤ)))
      (∑ i : Fin N,
        ((if (ν i : ℕ) = 0 then (-1 : ℝ) else 1) * q1WeightFace i ν (latticeFract ξ) *
          u (latticeFloor ξ + fun j ↦ ((ν j : ℕ) : ℤ))) •
          innerSL ℝ (EuclideanSpace.single i (1 : ℝ))) ξ := by
  let x := latticeFloor ξ
  have hfac : ∀ j : Fin N,
      HasFDerivAt
        (fun η : EuclideanSpace ℝ (Fin N) ↦
          if (ν j : ℕ) = 0 then 1 - (η j - (x j : ℝ)) else (η j - (x j : ℝ)))
        ((if (ν j : ℕ) = 0 then (-1 : ℝ) else 1) •
          innerSL ℝ (EuclideanSpace.single j (1 : ℝ))) ξ := by
    intro j
    have hproj : HasFDerivAt (fun η : EuclideanSpace ℝ (Fin N) ↦ η j - (x j : ℝ))
        (innerSL ℝ (EuclideanSpace.single j (1 : ℝ))) ξ := by
      have hp0 : HasFDerivAt (fun η : EuclideanSpace ℝ (Fin N) ↦ η j)
          (innerSL ℝ (EuclideanSpace.single j (1 : ℝ))) ξ := by
        rw [← euclideanProj_eq_innerSL j]
        exact (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).hasFDerivAt
      exact hp0.sub_const (x j : ℝ)
    split_ifs
    · have hsub := (hasFDerivAt_const (1 : ℝ) ξ).sub hproj
      have hderiv : (0 : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) -
          innerSL ℝ (EuclideanSpace.single j (1 : ℝ)) =
          (-1 : ℝ) • innerSL ℝ (EuclideanSpace.single j (1 : ℝ)) := by
        ext v; simp
      rwa [hderiv] at hsub
    · simpa using hproj
  have hprod := hasFDerivAt_finset_prod Finset.univ
    (fun j η ↦ if (ν j : ℕ) = 0 then 1 - (η j - (x j : ℝ)) else (η j - (x j : ℝ)))
    (fun j ↦ (if (ν j : ℕ) = 0 then (-1 : ℝ) else 1) •
      innerSL ℝ (EuclideanSpace.single j (1 : ℝ))) ξ (fun j _ ↦ hfac j)
  have hmul := hprod.mul_const (u (x + fun j ↦ ((ν j : ℕ) : ℤ)))
  have hfn_eq : (fun η : EuclideanSpace ℝ (Fin N) ↦
      q1Weight ν (fun j ↦ η j - (x j : ℝ)) * u (x + fun j ↦ ((ν j : ℕ) : ℤ))) =
      fun η ↦ (∏ j : Fin N, if (ν j : ℕ) = 0 then 1 - (η j - (x j : ℝ)) else
        (η j - (x j : ℝ))) * u (x + fun j ↦ ((ν j : ℕ) : ℤ)) := by
    ext η; simp [q1Weight_apply]
  have hder_eq : (∑ i : Fin N,
        ((if (ν i : ℕ) = 0 then (-1 : ℝ) else 1) * q1WeightFace i ν (latticeFract ξ) *
          u (x + fun j ↦ ((ν j : ℕ) : ℤ))) •
          innerSL ℝ (EuclideanSpace.single i (1 : ℝ))) =
      u (x + fun j ↦ ((ν j : ℕ) : ℤ)) •
        ∑ i : Fin N, (∏ j ∈ Finset.univ.erase i,
          if (ν j : ℕ) = 0 then 1 - (ξ j - (x j : ℝ)) else (ξ j - (x j : ℝ))) •
            ((if (ν i : ℕ) = 0 then (-1 : ℝ) else 1) •
              innerSL ℝ (EuclideanSpace.single i (1 : ℝ))) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hwf : (∏ j ∈ Finset.univ.erase i,
        if (ν j : ℕ) = 0 then 1 - (ξ j - (x j : ℝ)) else (ξ j - (x j : ℝ))) =
        q1WeightFace i ν (latticeFract ξ) := by
      rw [q1WeightFace_apply]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hsub : ξ j - (x j : ℝ) = latticeFract ξ j := by
        dsimp only [x]
        rw [latticeFloor_apply, latticeFract_apply]
        exact Int.self_sub_floor (ξ j)
      rw [hsub]
    rw [hwf, smul_smul, smul_smul]
    congr 1; ring
  rw [hfn_eq, hder_eq]
  exact hmul

private lemma innerSL_q1GradVec_eq_sum {N : ℕ} (u : (Fin N → ℤ) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin N)) :
    innerSL ℝ (q1GradVec u ξ) =
      ∑ ν : Fin N → Fin 2, ∑ i : Fin N,
        ((if (ν i : ℕ) = 0 then (-1 : ℝ) else 1) * q1WeightFace i ν (latticeFract ξ) *
          u (latticeFloor ξ + fun j ↦ ((ν j : ℕ) : ℤ))) •
          innerSL ℝ (EuclideanSpace.single i (1 : ℝ)) := by
  let x := latticeFloor ξ
  rw [Finset.sum_comm]
  have hlin : innerSL ℝ (q1GradVec u ξ) =
      ∑ i : Fin N, (q1GradVec u ξ i) • innerSL ℝ (EuclideanSpace.single i (1 : ℝ)) := by
    ext v
    have hL : innerSL ℝ (q1GradVec u ξ) v = ∑ i : Fin N, v i * q1GradVec u ξ i := by
      rw [innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct]
    have hR : (∑ i : Fin N, (q1GradVec u ξ i) • innerSL ℝ (EuclideanSpace.single i (1 : ℝ))) v =
        ∑ i : Fin N, q1GradVec u ξ i * v i := by
      simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
        Pi.smul_apply, smul_eq_mul, innerSL_apply_apply, EuclideanSpace.inner_single_left,
        starRingEnd_apply, star_one, one_mul]
    rw [hL, hR]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hlin]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_smul]
  congr 1
  rw [q1GradVec_apply]
  let e := Equiv.piSplitAt i (fun _ : Fin N ↦ Fin 2)
  rw [Fintype.sum_equiv e _
    (fun p : Fin 2 × ({j : Fin N // j ≠ i} → Fin 2) ↦
      (if (p.1 : ℕ) = 0 then (-1 : ℝ) else 1) * q1WeightFace i (e.symm p) (latticeFract ξ) *
        u (x + fun j ↦ ((e.symm p j : ℕ) : ℤ)))
    (fun ν ↦ by
      have hsym : e.symm (e ν) = ν := e.symm_apply_apply ν
      have hfst : (e ν).1 = ν i := rfl
      rw [hsym, hfst])]
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, sum_q1FaceSet_equiv]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  have hw_eq : q1WeightFace i (e.symm (1, ρ)) (latticeFract ξ) =
      q1WeightFace i (e.symm (0, ρ)) (latticeFract ξ) := by
    simp only [q1WeightFace_apply]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hne : j ≠ i := Finset.ne_of_mem_erase hj
    simp [e, Equiv.piSplitAt_symm_apply, hne]
  have hidx : (fun j : Fin N ↦ ((e.symm (1, ρ) j : ℕ) : ℤ)) =
      (fun j : Fin N ↦ ((e.symm (0, ρ) j : ℕ) : ℤ)) + Pi.single i (1 : ℤ) := by
    ext j
    by_cases hji : j = i
    · subst hji
      simp [e, Equiv.piSplitAt_symm_apply]
    · simp [e, Equiv.piSplitAt_symm_apply, hji]
  rw [hw_eq, hidx, ← add_assoc]
  simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero]
  ring

/-- At every open-cube interior point `ξ` (`∀ i, 0 < Int.fract (ξ i)`), `q1Interpolant u` has
Fréchet derivative `innerSL ℝ (q1GradVec u ξ)`. -/
theorem hasFDerivAt_q1Interpolant_of_fract_pos {N : ℕ} (u : (Fin N → ℤ) → ℝ)
    {ξ : EuclideanSpace ℝ (Fin N)} (hξ : ∀ i : Fin N, 0 < Int.fract (ξ i)) :
    HasFDerivAt (q1Interpolant u) (innerSL ℝ (q1GradVec u ξ)) ξ := by
  let x := latticeFloor ξ
  let U : Set (EuclideanSpace ℝ (Fin N)) :=
    {η | ∀ i : Fin N, (x i : ℝ) < η i ∧ η i < (x i : ℝ) + 1}
  have hU_open : IsOpen U := by
    have h1 : U = ⋂ i : Fin N, (fun η : EuclideanSpace ℝ (Fin N) ↦ η i) ⁻¹'
        Set.Ioo (x i : ℝ) ((x i : ℝ) + 1) := by
      ext η; simp [U, Set.mem_Ioo]
    rw [h1]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (EuclideanSpace.proj i).continuous
  have hξ_U : ξ ∈ U := fun i ↦ by
    have hfr := hξ i
    have heq := Int.floor_add_fract (ξ i)
    have hlt := Int.fract_lt_one (ξ i)
    have hxi : x i = ⌊ξ i⌋ := latticeFloor_apply ξ i
    rw [hxi]
    exact ⟨by linarith, by linarith⟩
  have hev : q1Interpolant u =ᶠ[𝓝 ξ] q1CellPoly u x := by
    filter_upwards [hU_open.mem_nhds hξ_U] with η hη
    refine q1Interpolant_eq_q1CellPoly u x ⟨η - zLatticeVec x, fun i ↦ ?_, by simp [vadd_eq_add]⟩
    simp only [PiLp.sub_apply, zLatticeVec_apply, Set.mem_Icc]
    exact ⟨by linarith [(hη i).1], by linarith [(hη i).2]⟩
  refine HasFDerivAt.congr_of_eventuallyEq ?_ hev
  have hsum := HasFDerivAt.sum (u := Finset.univ) fun ν _ ↦ hasFDerivAt_q1CellTerm u ξ ν
  have hfn_sum : q1CellPoly u x =
      ∑ ν : Fin N → Fin 2, fun η : EuclideanSpace ℝ (Fin N) ↦
        q1Weight ν (fun j ↦ η j - (x j : ℝ)) * u (x + fun j ↦ ((ν j : ℕ) : ℤ)) := by
    ext η; simp [q1CellPoly_apply]
  rw [hfn_sum, innerSL_q1GradVec_eq_sum u ξ]
  exact hsum

/-- `q1Interpolant u` is Fréchet differentiable with gradient `q1GradVec u` almost everywhere. -/
theorem ae_hasFDerivAt_q1Interpolant {N : ℕ} (u : (Fin N → ℤ) → ℝ) :
    ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin N))),
      HasFDerivAt (q1Interpolant u) (innerSL ℝ (q1GradVec u ξ)) ξ := by
  have hnull : volume {ξ : EuclideanSpace ℝ (Fin N) | ∃ i : Fin N, Int.fract (ξ i) = 0} = 0 :=
    volume_latticeBoundary_eq_zero N
  filter_upwards [compl_mem_ae_iff.mpr hnull] with ξ hξ
  refine hasFDerivAt_q1Interpolant_of_fract_pos u fun i ↦ ?_
  have hne : Int.fract (ξ i) ≠ 0 := fun h0 ↦ hξ ⟨i, h0⟩
  exact lt_of_le_of_ne (Int.fract_nonneg _) hne.symm

/-- `q1GradVec u` is the weak gradient of `q1Interpolant u` on all of `ℝ^N`. -/
theorem hasWeakFDerivOn_q1Interpolant {N : ℕ} (u : (Fin N → ℤ) → ℝ) :
    TauCeti.HasWeakFDerivOn volume ⊤ (q1Interpolant u)
      (fun ξ ↦ innerSL ℝ (q1GradVec u ξ)) :=
  (locallyLipschitzOn_top_q1Interpolant u).hasWeakFDerivOn
    ((ae_hasFDerivAt_q1Interpolant u).mono fun _ h _ ↦ h)

end WeakGradient

end Papers.arxiv_2609_18142
