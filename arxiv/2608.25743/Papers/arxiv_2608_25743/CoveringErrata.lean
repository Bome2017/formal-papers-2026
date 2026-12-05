module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Kohler, Adam Krzyżak, Vincent
   Molinero Römer, "Learning of deep neural network regression estimates using gradient descent
   with pruning", arXiv:2608.25743 (v1), https://arxiv.org/abs/2608.25743. Original paper
   copyright (c) 2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_25743.Defs
public import Papers.arxiv_2608_25743.CoveringNumbers

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.StdBasis

/-!
# Manifold Witness and Disproof of Unpruned Lemma 15 (`le15`)

This module provides:
1. A compact `1`-dimensional Lipschitz manifold `squareBoundary ⊆ [-1, 1]^2`
   (`isLipschitzManifold_squareBoundary`).
2. A standard-Lean-axioms-only counterexample to the unpruned covering-number claim in
   `neurogradprun6.tex` (`arXiv:2608.25743v1`):
   - **Lemma 15 (, lines 4828–4862)**: `le15_unpruned_disproof` refutes the
     unpruned covering number bound (omitting `(\ref{le4eq4})` / `IsActiveBoundedBy`) on
     `squareBoundary` using logistic-shift linear independence and Walsh–Hadamard codes.

## Source correspondence (`neurogradprun6.tex`, `arXiv:2608.25743v1`)

- Section 5.8 (, lines 4828–4862): `le15_unpruned_disproof`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2608_25743

/-! ### Non-Degenerate Compact 1-Manifold `squareBoundary ⊂ ℝ²` -/

section SquareManifold

/-- Boundary of `[-1, 1]^2` in `EuclideanSpace ℝ (Fin 2)`. -/
def squareBoundary : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | (|x 0| = 1 ∧ |x 1| ≤ 1) ∨ (|x 1| = 1 ∧ |x 0| ≤ 1)}

lemma mem_squareBoundary_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ squareBoundary ↔ (|x 0| = 1 ∧ |x 1| ≤ 1) ∨ (|x 1| = 1 ∧ |x 0| ≤ 1) := Iff.rfl

lemma squareBoundary_subset_closedCube : squareBoundary ⊆ closedCube 2 1 := by
  intro x hx
  rw [mem_closedCube_iff_abs_le]
  intro i
  fin_cases i
  · rcases hx with ⟨h0, _⟩ | ⟨_, h0⟩
    · exact h0.le
    · exact h0
  · rcases hx with ⟨_, h1⟩ | ⟨h1, _⟩
    · exact h1
    · exact h1.le

lemma isClosed_squareBoundary : IsClosed squareBoundary := by
  have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 0| :=
    continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)
  have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 1| :=
    continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)
  have hA : IsClosed {x : EuclideanSpace ℝ (Fin 2) | |x 0| = 1 ∧ |x 1| ≤ 1} :=
    (isClosed_eq h0 continuous_const).inter (isClosed_le h1 continuous_const)
  have hB : IsClosed {x : EuclideanSpace ℝ (Fin 2) | |x 1| = 1 ∧ |x 0| ≤ 1} :=
    (isClosed_eq h1 continuous_const).inter (isClosed_le h0 continuous_const)
  exact hA.union hB

lemma isCompact_squareBoundary : IsCompact squareBoundary :=
  (isCompact_closedCube 2 1).of_isClosed_subset isClosed_squareBoundary
    squareBoundary_subset_closedCube

private noncomputable def rot90Fun (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then -x 1 else x 0

private lemma rot90Fun_apply_zero (x : EuclideanSpace ℝ (Fin 2)) : rot90Fun x 0 = -x 1 := rfl

private lemma rot90Fun_apply_one (x : EuclideanSpace ℝ (Fin 2)) : rot90Fun x 1 = x 0 := rfl

private noncomputable def rot90Equiv :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun := rot90Fun
  map_add' x y := by
    ext i; fin_cases i
    · simp [rot90Fun]; ring
    · simp [rot90Fun]
  map_smul' c x := by ext i; fin_cases i <;> simp [rot90Fun]
  invFun x := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then x 1 else -x 0
  left_inv x := by ext i; fin_cases i <;> simp [rot90Fun]
  right_inv x := by ext i; fin_cases i <;> simp [rot90Fun]
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    change (rot90Fun x 0) ^ 2 + (rot90Fun x 1) ^ 2 = x 0 ^ 2 + x 1 ^ 2
    rw [rot90Fun_apply_zero, rot90Fun_apply_one, neg_sq, add_comm]

private lemma mem_squareBoundary_rot90Equiv_iff (x : EuclideanSpace ℝ (Fin 2)) :
    rot90Equiv x ∈ squareBoundary ↔ x ∈ squareBoundary := by
  have h0 : rot90Equiv x 0 = -x 1 := rfl
  have h1 : rot90Equiv x 1 = x 0 := rfl
  rw [mem_squareBoundary_iff, mem_squareBoundary_iff, h0, h1, abs_neg]
  exact or_comm

private lemma mem_squareBoundary_pow_iff (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    (rot90Equiv ^ k) x ∈ squareBoundary ↔ x ∈ squareBoundary := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', LinearIsometryEquiv.coe_mul, Function.comp_apply,
      mem_squareBoundary_rot90Equiv_iff, ih]

private lemma rot90Equiv_pow_four (x : EuclideanSpace ℝ (Fin 2)) :
    (rot90Equiv ^ 4) x = x := by
  have h1 : ∀ y : EuclideanSpace ℝ (Fin 2), (rot90Equiv ^ 2) y = -y := fun y ↦ by
    ext i
    rw [pow_two, LinearIsometryEquiv.coe_mul, Function.comp_apply]
    fin_cases i
    · change rot90Fun (rot90Fun y) 0 = (-y) 0
      simp [rot90Fun]
    · change rot90Fun (rot90Fun y) 1 = (-y) 1
      simp [rot90Fun]
  rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, LinearIsometryEquiv.coe_mul, Function.comp_apply,
    h1, h1, neg_neg]

private noncomputable def squareChart0 (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦
    if i = 0 then (if t ≤ 1 / 2 then 3 * t - 1 / 2 else 1)
    else (if t ≤ 1 / 2 then 1 else 1 - 3 * (t - 1 / 2))

private lemma squareChart0_apply_zero (t : ℝ) :
    squareChart0 t 0 = if t ≤ 1 / 2 then 3 * t - 1 / 2 else 1 := rfl

private lemma squareChart0_apply_one (t : ℝ) :
    squareChart0 t 1 = if t ≤ 1 / 2 then 1 else 1 - 3 * (t - 1 / 2) := rfl

private lemma squareChart0_biLipschitz :
    ∀ t₁ ∈ Set.Icc (0 : ℝ) 1, ∀ t₂ ∈ Set.Icc (0 : ℝ) 1,
      2 * |t₁ - t₂| ≤ ‖squareChart0 t₁ - squareChart0 t₂‖ ∧
        ‖squareChart0 t₁ - squareChart0 t₂‖ ≤ 3 * |t₁ - t₂| := by
  have hordered : ∀ t₁ ∈ Set.Icc (0 : ℝ) 1, ∀ t₂ ∈ Set.Icc (0 : ℝ) 1, t₁ ≤ t₂ →
      2 * (t₂ - t₁) ≤ ‖squareChart0 t₁ - squareChart0 t₂‖ ∧
        ‖squareChart0 t₁ - squareChart0 t₂‖ ≤ 3 * (t₂ - t₁) := by
    intro t₁ ht₁ t₂ ht₂ hle
    have hsq_iff : ∀ s : ℝ, 0 ≤ s →
        (4 * (t₂ - t₁) ^ 2 ≤ s ^ 2 ∧ s ^ 2 ≤ 9 * (t₂ - t₁) ^ 2) →
        2 * (t₂ - t₁) ≤ s ∧ s ≤ 3 * (t₂ - t₁) := fun s hs ⟨hlo, hhi⟩ ↦ by
      have ht_nn : 0 ≤ t₂ - t₁ := sub_nonneg.mpr hle
      exact ⟨le_of_sq_le_sq (by nlinarith) hs, le_of_sq_le_sq (by nlinarith) (by linarith)⟩
    refine hsq_iff _ (norm_nonneg _) ?_
    rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 ↦ ℝ)]
    simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs,
      squareChart0_apply_zero, squareChart0_apply_one]
    by_cases h1 : t₁ ≤ 1 / 2 <;> by_cases h2 : t₂ ≤ 1 / 2
    · simp only [h1, h2, ↓reduceIte, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, add_zero]
      constructor <;> nlinarith
    · simp only [h1, h2, ↓reduceIte]
      have ha : 0 ≤ 1 / 2 - t₁ := by linarith
      have hb : 0 ≤ t₂ - 1 / 2 := by linarith
      have h2ab : 2 * ((1 / 2 - t₁) * (t₂ - 1 / 2)) ≤ (1 / 2 - t₁) ^ 2 + (t₂ - 1 / 2) ^ 2 := by
        nlinarith [sq_nonneg ((1 / 2 - t₁) - (t₂ - 1 / 2))]
      constructor <;> nlinarith
    · exfalso; linarith
    · simp only [h1, h2, ↓reduceIte, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_add]
      constructor <;> nlinarith
  intro t₁ ht₁ t₂ ht₂
  rcases le_total t₁ t₂ with hle | hle
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact hordered t₁ ht₁ t₂ ht₂ hle
  · rw [abs_of_nonneg (sub_nonneg.mpr hle), norm_sub_rev]
    exact hordered t₂ ht₂ t₁ ht₁ hle

/-- The boundary `squareBoundary` of `[-1, 1]^2` is a `1`-dimensional compact Lipschitz
manifold in `ℝ^2` with `4` charts and bi-Lipschitz constants `(2, 3)`. -/
theorem isLipschitzManifold_squareBoundary :
    IsLipschitzManifold 2 1 4 2 3 squareBoundary := by
  refine ⟨le_rfl, by norm_num, by norm_num, isCompact_squareBoundary, by norm_num, by norm_num,
    ?_⟩
  let U0 : Set (EuclideanSpace ℝ (Fin 2)) := {x | -1 / 2 < x 0 ∧ -1 / 2 < x 1}
  have hU0_open : IsOpen U0 :=
    (isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).inter
      (isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))
  let U : Fin 4 → Set (EuclideanSpace ℝ (Fin 2)) := fun l ↦ (rot90Equiv ^ l.1) '' U0
  let ψ : Fin 4 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) :=
    fun l u ↦ (rot90Equiv ^ l.1) (squareChart0 (u 0))
  refine ⟨U, ψ, ?_, ?_, ?_, ?_⟩
  · intro l
    exact ((rot90Equiv ^ l.1).toHomeomorph.isOpen_image).mpr hU0_open
  · intro x _
    rcases le_total 0 (x 0) with hx0 | hx0 <;> rcases le_total 0 (x 1) with hx1 | hx1
    · refine Set.mem_iUnion.mpr ⟨0, x, ⟨by linarith, by linarith⟩, by simp⟩
    · refine Set.mem_iUnion.mpr ⟨3, rot90Equiv x, ?_, ?_⟩
      · change -1 / 2 < rot90Equiv x 0 ∧ -1 / 2 < rot90Equiv x 1
        have h0 : rot90Equiv x 0 = -x 1 := rfl
        have h1 : rot90Equiv x 1 = x 0 := rfl
        rw [h0, h1]
        exact ⟨by linarith, by linarith⟩
      · simpa [pow_succ'] using rot90Equiv_pow_four x
    · refine Set.mem_iUnion.mpr ⟨1, rot90Equiv.symm x, ?_, ?_⟩
      · change -1 / 2 < rot90Equiv.symm x 0 ∧ -1 / 2 < rot90Equiv.symm x 1
        have h0 : rot90Equiv.symm x 0 = x 1 := rfl
        have h1 : rot90Equiv.symm x 1 = -x 0 := rfl
        rw [h0, h1]
        exact ⟨by linarith, by linarith⟩
      · simp
    · refine Set.mem_iUnion.mpr ⟨2, -x, ⟨by simp; linarith, by simp; linarith⟩, ?_⟩
      ext i
      change (rot90Equiv ^ 2) (-x) i = x i
      rw [pow_two, LinearIsometryEquiv.coe_mul, Function.comp_apply]
      change rot90Fun (rot90Fun (-x)) i = x i
      fin_cases i <;> simp [rot90Fun]
  · intro l
    rw [biLipschitzOnWith_iff_se3de1 (by norm_num) (by norm_num)]
    intro u₁ hu₁ u₂ hu₂
    have hnorm_u : ‖u₁ - u₂‖ = |u₁ 0 - u₂ 0| := by
      rw [EuclideanSpace.norm_eq]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
        PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
    have hnorm_rot :
        ‖(rot90Equiv ^ l.1) (squareChart0 (u₁ 0)) -
            (rot90Equiv ^ l.1) (squareChart0 (u₂ 0))‖ =
          ‖squareChart0 (u₁ 0) - squareChart0 (u₂ 0)‖ := by
      rw [← map_sub, (rot90Equiv ^ l.1).norm_map]
    rw [hnorm_u, show ψ l u₁ - ψ l u₂ = _ from rfl, hnorm_rot]
    exact squareChart0_biLipschitz (u₁ 0) (hu₁ 0) (u₂ 0) (hu₂ 0)
  · intro l
    have himg0 : squareChart0 '' Set.Ioo (0 : ℝ) 1 = squareBoundary ∩ U0 := by
      ext y
      constructor
      · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
        refine ⟨?_, ?_⟩
        · by_cases ht : t ≤ 1 / 2
          · refine Or.inr ⟨?_, ?_⟩
            · simp only [squareChart0_apply_one, ht, ↓reduceIte, abs_one]
            · simp only [squareChart0_apply_zero, ht, ↓reduceIte, abs_le]; constructor <;> linarith
          · refine Or.inl ⟨?_, ?_⟩
            · simp only [squareChart0_apply_zero, ht, ↓reduceIte, abs_one]
            · simp only [squareChart0_apply_one, ht, ↓reduceIte, abs_le]; constructor <;> linarith
        · change -1 / 2 < squareChart0 t 0 ∧ -1 / 2 < squareChart0 t 1
          by_cases ht : t ≤ 1 / 2
          · simp only [squareChart0_apply_zero, squareChart0_apply_one, ht, ↓reduceIte]
            constructor <;> linarith
          · simp only [squareChart0_apply_zero, squareChart0_apply_one, ht, ↓reduceIte]
            constructor <;> linarith
      · rintro ⟨hyB, hy0, hy1⟩
        rcases hyB with ⟨h0, h1⟩ | ⟨h1, h0⟩
        · have hy0_eq : y 0 = 1 := by
            rcases eq_or_eq_neg_of_abs_eq h0 with h | h
            · exact h
            · linarith
          have hy1_le : y 1 ≤ 1 := (abs_le.mp h1).2
          let t := 1 / 2 + (1 - y 1) / 3
          refine ⟨t, ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩, ?_⟩
          ext i
          fin_cases i <;> dsimp
          · rw [squareChart0_apply_zero]
            rcases eq_or_lt_of_le hy1_le with heq | hlt
            · have ht : t = 1 / 2 := by dsimp [t]; linarith
              simp only [ht, hy0_eq]; norm_num
            · have ht : ¬ (t ≤ 1 / 2) := by dsimp [t]; linarith
              simp only [ht, ↓reduceIte, hy0_eq]
          · rw [squareChart0_apply_one]
            rcases eq_or_lt_of_le hy1_le with heq | hlt
            · have ht : t = 1 / 2 := by dsimp [t]; linarith
              simp only [ht.le, ↓reduceIte, heq]
            · have ht : ¬ (t ≤ 1 / 2) := by dsimp [t]; linarith
              simp only [ht, ↓reduceIte]; dsimp [t]; ring
        · have hy1_eq : y 1 = 1 := by
            rcases eq_or_eq_neg_of_abs_eq h1 with h | h
            · exact h
            · linarith
          have hy0_le : y 0 ≤ 1 := (abs_le.mp h0).2
          let t := (y 0 + 1 / 2) / 3
          refine ⟨t, ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩, ?_⟩
          ext i
          have ht : t ≤ 1 / 2 := by dsimp [t]; linarith
          fin_cases i <;> dsimp
          · rw [squareChart0_apply_zero]; simp only [ht, ↓reduceIte]; dsimp [t]; ring
          · rw [squareChart0_apply_one]; simp only [ht, ↓reduceIte, hy1_eq]
    have hproj :
        (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) '' openUnitCube 1 = Set.Ioo (0 : ℝ) 1 := by
      ext t
      constructor
      · rintro ⟨u, hu, rfl⟩; exact hu 0
      · intro ht
        refine ⟨WithLp.toLp 2 fun _ : Fin 1 ↦ t, fun _ ↦ ht, rfl⟩
    have hψ_img : ψ l '' openUnitCube 1 = (rot90Equiv ^ l.1) '' (squareBoundary ∩ U0) := by
      rw [← himg0, ← hproj, Set.image_image, Set.image_image]
    rw [hψ_img]
    ext y
    constructor
    · rintro ⟨z, ⟨hzB, hzU⟩, rfl⟩
      exact ⟨(mem_squareBoundary_pow_iff l.1 z).mpr hzB, z, hzU, rfl⟩
    · rintro ⟨hyB, z, hzU, rfl⟩
      exact ⟨z, ⟨(mem_squareBoundary_pow_iff l.1 z).mp hyB, hzU⟩, rfl⟩

lemma segPoint_mem_squareBoundary (t : ℝ) (ht0 : -1 ≤ t) (ht1 : t ≤ 1) :
    (WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then t else 1) ∈ squareBoundary := by
  refine Or.inr ⟨?_, ?_⟩
  · simp [abs_one]
  · simp [abs_le, ht0, ht1]

end SquareManifold

/-! ### Disproof of Unpruned Lemma 15 ( Without ) -/

section Lemma15Disproof

/-- Network class satisfying the weight bounds `(\ref{le4eq1})`–`(\ref{le4eq3})` (`IsWeightBounded`)
without the hidden-layer sparsity constraint `(\ref{le4eq4})` (`IsActiveBoundedBy` /
`IsSparseWeight`), matching the stated assumptions of Lemma 15 (`neurogradprun6.tex:4831–4834`). -/
def unprunedBoundedNetClass (d L r_n : ℕ) (A B C : ℝ) : Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  {f | ∃ w : WeightVec d L r_n, IsWeightBounded A B C w ∧ f = evalNet w}

private lemma linearIndependent_sigmoid_shifts {N : ℕ} (t b : Fin N → ℝ)
    (ht : StrictMono t) (hb : StrictMono b) :
    LinearIndependent ℝ (fun k : Fin N ↦ fun j : Fin N ↦ Real.sigmoid (t j - b k)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc k0
  let u : Fin N → ℝ := fun j ↦ Real.exp (-t j)
  let v : Fin N → ℝ := fun k ↦ Real.exp (b k)
  have hu_pos : ∀ j, 0 < u j := fun j ↦ Real.exp_pos _
  have hv_pos : ∀ k, 0 < v k := fun k ↦ Real.exp_pos _
  have hu_inj : Function.Injective u := fun j₁ j₂ h ↦ by
    have heq : -t j₁ = -t j₂ := Real.exp_injective h
    exact ht.injective (by linarith)
  have hv_inj : Function.Injective v := fun k₁ k₂ h ↦ hb.injective (Real.exp_injective h)
  let P : Polynomial ℝ := ∑ k : Fin N, Polynomial.C (c k) *
    ∏ m ∈ Finset.univ.erase k, (1 + Polynomial.C (v m) * Polynomial.X)
  have hsig_eq : ∀ j k, Real.sigmoid (t j - b k) = (1 + u j * v k)⁻¹ := fun j k ↦ by
    rw [Real.sigmoid_def]
    congr 1
    rw [neg_sub, show b k - t j = -t j + b k by ring, Real.exp_add]
  have hP_eval : ∀ j : Fin N, P.eval (u j) = 0 := fun j ↦ by
    have hprod_ne : ∏ m : Fin N, (1 + u j * v m) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun m _ ↦ by linarith [mul_pos (hu_pos j) (hv_pos m)]
    have hsum : ∑ k : Fin N, c k * (1 + u j * v k)⁻¹ = 0 := by
      simpa [hsig_eq] using congrFun hc j
    have hterm : ∀ k : Fin N,
        c k * (1 + u j * v k)⁻¹ * (∏ m : Fin N, (1 + u j * v m)) =
          c k * ∏ m ∈ Finset.univ.erase k, (1 + v m * u j) := fun k ↦ by
      have hk_ne : 1 + u j * v k ≠ 0 := by linarith [mul_pos (hu_pos j) (hv_pos k)]
      rw [← Finset.mul_prod_erase Finset.univ (fun m ↦ 1 + u j * v m) (Finset.mem_univ k)]
      calc c k * (1 + u j * v k)⁻¹ * ((1 + u j * v k) * ∏ m ∈ Finset.univ.erase k, (1 + u j * v m))
          = c k * ((1 + u j * v k)⁻¹ * (1 + u j * v k)) *
              ∏ m ∈ Finset.univ.erase k, (1 + u j * v m) := by ring
        _ = c k * ∏ m ∈ Finset.univ.erase k, (1 + v m * u j) := by
            rw [inv_mul_cancel₀ hk_ne, mul_one]
            congr 1
            exact Finset.prod_congr rfl fun m _ ↦ by ring
    have hPeval : P.eval (u j) = ∑ k : Fin N, (Polynomial.C (c k) *
        ∏ m ∈ Finset.univ.erase k, (1 + Polynomial.C (v m) * Polynomial.X)).eval (u j) :=
      map_sum (Polynomial.evalRingHom (u j)) _ _
    rw [hPeval]
    calc ∑ k : Fin N, (Polynomial.C (c k) *
            ∏ m ∈ Finset.univ.erase k, (1 + Polynomial.C (v m) * Polynomial.X)).eval (u j)
        = ∑ k : Fin N, c k * ∏ m ∈ Finset.univ.erase k, (1 + v m * u j) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
            Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X]
      _ = ∑ k : Fin N, c k * (1 + u j * v k)⁻¹ * (∏ m : Fin N, (1 + u j * v m)) := by
          refine Finset.sum_congr rfl fun k _ ↦ (hterm k).symm
      _ = (∑ k : Fin N, c k * (1 + u j * v k)⁻¹) * (∏ m : Fin N, (1 + u j * v m)) := by
          rw [← Finset.sum_mul]
      _ = 0 := by rw [hsum, zero_mul]
  have hP_deg : P.natDegree < N := by
    have hN : 1 ≤ N := Nat.pos_of_ne_zero (Fin.pos k0 |>.ne')
    refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff hN).mpr fun k _ ↦ ?_
    have hle1 : (Polynomial.C (c k) * ∏ m ∈ Finset.univ.erase k,
          (1 + Polynomial.C (v m) * Polynomial.X)).natDegree ≤
        (∏ m ∈ Finset.univ.erase k, (1 + Polynomial.C (v m) * Polynomial.X)).natDegree := by
      refine (Polynomial.natDegree_mul_le).trans ?_
      simp
    have hle2 : (∏ m ∈ Finset.univ.erase k, (1 + Polynomial.C (v m) * Polynomial.X)).natDegree ≤
        (Finset.univ.erase k : Finset (Fin N)).card := by
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      have hsum : ∑ m ∈ Finset.univ.erase k, (1 + Polynomial.C (v m) * Polynomial.X).natDegree ≤
          ∑ _m ∈ Finset.univ.erase k, (1 : ℕ) := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        refine (Polynomial.natDegree_add_le _ _).trans ?_
        have hdegX : (Polynomial.C (v m) * Polynomial.X).natDegree ≤ 1 :=
          (Polynomial.natDegree_mul_le).trans (by simp)
        simpa using hdegX
      simpa using hsum
    have hcard : (Finset.univ.erase k : Finset (Fin N)).card = N - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin]
    exact (hle1.trans hle2).trans_lt (by rw [hcard]; exact Nat.sub_lt hN Nat.one_pos)
  have hP_zero : P = 0 := by
    by_contra hne
    have hsub : Finset.univ.image u ⊆ P.roots.toFinset := fun y hy ↦ by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr (hP_eval j))
    have hcard : N ≤ P.roots.card := by
      calc N = (Finset.univ : Finset (Fin N)).card := (Finset.card_fin N).symm
        _ = (Finset.univ.image u).card := (Finset.card_image_of_injective _ hu_inj).symm
        _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ P.roots.card := Multiset.toFinset_card_le _
    exact (Nat.not_lt_of_ge hcard) ((Polynomial.card_roots' P).trans_lt hP_deg)
  have heval0 : P.eval (-(v k0)⁻¹) = 0 := by rw [hP_zero, Polynomial.eval_zero]
  have heval0' : ∑ k : Fin N, c k * ∏ m ∈ Finset.univ.erase k, (1 + v m * -(v k0)⁻¹) = 0 := by
    have hPeval0 : P.eval (-(v k0)⁻¹) = ∑ k : Fin N, (Polynomial.C (c k) *
        ∏ m ∈ Finset.univ.erase k, (1 + Polynomial.C (v m) * Polynomial.X)).eval (-(v k0)⁻¹) :=
      map_sum (Polynomial.evalRingHom (-(v k0)⁻¹)) _ _
    rw [hPeval0] at heval0
    simpa only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
      Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X] using heval0
  have hsingle : ∀ k : Fin N, k ≠ k0 →
      c k * ∏ m ∈ Finset.univ.erase k, (1 + v m * -(v k0)⁻¹) = 0 := fun k hk ↦ by
    have hk0_mem : k0 ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hk.symm, Finset.mem_univ _⟩
    have hzero : ∏ m ∈ Finset.univ.erase k, (1 + v m * -(v k0)⁻¹) = 0 :=
      Finset.prod_eq_zero hk0_mem (by rw [mul_neg, mul_inv_cancel₀ (hv_pos k0).ne', add_neg_cancel])
    rw [hzero, mul_zero]
  rw [Finset.sum_eq_single k0 (fun k _ hk ↦ hsingle k hk)
    (fun hk0 ↦ False.elim (hk0 (Finset.mem_univ _)))] at heval0'
  have hprod_ne0 : ∏ m ∈ Finset.univ.erase k0, (1 + v m * -(v k0)⁻¹) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun m hm ↦ ?_
    have hne : m ≠ k0 := (Finset.mem_erase.mp hm).1
    intro hzero
    have heq1 : v m * (v k0)⁻¹ = 1 := by linarith
    have heq2 : v m = v k0 := by
      calc v m = v m * (v k0)⁻¹ * v k0 := by
            rw [mul_assoc, inv_mul_cancel₀ (hv_pos k0).ne', mul_one]
        _ = v k0 := by rw [heq1, one_mul]
    exact hne (hv_inj heq2)
  exact (mul_eq_zero.mp heval0').resolve_right hprod_ne0

private lemma exists_sigmoid_coeffs_of_shifts {N : ℕ} (t b : Fin N → ℝ)
    (ht : StrictMono t) (hb : StrictMono b) (y : Fin N → ℝ) :
    ∃ a : Fin N → ℝ, ∀ j : Fin N, ∑ k : Fin N, a k * Real.sigmoid (t j - b k) = y j := by
  by_cases hN : N = 0
  · subst hN
    exact ⟨Fin.elim0, fun j ↦ j.elim0⟩
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hN)
  let v : Fin N → (Fin N → ℝ) := fun k j ↦ Real.sigmoid (t j - b k)
  have hli : LinearIndependent ℝ v := linearIndependent_sigmoid_shifts t b ht hb
  have hfin : Module.finrank ℝ (Fin N → ℝ) = Fintype.card (Fin N) := by simp
  have hmem : y ∈ Submodule.span ℝ (Set.range v) := by
    rw [hli.span_eq_top_of_card_eq_finrank hfin.symm]
    trivial
  obtain ⟨a, ha⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp (by simpa using hmem)
  refine ⟨a, fun j ↦ ?_⟩
  have hj := congrFun ha j
  simpa [Finsupp.sum_fintype, smul_eq_mul, v] using hj

private def hadamardBit (m : ℕ) (a x : Fin m → Bool) : Bool :=
  decide ((Finset.univ.filter fun i : Fin m ↦ a i && x i).card % 2 = 1)

private lemma hadamardBit_card_diff {m : ℕ} (_hm : 1 ≤ m) {a b : Fin m → Bool} (hab : a ≠ b) :
    2 * (Finset.univ.filter fun x : Fin m → Bool ↦ hadamardBit m a x ≠ hadamardBit m b x).card =
      2 ^ m := by
  have hex : ∃ i0 : Fin m, a i0 ≠ b i0 := by
    by_contra! hall
    exact hab (funext hall)
  obtain ⟨i0, hi0⟩ := hex
  let flip : (Fin m → Bool) → (Fin m → Bool) := fun x ↦ Function.update x i0 (!x i0)
  have hflip_invol : ∀ x, flip (flip x) = x := fun x ↦ by
    ext i
    by_cases hi : i = i0
    · subst hi; simp [flip]
    · simp [flip, hi]
  have htoggle : ∀ (c : Fin m → Bool) (x : Fin m → Bool), c i0 = true →
      (Finset.univ.filter fun i ↦ c i && flip x i).card % 2 ≠
        (Finset.univ.filter fun i ↦ c i && x i).card % 2 := by
    intro c x hc
    let S := Finset.univ.filter fun i ↦ c i && x i
    let T := Finset.univ.filter fun i ↦ c i && flip x i
    have hdiff_i0 : ∀ i ≠ i0, (i ∈ T ↔ i ∈ S) := fun i hi ↦ by
      simp [S, T, flip, hi]
    change T.card % 2 ≠ S.card % 2
    by_cases hx : x i0 = true
    · have hiS : i0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hc, hx]⟩
      have hiT : i0 ∉ T := by simp [T, flip, hx]
      have hTeq : T = S.erase i0 := by
        ext i; by_cases hi : i = i0
        · subst hi; simp [hiT]
        · rw [Finset.mem_erase, hdiff_i0 i hi]; exact ⟨fun h ↦ ⟨hi, h⟩, fun h ↦ h.2⟩
      have hScard : S.card = T.card + 1 := hTeq ▸ (Finset.card_erase_add_one hiS).symm
      rw [hScard]; omega
    · have hxf : x i0 = false := Bool.eq_false_iff.mpr hx
      have hiS : i0 ∉ S := by simp [S, hxf]
      have hiT : i0 ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hc, flip, hxf]⟩
      have hSeq : S = T.erase i0 := by
        ext i; by_cases hi : i = i0
        · subst hi; simp [hiS]
        · rw [Finset.mem_erase, ← hdiff_i0 i hi]; exact ⟨fun h ↦ ⟨hi, h⟩, fun h ↦ h.2⟩
      have hTcard : T.card = S.card + 1 := hSeq ▸ (Finset.card_erase_add_one hiT).symm
      rw [hTcard]; omega
  have hkeep : ∀ (c : Fin m → Bool) (x : Fin m → Bool), c i0 = false →
      (Finset.univ.filter fun i ↦ c i && flip x i) = Finset.univ.filter fun i ↦ c i && x i := by
    intro c x hc
    ext i
    by_cases hi : i = i0
    · subst hi; simp [hc]
    · simp [flip, hi]
  have htoggle_bit : ∀ (c x : Fin m → Bool), c i0 = true →
      hadamardBit m c (flip x) = !hadamardBit m c x := fun c x hc ↦ by
    have ht := htoggle c x hc
    have h1 : (Finset.univ.filter fun i ↦ c i && flip x i).card % 2 < 2 :=
      Nat.mod_lt _ (by norm_num)
    have h2 : (Finset.univ.filter fun i ↦ c i && x i).card % 2 < 2 := Nat.mod_lt _ (by norm_num)
    have hmod1 : (Finset.univ.filter fun i ↦ c i && flip x i).card % 2 = 1 ↔
        (Finset.univ.filter fun i ↦ c i && x i).card % 2 ≠ 1 := by omega
    rw [hadamardBit, hadamardBit, Bool.eq_iff_iff, Bool.not_eq_true',
      decide_eq_true_iff, decide_eq_false_iff_not]
    exact hmod1
  have hkeep_bit : ∀ (c x : Fin m → Bool), c i0 = false →
      hadamardBit m c (flip x) = hadamardBit m c x := fun c x hc ↦ by
    rw [hadamardBit, hadamardBit, hkeep c x hc]
  have hflip_diff : ∀ x,
      (hadamardBit m a (flip x) ≠ hadamardBit m b (flip x)) ↔
        hadamardBit m a x = hadamardBit m b x := fun x ↦ by
    cases ha0 : a i0 <;> cases hb0 : b i0
    · exfalso; exact hi0 (ha0.trans hb0.symm)
    · rw [hkeep_bit a x ha0, htoggle_bit b x hb0]
      cases hadamardBit m a x <;> cases hadamardBit m b x <;> simp
    · rw [htoggle_bit a x ha0, hkeep_bit b x hb0]
      cases hadamardBit m a x <;> cases hadamardBit m b x <;> simp
    · exfalso; exact hi0 (ha0.trans hb0.symm)
  let D := Finset.univ.filter fun x : Fin m → Bool ↦ hadamardBit m a x ≠ hadamardBit m b x
  let E := Finset.univ.filter fun x : Fin m → Bool ↦ ¬ (hadamardBit m a x ≠ hadamardBit m b x)
  have hcard_eq : D.card = E.card := by
    refine Finset.card_bij (fun x _ ↦ flip x) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨Finset.mem_univ _, fun h ↦ ?_⟩
      exact hx.2 ((hflip_diff x).mp h)
    · intro x₁ _ x₂ _ h
      calc x₁ = flip (flip x₁) := (hflip_invol x₁).symm
        _ = flip (flip x₂) := by rw [h]
        _ = x₂ := hflip_invol x₂
    · intro y hy
      rw [Finset.mem_filter] at hy
      have hy_eq : hadamardBit m a y = hadamardBit m b y := not_not.mp hy.2
      refine ⟨flip y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hflip_invol y⟩
      exact (hflip_diff y).mpr hy_eq
  have hunion : D.card + E.card = (Finset.univ : Finset (Fin m → Bool)).card :=
    Finset.card_filter_add_card_filter_not
      (fun x : Fin m → Bool ↦ hadamardBit m a x ≠ hadamardBit m b x) (s := Finset.univ)
  have hcard_univ : (Finset.univ : Finset (Fin m → Bool)).card = 2 ^ m := by simp
  rw [hcard_eq] at hunion
  change 2 * D.card = 2 ^ m
  linarith [hcard_univ]

private lemma sigmoid_two_gt : (4 / 5 : ℝ) < Real.sigmoid 2 := by
  rw [Real.sigmoid_def, ← one_div]
  have hexp2 : (4 : ℝ) < Real.exp 2 := by
    have he := Real.exp_one_gt_d9
    have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith
  have hinv : Real.exp (-2) < 1 / 4 := by
    rw [Real.exp_neg, inv_lt_iff_one_lt_mul₀ (Real.exp_pos 2)]
    linarith
  rw [lt_one_div (by norm_num) (by positivity)]
  linarith

private lemma sigmoid_neg_two_lt : Real.sigmoid (-2) < 1 / 5 := by
  rw [Real.sigmoid_neg]
  linarith [sigmoid_two_gt]

/-- **Counterexample to unpruned Lemma 15 (, `neurogradprun6.tex:4828–4862`)**:
without `(\ref{le4eq4})` (`IsActiveBoundedBy` / `IsSparseWeight`), on `squareBoundary` (`d = 2`,
`d* = 1`, `L = 2`, `r = 1`, `A = B = C = β = 1`, `ε = 1/10`), for ANY candidate covering upper
bound `M_cov : ℝ` (including `3 * (12 e β / ε)^{c15 * ...}` for any constant `c15`), there exist
`1 ≤ r_n`, `1 ≤ n`, and points `x : Fin n → ℝ^2` lying directly on `squareBoundary` (hence inside
`deltaNeighborhood squareBoundary δ` for every `δ ≥ 0`) whose empirical `L¹` covering number is
finite yet strictly larger than `M_cov`. -/
theorem le15_unpruned_disproof (M_cov : ℝ) :
    ∃ (r_n n : ℕ), 1 ≤ r_n ∧ 1 ≤ n ∧
      ∃ x : Fin n → EuclideanSpace ℝ (Fin 2),
        (∀ i : Fin n, x i ∈ squareBoundary) ∧
          empL1CoveringNumber (1 / 10)
              (truncClass 1 (unprunedBoundedNetClass 2 2 r_n 1 1 1)) x ≠ ⊤ ∧
            M_cov < ((empL1CoveringNumber (1 / 10)
              (truncClass 1 (unprunedBoundedNetClass 2 2 r_n 1 1 1)) x).toNat : ℝ) := by
  obtain ⟨m0, hm0⟩ := pow_unbounded_of_one_lt (max M_cov 1) (by norm_num : (1 : ℝ) < 2)
  set m : ℕ := max m0 1
  have hm1 : 1 ≤ m := le_max_right _ _
  have hm_gt : M_cov < (2 : ℝ) ^ m := by
    have h1 : max M_cov 1 < (2 : ℝ) ^ m0 := hm0
    have h2 : (2 : ℝ) ^ m0 ≤ (2 : ℝ) ^ m :=
      pow_le_pow_right₀ (by norm_num) (le_max_left _ _)
    linarith [le_max_left M_cov 1]
  set N : ℕ := 2 ^ m
  have hN1 : 1 ≤ N := Nat.one_le_pow m 2 (by norm_num)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  let eBool : Fin N ≃ (Fin m → Bool) :=
    (Fintype.equivFinOfCardEq (by simp [N] : Fintype.card (Fin m → Bool) = N)).symm
  let t : Fin N → ℝ := fun j ↦ (j.1 : ℝ) / (N : ℝ)
  let b : Fin N → ℝ := fun k ↦ (k.1 : ℝ)
  have ht_mono : StrictMono t := fun j₁ j₂ hj ↦
    div_lt_div_of_pos_right (by exact_mod_cast hj) hN_pos
  have hb_mono : StrictMono b := fun k₁ k₂ hk ↦ Nat.cast_lt.mpr hk
  have hcoeff : ∀ a : Fin m → Bool, ∃ c : Fin N → ℝ, ∀ j : Fin N,
      ∑ k : Fin N, c k * Real.sigmoid (t j - b k) =
        if hadamardBit m a (eBool j) then 2 else -2 := fun a ↦
    exists_sigmoid_coeffs_of_shifts t b ht_mono hb_mono _
  choose coeff hcoeff_spec using hcoeff
  let M : ℕ := (Finset.univ.sup fun a : Fin m → Bool ↦
    Finset.univ.sup fun k : Fin N ↦ Nat.ceil |coeff a k|) + 1
  have hM1 : 1 ≤ M := Nat.le_add_left 1 _
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
  have hcoeff_bd : ∀ a k, |coeff a k| ≤ (M : ℝ) := fun a k ↦ by
    have hle1 : Nat.ceil |coeff a k| ≤
        Finset.univ.sup fun k' : Fin N ↦ Nat.ceil |coeff a k'| :=
      Finset.le_sup (f := fun k' : Fin N ↦ Nat.ceil |coeff a k'|) (Finset.mem_univ k)
    have hle2 : (Finset.univ.sup fun k' : Fin N ↦ Nat.ceil |coeff a k'|) ≤
        Finset.univ.sup fun a' : Fin m → Bool ↦
          Finset.univ.sup fun k' : Fin N ↦ Nat.ceil |coeff a' k'| :=
      Finset.le_sup (f := fun a' : Fin m → Bool ↦
        Finset.univ.sup fun k' : Fin N ↦ Nat.ceil |coeff a' k'|) (Finset.mem_univ a)
    have hceil : (Nat.ceil |coeff a k| : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast (hle1.trans hle2).trans (Nat.le_succ _)
    exact (Nat.le_ceil _).trans hceil
  set r_n : ℕ := N * M
  have hrn1 : 1 ≤ r_n := Nat.mul_pos hN1 hM1
  let eNM : Fin r_n ≃ Fin N × Fin M := finProdFinEquiv.symm
  let wOf : (Fin m → Bool) → WeightVec 2 2 r_n := fun a ↦
    WithLp.toLp 2 fun e ↦ match e with
      | .inputW _ j => if j = 0 then 1 else 0
      | .inputB p => -b (eNM p).1
      | .hiddenW _ i p => if i.1 = 0 then coeff a (eNM p).1 / (M : ℝ) else 0
      | .hiddenB _ _ => 0
      | .outputW i => if i.1 = 0 then 1 else 0
  have hwOf_bd : ∀ a, IsWeightBounded 1 1 1 (wOf a) := fun a ↦ by
    refine ⟨?_, ?_, ?_⟩
    · have heq : ∑ i : Fin r_n, |(wOf a) (.outputW i)| =
          ∑ i : Fin r_n, if i = ⟨0, hrn1⟩ then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change |if i.1 = 0 then (1 : ℝ) else 0| = _
        by_cases hi : i = ⟨0, hrn1⟩
        · subst hi; simp
        · have hv : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h)
          simp only [hv, hi, ↓reduceIte, abs_zero]
      rw [heq, Finset.sum_ite_eq']; simp
    · intro l i p
      change |if i.1 = 0 then coeff a (eNM p).1 / (M : ℝ) else 0| ≤ 1
      split_ifs
      · rw [abs_div, abs_of_pos hM_pos, div_le_one hM_pos]
        exact hcoeff_bd a (eNM p).1
      · norm_num
    · intro p j
      change |if j = 0 then (1 : ℝ) else 0| ≤ 1
      split_ifs <;> norm_num
  let x : Fin N → EuclideanSpace ℝ (Fin 2) := fun j ↦
    WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then t j else 1
  have hx_mem : ∀ j : Fin N, x j ∈ squareBoundary := fun j ↦ by
    refine segPoint_mem_squareBoundary (t j) ?_ ?_
    · exact le_trans (by norm_num) (div_nonneg (Nat.cast_nonneg j.1) hN_pos.le)
    · rw [div_le_one hN_pos]
      exact_mod_cast j.isLt.le
  have hx_inj : Function.Injective x := fun j₁ j₂ h ↦ by
    have h0 : x j₁ 0 = x j₂ 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    have ht_eq : t j₁ = t j₂ := by simpa [x] using h0
    exact ht_mono.injective ht_eq
  have heval_wOf : ∀ a j, evalNet (wOf a) (x j) =
      Real.sigmoid (if hadamardBit m a (eBool j) then 2 else -2) := fun a j ↦ by
    rw [evalNet_eq_sum (by norm_num : 1 ≤ 2)]
    have h0 : ∑ i : Fin r_n, (wOf a) (.outputW i) * evalLayerNet (wOf a) (2 - 1) i (x j) =
        evalLayerNet (wOf a) 1 ⟨0, hrn1⟩ (x j) := by
      have hterm : ∀ i : Fin r_n,
          (wOf a) (.outputW i) * evalLayerNet (wOf a) 1 i (x j) =
            if i = ⟨0, hrn1⟩ then evalLayerNet (wOf a) 1 ⟨0, hrn1⟩ (x j) else 0 := fun i ↦ by
        change (if i.1 = 0 then (1 : ℝ) else 0) * evalLayerNet (wOf a) 1 i (x j) = _
        by_cases hi : i = ⟨0, hrn1⟩
        · subst hi; simp
        · have hv : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h)
          simp only [hv, hi, ↓reduceIte, zero_mul]
      simp_rw [show 2 - 1 = 1 by rfl, hterm]
      rw [Finset.sum_ite_eq']; simp
    rw [h0, evalLayerNet_succ (wOf a) (by norm_num : 0 < 2 - 1)]
    congr 1
    have hlay0 : ∀ p : Fin r_n, evalLayerNet (wOf a) 0 p (x j) =
        Real.sigmoid (t j - b (eNM p).1) := fun p ↦ by
      rw [evalLayerNet_zero]
      congr 1
      simp [Fin.sum_univ_two, wOf, x]
      ring
    have hhidB : (wOf a) (.hiddenB ⟨0, by norm_num⟩ ⟨0, hrn1⟩) = 0 := rfl
    rw [hhidB, add_zero]
    have hsum_eq : ∑ p : Fin r_n,
          (wOf a) (.hiddenW ⟨0, by norm_num⟩ ⟨0, hrn1⟩ p) * evalLayerNet (wOf a) 0 p (x j) =
        ∑ k : Fin N, coeff a k * Real.sigmoid (t j - b k) := by
      have h1 : ∀ p : Fin r_n,
          (wOf a) (.hiddenW ⟨0, by norm_num⟩ ⟨0, hrn1⟩ p) * evalLayerNet (wOf a) 0 p (x j) =
            (coeff a (eNM p).1 / (M : ℝ)) * Real.sigmoid (t j - b (eNM p).1) := fun p ↦ by
        rw [hlay0 p]
        change (if (⟨0, hrn1⟩ : Fin r_n).1 = 0 then coeff a (eNM p).1 / (M : ℝ) else 0) * _ = _
        simp
      simp_rw [h1]
      rw [← Equiv.sum_comp eNM.symm]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hfst : ∀ q : Fin M, (eNM (eNM.symm (k, q))).1 = k := fun q ↦ by
        simp [eNM]
      simp_rw [hfst, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      field_simp [hM_pos.ne']
    rw [hsum_eq, hcoeff_spec a j]
  let fOf : (Fin m → Bool) → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun a y ↦ trunc 1 (evalNet (wOf a) y)
  have hfOf_mem : ∀ a,
      fOf a ∈ truncClass 1 (unprunedBoundedNetClass 2 2 r_n 1 1 1) := fun a ↦
    ⟨evalNet (wOf a), ⟨wOf a, hwOf_bd a, rfl⟩, rfl⟩
  have hfOf_eq : ∀ a j, fOf a (x j) = evalNet (wOf a) (x j) := fun a j ↦ by
    dsimp [fOf]
    refine trunc_eq_self ?_
    rw [heval_wOf a j, abs_of_pos (Real.sigmoid_pos _)]
    exact (Real.sigmoid_lt_one _).le
  have hdist_sep : ∀ a₁ a₂ : Fin m → Bool, a₁ ≠ a₂ →
      (1 / 4 : ℝ) < empL1Dist x (fOf a₁) (fOf a₂) := fun a₁ a₂ hne ↦ by
    let D := Finset.univ.filter fun j : Fin N ↦ hadamardBit m a₁ (eBool j) ≠
      hadamardBit m a₂ (eBool j)
    have hD_card : 2 * D.card = N := by
      have hbij : D.card = (Finset.univ.filter fun y : Fin m → Bool ↦
          hadamardBit m a₁ y ≠ hadamardBit m a₂ y).card := by
        refine Finset.card_bij (fun j _ ↦ eBool j) ?_ ?_ ?_
        · intro j hj
          rw [Finset.mem_filter] at hj ⊢
          exact ⟨Finset.mem_univ _, hj.2⟩
        · intro j₁ _ j₂ _ h; exact eBool.injective h
        · intro y hy
          rw [Finset.mem_filter] at hy
          exact ⟨eBool.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hy.2⟩,
            eBool.apply_symm_apply y⟩
      rw [hbij]
      exact hadamardBit_card_diff hm1 hne
    have hterm_ge : ∀ j ∈ D, (3 / 5 : ℝ) < |fOf a₁ (x j) - fOf a₂ (x j)| := fun j hj ↦ by
      rw [hfOf_eq a₁ j, hfOf_eq a₂ j, heval_wOf a₁ j, heval_wOf a₂ j]
      have hdiff := (Finset.mem_filter.mp hj).2
      cases hb1 : hadamardBit m a₁ (eBool j) <;> cases hb2 : hadamardBit m a₂ (eBool j)
      · exfalso; exact hdiff (hb1.trans hb2.symm)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [abs_sub_comm, abs_of_pos (by linarith [sigmoid_two_gt, sigmoid_neg_two_lt])]
        linarith [sigmoid_two_gt, sigmoid_neg_two_lt]
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [abs_of_pos (by linarith [sigmoid_two_gt, sigmoid_neg_two_lt])]
        linarith [sigmoid_two_gt, sigmoid_neg_two_lt]
      · exfalso; exact hdiff (hb1.trans hb2.symm)
    have hD_pos : 0 < D.card := by omega
    have hsum_gt : (D.card : ℝ) * (3 / 5 : ℝ) <
        ∑ j : Fin N, |fOf a₁ (x j) - fOf a₂ (x j)| := by
      have hsub : ∑ j ∈ D, |fOf a₁ (x j) - fOf a₂ (x j)| ≤
          ∑ j : Fin N, |fOf a₁ (x j) - fOf a₂ (x j)| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ D)
          (fun j _ _ ↦ abs_nonneg _)
      have hstrict : (D.card : ℝ) * (3 / 5 : ℝ) <
          ∑ j ∈ D, |fOf a₁ (x j) - fOf a₂ (x j)| := by
        calc (D.card : ℝ) * (3 / 5 : ℝ)
            = ∑ _j ∈ D, (3 / 5 : ℝ) := by simp
          _ < ∑ j ∈ D, |fOf a₁ (x j) - fOf a₂ (x j)| :=
            Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hD_pos) (fun j hj ↦ hterm_ge j hj)
      exact hstrict.trans_le hsub
    rw [empL1Dist_def]
    have hdiv_gt : (N : ℝ)⁻¹ * ((D.card : ℝ) * (3 / 5 : ℝ)) <
        (N : ℝ)⁻¹ * ∑ j : Fin N, |fOf a₁ (x j) - fOf a₂ (x j)| :=
      mul_lt_mul_of_pos_left hsum_gt (inv_pos.mpr hN_pos)
    have hEq : (N : ℝ)⁻¹ * ((D.card : ℝ) * (3 / 5 : ℝ)) = 3 / 10 := by
      have hDN : 2 * (D.card : ℝ) = (N : ℝ) := by exact_mod_cast hD_card
      field_simp [hN_pos.ne']
      linarith
    linarith
  have hcov_lb : ∀ G : Finset (EuclideanSpace ℝ (Fin 2) → ℝ),
      IsEmpL1Cover (1 / 10) (truncClass 1 (unprunedBoundedNetClass 2 2 r_n 1 1 1)) x G →
      N ≤ G.card := fun G hG ↦ by
    classical
    have hpick : ∀ a : Fin m → Bool, ∃ g ∈ G, empL1Dist x (fOf a) g ≤ 1 / 10 := fun a ↦
      by
      have h := hG (fOf a) (hfOf_mem a)
      simpa [empLpDist_one] using h
    choose gOf hgOf_mem hgOf_dist using hpick
    have hinj : Function.Injective gOf := fun a₁ a₂ heq ↦ by
      by_contra hne
      have htri := empLpDist_triangle le_rfl x (fOf a₁) (gOf a₁) (fOf a₂)
      simp only [empLpDist_one] at htri
      have h1 := hgOf_dist a₁
      have h2 := hgOf_dist a₂
      rw [← heq, empL1Dist_comm] at h2
      linarith [hdist_sep a₁ a₂ hne]
    calc N = (Finset.univ : Finset (Fin m → Bool)).card := by simp [N]
      _ = (Finset.univ.image gOf).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ G.card := Finset.card_le_card fun g hg ↦ by
          obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hg
          exact hgOf_mem a
  classical
  let gridFun : (Fin N → Fin 21) → EuclideanSpace ℝ (Fin 2) → ℝ := fun c y ↦
    if h : ∃ j : Fin N, x j = y then -1 + ((c (Classical.choose h)).1 : ℝ) / 10 else 0
  let G_fin : Finset (EuclideanSpace ℝ (Fin 2) → ℝ) := Finset.univ.image gridFun
  have hG_fin : IsEmpL1Cover (1 / 10)
      (truncClass 1 (unprunedBoundedNetClass 2 2 r_n 1 1 1)) x G_fin := by
    intro f hf
    obtain ⟨g0, _, rfl⟩ := hf
    have hbd : ∀ j : Fin N, |trunc 1 (g0 (x j))| ≤ 1 := fun j ↦ abs_trunc_le zero_le_one _
    let c : Fin N → Fin 21 := fun j ↦
      ⟨min 20 (Nat.floor (10 * (trunc 1 (g0 (x j)) + 1))), by omega⟩
    refine ⟨gridFun c, Finset.mem_image_of_mem _ (Finset.mem_univ c), ?_⟩
    rw [empLpDist_one]
    refine empL1Dist_le_of_forall_abs_le (by norm_num) x fun j ↦ ?_
    have hex : ∃ j' : Fin N, x j' = x j := ⟨j, rfl⟩
    have hj_eq : Classical.choose hex = j := hx_inj (Classical.choose_spec hex)
    have hval : gridFun c (x j) = -1 + ((c j).1 : ℝ) / 10 := by
      simp [gridFun, hex, hj_eq]
    rw [hval]
    obtain ⟨hlo, hhi⟩ := abs_le.mp (hbd j)
    set z := trunc 1 (g0 (x j))
    have hnn : 0 ≤ 10 * (z + 1) := by linarith
    have hfl_le : (Nat.floor (10 * (z + 1)) : ℝ) ≤ 10 * (z + 1) := Nat.floor_le hnn
    have hlt_fl : 10 * (z + 1) < (Nat.floor (10 * (z + 1)) : ℝ) + 1 := Nat.lt_floor_add_one _
    have hc_eq : ((c j).1 : ℝ) = min 20 (Nat.floor (10 * (z + 1)) : ℝ) := by
      simp only [c]
      rcases le_total 20 (Nat.floor (10 * (z + 1))) with h20 | h20
      · rw [min_eq_left h20, min_eq_left (by exact_mod_cast h20)]; norm_num
      · rw [min_eq_right h20, min_eq_right (by exact_mod_cast h20)]
    rw [hc_eq, abs_le]
    rcases le_total 20 (Nat.floor (10 * (z + 1)) : ℝ) with h20 | h20
    · rw [min_eq_left h20]
      have hz_ge : 1 ≤ z + 1 := by linarith
      have h10 : 20 ≤ 10 * (z + 1) := h20.trans hfl_le
      constructor <;> linarith
    · rw [min_eq_right h20]
      constructor <;> linarith
  have hne_top : empL1CoveringNumber (1 / 10)
      (truncClass 1 (unprunedBoundedNetClass 2 2 r_n 1 1 1)) x ≠ ⊤ :=
    empLpCoveringNumber_ne_top_of_cover hG_fin
  have hle_N : (N : ℕ∞) ≤ empL1CoveringNumber (1 / 10)
      (truncClass 1 (unprunedBoundedNetClass 2 2 r_n 1 1 1)) x := by
    rw [empL1CoveringNumber_def, empLpCoveringNumber_def]
    refine le_iInf₂ fun G hG ↦ ?_
    rw [isEmpLpCover_def] at hG
    simp only [empLpDist_one] at hG
    exact_mod_cast hcov_lb G ((isEmpL1Cover_def _ _ _ _).symm ▸ hG)
  have htoNat_ge : N ≤ (empL1CoveringNumber (1 / 10)
      (truncClass 1 (unprunedBoundedNetClass 2 2 r_n 1 1 1)) x).toNat := by
    rw [← ENat.natCast_le_natCast, ENat.natCast_toNat hne_top]
    exact hle_N
  refine ⟨r_n, N, hrn1, hN1, x, hx_mem, hne_top, ?_⟩
  have hN_gt : M_cov < (N : ℝ) := by
    simpa [N] using hm_gt
  exact hN_gt.trans_le (by exact_mod_cast htoNat_ge)

end Lemma15Disproof

end Papers.arxiv_2608_25743
