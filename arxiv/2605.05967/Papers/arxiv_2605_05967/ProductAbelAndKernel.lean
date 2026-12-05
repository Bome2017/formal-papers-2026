module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Maran, Csaba Szepesvári, "Sharper
   Guarantees for Misspecified Kernelized Bandit Optimization", arXiv:2605.05967 (v1),
   https://arxiv.org/abs/2605.05967. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2605_05967.Defs
public import Papers.arxiv_2605_05967.MonotoneLebesgue
public import Papers.arxiv_2605_05967.SpectralLebesgue

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.Denumerable
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Normed.Ring.InfiniteSum
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Product Kernels, Multidimensional Abel Summation, and Multivariate Lebesgue Bounds

Product kernels (`\eqref{eq:product_kernel}`), product Mercer decompositions on `unitCube m`,
multidimensional finite differences and rectangular Abel summation, and
the multivariate Fourier-diagonal Lebesgue constant bound in
`arXiv:2605.05967v1`, under standard Lean axioms.

## Main declarations

- **Product kernels & Mercer decompositions**: `coordProj`, `productKernel`,
  `isStationaryBoundedKernel_productKernel`, `productMercerIndexEquiv`, `productMercer`.
- **Multidimensional Abel summation**: `coordDiff`, `coordDiff_comm`, `mixedDiff`, `subsetDiff`,
  `boxFinset`, `boxPartialSum`, `mixedDiff_box_telescope`, `multi_abel_l1`,
  `boxPartialSum_product`.
- **Multivariate Lebesgue bound**: `lebesgueConst_productMercer_le`,
  `lebesgueConst_productMercer_realFourier_le`.

## Source correspondence & formalization notes

- `\label{lem:multi_abel}` (`main.tex:939-949`): The paper defines signed multi-index sums as
  rectangular partial-sum limits (`main.tex:926`), not unconditional `HasSum`; moreover, without a
  coordinatewise monotone `L¹` envelope `B` on `boxPartialSum b r`, rectangular partial sums need
  not converge (`not_multi_abel_l1_unconditional`). `multi_abel_l1` proves the sharp repaired
  rectangular limit under a monotone envelope `B`.
- `\label{thm:lebkermulti}` (`main.tex:930-933, 963-976`): `main.tex:966` drops `φ(x_j)` inside the
  norm; keeping `φ(x_j)` yields `∫ |∏_j S_{r_j}^{x_j}(y_j)| = ∏_j ∫ |S_{r_j}^{x_j}(y_j)| ≤ 6^m ∏_j
  log(e + r_j + 1)` directly via `integral_abs_sum_realFourierBasis1D_le`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_05967

open Filter Finset Matrix MeasureTheory Set Topology
open scoped ENNReal

/-! ### 1. Product Kernel and Product Mercer Decomposition -/

section ProductKernelAndMercer

/-- Coordinate projection of `x : unitCube m` onto its `j`-th 1D cube `unitCube 1`. -/
def coordProj (m : ℕ) (x : unitCube m) (j : Fin m) : unitCube 1 :=
  ⟨(EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ x.1 j), fun _ ↦ x.2 j⟩

/-- Definitional expansion of `coordProj`. -/
lemma coordProj_def (m : ℕ) (x : unitCube m) (j : Fin m) :
    coordProj m x j = ⟨(EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ x.1 j), fun _ ↦ x.2 j⟩ :=
  by rfl

/-- Evaluation of the coordinate of `coordProj m x j`. -/
@[simp, grind =] lemma coordProj_apply (m : ℕ) (x : unitCube m) (j : Fin m) (i : Fin 1) :
    (coordProj m x j).1 i = x.1 j := by rfl

/-- `coordProj` agrees with `(unitCubePiHomeomorph m).symm`. -/
theorem coordProj_eq_unitCubePiHomeomorph_symm (m : ℕ) (x : unitCube m) (j : Fin m) :
    coordProj m x j = (unitCubePiHomeomorph m).symm x j := by
  ext i; fin_cases i; simp [coordProj_apply, unitCubePiHomeomorph_symm_apply]

/-- `coordProj` cancels `unitCubePiHomeomorph`. -/
@[simp, grind =] theorem coordProj_unitCubePiHomeomorph (m : ℕ) (z : Fin m → unitCube 1)
    (j : Fin m) : coordProj m (unitCubePiHomeomorph m z) j = z j := by
  ext i; fin_cases i; simp [coordProj_apply, unitCubePiHomeomorph_apply]

/-- Continuity of coordinate projection `coordProj m · j`. -/
theorem continuous_coordProj (m : ℕ) (j : Fin m) : Continuous (fun x ↦ coordProj m x j) := by
  have h : (fun x : unitCube m ↦ coordProj m x j) =
      fun x ↦ (unitCubePiHomeomorph m).symm x j :=
    funext fun x ↦ coordProj_eq_unitCubePiHomeomorph_symm m x j
  rw [h]; exact (continuous_apply j).comp (unitCubePiHomeomorph m).symm.continuous

/-- Measurability of coordinate projection `coordProj m · j`. -/
theorem measurable_coordProj (m : ℕ) (j : Fin m) : Measurable (fun x ↦ coordProj m x j) :=
  (continuous_coordProj m j).measurable

/-- Multivariate product kernel `k_Π(x, y) = ∏ j, k₀(x_j, y_j)` on `unitCube m`. -/
def productKernel (m : ℕ) (k₀ : unitCube 1 → unitCube 1 → ℝ) (x y : unitCube m) : ℝ :=
  ∏ j : Fin m, k₀ (coordProj m x j) (coordProj m y j)

/-- Definitional expansion of `productKernel`. -/
lemma productKernel_def (m : ℕ) (k₀ : unitCube 1 → unitCube 1 → ℝ) (x y : unitCube m) :
    productKernel m k₀ x y = ∏ j : Fin m, k₀ (coordProj m x j) (coordProj m y j) := by rfl

/-- Evaluation of `productKernel`. -/
@[simp, grind =] lemma productKernel_apply (m : ℕ) (k₀ : unitCube 1 → unitCube 1 → ℝ)
    (x y : unitCube m) :
    productKernel m k₀ x y = ∏ j : Fin m, k₀ (coordProj m x j) (coordProj m y j) := by rfl

private lemma posSemidef_finset_hadamard {m n : ℕ} {k₀ : unitCube 1 → unitCube 1 → ℝ}
    (xs : Fin n → unitCube m) (hG : ∀ j : Fin m, Matrix.PosSemidef
      (Matrix.of fun i l : Fin n ↦ k₀ (coordProj m (xs i) j) (coordProj m (xs l) j)))
    (s : Finset (Fin m)) :
    Matrix.PosSemidef (Matrix.of fun i l : Fin n ↦
      ∏ j ∈ s, k₀ (coordProj m (xs i) j) (coordProj m (xs l) j)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [show (Matrix.of fun i l : Fin n ↦
        ∏ j ∈ (∅ : Finset (Fin m)), k₀ (coordProj m (xs i) j) (coordProj m (xs l) j)) =
      fun _ _ ↦ star (1 : ℝ) * 1 from by ext; simp]
    exact TauCeti.posSemidef_rankOne _
  | insert j s hj ih =>
    have hEq : (Matrix.of fun i l : Fin n ↦
          ∏ r ∈ insert j s, k₀ (coordProj m (xs i) r) (coordProj m (xs l) r)) =
        (Matrix.of fun i l : Fin n ↦ k₀ (coordProj m (xs i) j) (coordProj m (xs l) j)) ⊙
          (Matrix.of fun i l : Fin n ↦
            ∏ r ∈ s, k₀ (coordProj m (xs i) r) (coordProj m (xs l) r)) := by
      ext i l; simp [Finset.prod_insert hj]
    rw [hEq]; exact (hG j).hadamard ih

/-- Product of a stationary bounded 1D kernel is a stationary bounded kernel with bound `κ ^ m`. -/
theorem isStationaryBoundedKernel_productKernel (m : ℕ) {k₀ : unitCube 1 → unitCube 1 → ℝ}
    {κ : ℝ} (hk : IsStationaryBoundedKernel k₀ κ) :
    IsStationaryBoundedKernel (productKernel m k₀) (κ ^ m) := by
  obtain ⟨K₀, hK₀_eq, hK₀_bd⟩ := hk.stationary
  refine ⟨fun n xs ↦ ?_, ⟨fun u ↦ ∏ j : Fin m,
      K₀ ((EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ u j)), fun x y ↦ ?_, fun x y ↦ ?_⟩,
    one_le_pow₀ hk.one_le_kappa⟩
  · simpa [productKernel_apply] using posSemidef_finset_hadamard xs
      (fun j ↦ by simpa using hk.posSemidef n (fun i ↦ coordProj m (xs i) j)) Finset.univ
  · rw [productKernel_apply]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [hK₀_eq (coordProj m x j) (coordProj m y j)]
    congr 1
  · rw [Finset.abs_prod]
    calc ∏ j : Fin m, |K₀ ((EuclideanSpace.equiv (Fin 1) ℝ).symm
          (fun _ ↦ ((x : EuclideanSpace ℝ (Fin m)) - y) j))|
      _ = ∏ j : Fin m, |K₀ ((coordProj m x j).1 - (coordProj m y j).1)| :=
          Finset.prod_congr rfl fun j _ ↦ by
            congr 2
      _ ≤ ∏ _j : Fin m, κ := Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
          (fun j _ ↦ hK₀_bd (coordProj m x j) (coordProj m y j))
      _ = κ ^ m := by simp

private lemma infinite_fin_fun_nat {m : ℕ} (hm : 1 ≤ m) : Infinite (Fin m → ℕ) :=
  Infinite.of_injective (fun n _ ↦ n) fun _ _ h ↦ congr_fun h ⟨0, hm⟩

/-- Explicit countable bijection `ℕ ≃ (Fin m → ℕ)` for `1 ≤ m`. -/
def productMercerIndexEquiv {m : ℕ} (hm : 1 ≤ m) : ℕ ≃ (Fin m → ℕ) :=
  let _ : Infinite (Fin m → ℕ) := infinite_fin_fun_nat hm
  (nonempty_equiv_of_countable (α := ℕ) (β := Fin m → ℕ)).some

/-- Product Mercer decomposition of `productKernel m k₀` under `uniformCubeMeasure m`. -/
def productMercer {m : ℕ} (hm : 1 ≤ m) {k₀ : unitCube 1 → unitCube 1 → ℝ}
    (M₀ : MercerDecomposition k₀ witnessMeasure) :
    MercerDecomposition (productKernel m k₀) (uniformCubeMeasure m) where
  eigenval := fun i ↦ ∏ j : Fin m, M₀.eigenval (productMercerIndexEquiv hm i j)
  eigenfun := fun i x ↦ ∏ j : Fin m, M₀.eigenfun (productMercerIndexEquiv hm i j) (coordProj m x j)
  eigenval_nonneg := fun i ↦ Finset.prod_nonneg fun j _ ↦ M₀.eigenval_nonneg _
  summable_eigenval := by
    let e := productMercerIndexEquiv hm
    let g : (Fin m → ℕ) → ℝ := fun α ↦ ∏ j : Fin m, M₀.eigenval (α j)
    change Summable (g ∘ e)
    rw [e.summable_iff]
    have hnorm : Summable fun n : ℕ ↦ ‖M₀.eigenval n‖ := by
      simpa [Real.norm_eq_abs, abs_of_nonneg (M₀.eigenval_nonneg _)] using M₀.summable_eigenval
    exact (TauCeti.summable_norm_prod_of_summable_norm (ι := Fin m) fun _ ↦ hnorm).of_norm
  measurable_eigenfun := fun i ↦ Finset.measurable_prod Finset.univ fun j _ ↦
    (M₀.measurable_eigenfun _).comp (measurable_coordProj m j)
  orthonormal_eigenfun := fun i₁ i₂ ↦ by
    have : IsProbabilityMeasure witnessMeasure := isProbabilityMeasure_witnessMeasure
    have hmp := measurePreserving_unitCubePiHomeomorph m
    let α₁ := productMercerIndexEquiv hm i₁
    let α₂ := productMercerIndexEquiv hm i₂
    have hint : ∫ x, (∏ j : Fin m, M₀.eigenfun (α₁ j) (coordProj m x j)) *
          (∏ j : Fin m, M₀.eigenfun (α₂ j) (coordProj m x j)) ∂uniformCubeMeasure m =
        ∫ z : Fin m → unitCube 1,
          ∏ j : Fin m, M₀.eigenfun (α₁ j) (z j) * M₀.eigenfun (α₂ j) (z j)
          ∂(Measure.pi fun _ : Fin m ↦ witnessMeasure) := by
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable]
      · refine integral_congr_ae (.of_forall fun z ↦ ?_)
        simp only [coordProj_unitCubePiHomeomorph, Finset.prod_mul_distrib]
      · exact ((Finset.measurable_prod Finset.univ fun j _ ↦
          (M₀.measurable_eigenfun (α₁ j)).comp (measurable_coordProj m j)).mul
          (Finset.measurable_prod Finset.univ fun j _ ↦
            (M₀.measurable_eigenfun (α₂ j)).comp (measurable_coordProj m j))).aestronglyMeasurable
    rw [hint, MeasureTheory.integral_fin_nat_prod_eq_prod
      (f := fun j u ↦ M₀.eigenfun (α₁ j) u * M₀.eigenfun (α₂ j) u)]
    simp_rw [M₀.orthonormal_eigenfun]
    by_cases h : i₁ = i₂
    · subst h; simp [α₁, α₂]
    · have hne : α₁ ≠ α₂ := fun hα ↦ h ((productMercerIndexEquiv hm).injective hα)
      obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hne
      rw [ite_eq_right_iff.mpr fun hc ↦ (h hc).elim]
      exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])
  hasSum_kernel := fun x y ↦ by
    let e := productMercerIndexEquiv hm
    let g : (Fin m → ℕ) → ℝ := fun α ↦ (∏ j : Fin m, M₀.eigenval (α j)) *
      (∏ j : Fin m, M₀.eigenfun (α j) (coordProj m x j)) *
      (∏ j : Fin m, M₀.eigenfun (α j) (coordProj m y j))
    change HasSum (g ∘ e) (productKernel m k₀ x y)
    rw [e.hasSum_iff, productKernel_apply]
    let f (j : Fin m) (n : ℕ) : ℝ :=
      M₀.eigenval n * M₀.eigenfun n (coordProj m x j) * M₀.eigenfun n (coordProj m y j)
    have hf_sum (j : Fin m) : HasSum (f j) (k₀ (coordProj m x j) (coordProj m y j)) :=
      M₀.hasSum_kernel (coordProj m x j) (coordProj m y j)
    have hf_abs (j : Fin m) : Summable fun n ↦ ‖f j n‖ := by
      have hdom := ((M₀.hasSum_kernel (coordProj m x j) (coordProj m x j)).summable.add
        (M₀.hasSum_kernel (coordProj m y j) (coordProj m y j)).summable).mul_left (1 / 2 : ℝ)
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hdom
      have hμ := M₀.eigenval_nonneg n
      rw [Real.norm_eq_abs]; dsimp only [f]
      have hsq := two_mul_le_add_sq |M₀.eigenfun n (coordProj m x j)|
        |M₀.eigenfun n (coordProj m y j)|
      simp only [sq_abs] at hsq
      have hab : |M₀.eigenval n * M₀.eigenfun n (coordProj m x j) *
            M₀.eigenfun n (coordProj m y j)| =
          M₀.eigenval n * (|M₀.eigenfun n (coordProj m x j)| *
            |M₀.eigenfun n (coordProj m y j)|) := by
        rw [mul_assoc, abs_mul, abs_of_nonneg hμ, abs_mul]
      rw [hab]; nlinarith
    exact (TauCeti.hasSum_prod_of_summable_norm hf_sum hf_abs).congr_fun fun α ↦ by
      simp only [g, f, Finset.prod_mul_distrib]

/-- Eigenvalues of `productMercer` factor as products of 1D eigenvalues. -/
@[simp, grind =] lemma productMercer_eigenval {m : ℕ} (hm : 1 ≤ m)
    {k₀ : unitCube 1 → unitCube 1 → ℝ} (M₀ : MercerDecomposition k₀ witnessMeasure) (i : ℕ) :
    (productMercer hm M₀).eigenval i = ∏ j : Fin m, M₀.eigenval (productMercerIndexEquiv hm i j) :=
  by rfl

/-- Eigenfunctions of `productMercer` factor as products of 1D eigenfunctions. -/
@[simp, grind =] lemma productMercer_eigenfun {m : ℕ} (hm : 1 ≤ m)
    {k₀ : unitCube 1 → unitCube 1 → ℝ} (M₀ : MercerDecomposition k₀ witnessMeasure) (i : ℕ)
    (x : unitCube m) :
    (productMercer hm M₀).eigenfun i x =
      ∏ j : Fin m, M₀.eigenfun (productMercerIndexEquiv hm i j) (coordProj m x j) := by rfl

end ProductKernelAndMercer

/-! ### 2. Multidimensional Finite Differences and Abel Summation -/

section MultiDimAbel

/-- Forward finite difference in the `j`-th coordinate. -/
def coordDiff {m : ℕ} (j : Fin m) (a : (Fin m → ℕ) → ℝ) (i : Fin m → ℕ) : ℝ :=
  a (Function.update i j (i j + 1)) - a i

/-- Definitional expansion of `coordDiff`. -/
lemma coordDiff_def {m : ℕ} (j : Fin m) (a : (Fin m → ℕ) → ℝ) (i : Fin m → ℕ) :
    coordDiff j a i = a (Function.update i j (i j + 1)) - a i := by rfl

/-- Evaluation of `coordDiff`. -/
@[simp, grind =] lemma coordDiff_apply {m : ℕ} (j : Fin m) (a : (Fin m → ℕ) → ℝ) (i : Fin m → ℕ) :
    coordDiff j a i = a (Function.update i j (i j + 1)) - a i := by rfl

/-- Coordinate forward differences commute. -/
theorem coordDiff_comm {m : ℕ} (j₁ j₂ : Fin m) (a : (Fin m → ℕ) → ℝ) :
    coordDiff j₁ (coordDiff j₂ a) = coordDiff j₂ (coordDiff j₁ a) := by
  ext i
  by_cases h : j₁ = j₂
  · subst h; rfl
  · simp only [coordDiff_apply, Function.update_of_ne (Ne.symm h), Function.update_of_ne h]
    rw [Function.update_comm h]; ring

/-- Mixed finite difference over a subset `S : Finset (Fin m)` of coordinates. -/
def subsetDiff {m : ℕ} (S : Finset (Fin m)) (a : (Fin m → ℕ) → ℝ) (i : Fin m → ℕ) : ℝ :=
  ∑ t ∈ S.powerset, (-1 : ℝ) ^ (S.card - t.card) * a (fun j ↦ if j ∈ t then i j + 1 else i j)

/-- Definitional expansion of `subsetDiff`. -/
lemma subsetDiff_def {m : ℕ} (S : Finset (Fin m)) (a : (Fin m → ℕ) → ℝ) (i : Fin m → ℕ) :
    subsetDiff S a i = ∑ t ∈ S.powerset,
      (-1 : ℝ) ^ (S.card - t.card) * a (fun j ↦ if j ∈ t then i j + 1 else i j) := by rfl

/-- `subsetDiff` on the empty coordinate set is the identity. -/
@[simp, grind =] lemma subsetDiff_empty {m : ℕ} (a : (Fin m → ℕ) → ℝ) (i : Fin m → ℕ) :
    subsetDiff (∅ : Finset (Fin m)) a i = a i := by simp [subsetDiff_def]

/-- Inserting a fresh coordinate into `subsetDiff` applies `coordDiff`. -/
theorem subsetDiff_insert {m : ℕ} {S : Finset (Fin m)} {j₀ : Fin m} (hj : j₀ ∉ S)
    (a : (Fin m → ℕ) → ℝ) : subsetDiff (insert j₀ S) a = coordDiff j₀ (subsetDiff S a) := by
  ext i
  rw [subsetDiff_def, Finset.powerset_insert, Finset.sum_union,
    Finset.sum_image (fun t₁ ht₁ t₂ ht₂ h ↦ by
      rw [← Finset.erase_insert (fun h' ↦ hj (Finset.mem_powerset.mp ht₁ h')),
        ← Finset.erase_insert (fun h' ↦ hj (Finset.mem_powerset.mp ht₂ h')), h]),
    coordDiff_apply, subsetDiff_def, subsetDiff_def, Finset.card_insert_of_notMem hj]
  · have h1 : (∑ t ∈ S.powerset, (-1 : ℝ) ^ (S.card + 1 - (insert j₀ t).card) *
          a (fun j ↦ if j ∈ insert j₀ t then i j + 1 else i j)) =
        ∑ t ∈ S.powerset, (-1 : ℝ) ^ (S.card - t.card) *
          a (fun j ↦ if j ∈ t then Function.update i j₀ (i j₀ + 1) j + 1 else
            Function.update i j₀ (i j₀ + 1) j) := by
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have hnt : j₀ ∉ t := fun h' ↦ hj (Finset.mem_powerset.mp ht h')
      rw [Finset.card_insert_of_notMem hnt, Nat.add_sub_add_right]
      congr 2; ext j
      by_cases hj' : j = j₀
      · subst hj'; simp [hnt]
      · simp [hj']
    have h2 : (∑ t ∈ S.powerset, (-1 : ℝ) ^ (S.card + 1 - t.card) *
          a (fun j ↦ if j ∈ t then i j + 1 else i j)) =
        - ∑ t ∈ S.powerset, (-1 : ℝ) ^ (S.card - t.card) *
          a (fun j ↦ if j ∈ t then i j + 1 else i j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have hle := Finset.card_le_card (Finset.mem_powerset.mp ht)
      rw [show S.card + 1 - t.card = (S.card - t.card) + 1 by omega, pow_succ', neg_one_mul,
        neg_mul]
    rw [h1, h2, add_comm, sub_eq_add_neg]
  · rw [Finset.disjoint_left]; intro t ht hti
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hti
    exact hj (Finset.mem_powerset.mp ht (Finset.mem_insert_self j₀ u))

/-- Full mixed finite difference `Δ^{1} = Δ_0 ⋯ Δ_{m-1}` over all coordinates `Fin m`. -/
def mixedDiff {m : ℕ} (a : (Fin m → ℕ) → ℝ) (i : Fin m → ℕ) : ℝ :=
  subsetDiff Finset.univ a i

/-- Definitional expansion of `mixedDiff`. -/
lemma mixedDiff_def {m : ℕ} (a : (Fin m → ℕ) → ℝ) (i : Fin m → ℕ) :
    mixedDiff a i = subsetDiff Finset.univ a i := by rfl

/-- Closed-form alternating sum formula for `mixedDiff`. -/
theorem mixedDiff_eq_sum {m : ℕ} (a : (Fin m → ℕ) → ℝ) (i : Fin m → ℕ) :
    mixedDiff a i = ∑ s : Finset (Fin m),
      (-1 : ℝ) ^ (m - s.card) * a (fun j ↦ if j ∈ s then i j + 1 else i j) := by
  simp [mixedDiff_def, subsetDiff_def]

/-- Discrete rectangular box `boxFinset r = {i | i ≤ r}` in `Fin m → ℕ`. -/
def boxFinset {m : ℕ} (r : Fin m → ℕ) : Finset (Fin m → ℕ) :=
  Fintype.piFinset fun j ↦ Finset.range (r j + 1)

/-- Definitional expansion of `boxFinset`. -/
lemma boxFinset_def {m : ℕ} (r : Fin m → ℕ) :
    boxFinset r = Fintype.piFinset fun j ↦ Finset.range (r j + 1) := by rfl

/-- Membership characterization for `boxFinset`. -/
@[simp, grind =] lemma mem_boxFinset_iff {m : ℕ} {i r : Fin m → ℕ} :
    i ∈ boxFinset r ↔ i ≤ r := by
  simp only [boxFinset_def, Fintype.mem_piFinset, Finset.mem_range, Nat.lt_succ_iff, Pi.le_def]

/-- Discrete box antiderivative `boxPartialSum b r = ∑ i ≤ r, b i`. -/
def boxPartialSum {m : ℕ} {E : Type*} [AddCommMonoid E] (b : (Fin m → ℕ) → E)
    (r : Fin m → ℕ) : E := ∑ i ∈ boxFinset r, b i

/-- Definitional expansion of `boxPartialSum`. -/
lemma boxPartialSum_def {m : ℕ} {E : Type*} [AddCommMonoid E] (b : (Fin m → ℕ) → E)
    (r : Fin m → ℕ) : boxPartialSum b r = ∑ i ∈ boxFinset r, b i := by rfl

/-- Evaluation of `boxPartialSum`. -/
@[simp, grind =] lemma boxPartialSum_apply {m : ℕ} {E : Type*} [AddCommMonoid E]
    (b : (Fin m → ℕ) → E) (r : Fin m → ℕ) : boxPartialSum b r = ∑ i ∈ boxFinset r, b i := by rfl

/-- `boxPartialSum` of a factored function equals the product of 1D partial sums. -/
theorem boxPartialSum_product {m : ℕ} (ψ : Fin m → ℕ → ℝ) (r : Fin m → ℕ) :
    boxPartialSum (fun α ↦ ∏ j, ψ j (α j)) r =
      ∏ j : Fin m, ∑ k ∈ Finset.range (r j + 1), ψ j k := by
  rw [boxPartialSum_apply, boxFinset_def]
  symm
  rw [Finset.prod_sum]
  refine Finset.sum_bij (fun p _ j ↦ p j (Finset.mem_univ j))
    (fun p hp ↦ Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_pi.mp hp j (Finset.mem_univ j))
    (fun p₁ _ p₂ _ h ↦ funext fun j ↦ funext fun _ ↦ congr_fun h j)
    (fun q hq ↦ ⟨fun j _ ↦ q j, Finset.mem_pi.mpr fun j _ ↦ Fintype.mem_piFinset.mp hq j, rfl⟩)
    (fun p _ ↦ by
      rw [← Finset.prod_attach (Finset.univ : Finset (Fin m))
        fun j ↦ ψ j (p j (Finset.mem_univ j))])

private lemma sum_piFinset_split_coord {m : ℕ} {E : Type*} [AddCommMonoid E]
    (K : Fin m → Finset ℕ) (j₀ : Fin m) (a₀ : ℕ) (g : (Fin m → ℕ) → E) :
    ∑ r ∈ Fintype.piFinset K, g r =
      ∑ r ∈ Fintype.piFinset (Function.update K j₀ {a₀}),
        ∑ t ∈ K j₀, g (Function.update r j₀ t) := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun r _ ↦ (Function.update r j₀ a₀, r j₀))
    (fun r hr ↦ Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun j ↦ by
      by_cases hj : j = j₀
      · subst hj; simp
      · simpa [Function.update_of_ne hj] using Fintype.mem_piFinset.mp hr j,
      Fintype.mem_piFinset.mp hr j₀⟩)
    (fun r₁ _ r₂ _ h ↦ by
      ext j; by_cases hj : j = j₀
      · subst hj; exact congrArg Prod.snd h
      · have := congrArg (fun p ↦ p.1 j) h; simpa [Function.update_of_ne hj] using this)
    (fun ⟨r, t⟩ hrt ↦ ⟨Function.update r j₀ t, Fintype.mem_piFinset.mpr fun j ↦ by
      rcases Finset.mem_product.mp hrt with ⟨hr, ht⟩
      by_cases hj : j = j₀
      · subst hj; simpa using ht
      · simpa [Function.update_of_ne hj] using Fintype.mem_piFinset.mp hr j,
      by
        have hr0 : r j₀ = a₀ := by
          simpa using Fintype.mem_piFinset.mp (Finset.mem_product.mp hrt).1 j₀
        simp only [Prod.ext_iff, Function.update_idem, Function.update_self, and_true]
        rw [← hr0]; exact Function.update_eq_self j₀ r⟩)
    (fun r _ ↦ by simp)

private lemma sum_range_succ_abel {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M : ℕ) (c : ℕ → ℝ) (d : ℕ → E) :
    (∑ t ∈ Finset.range (M + 1), c t • d t) =
      c (M + 1) • (∑ t ∈ Finset.range (M + 1), d t) -
        ∑ t ∈ Finset.range (M + 1), (c (t + 1) - c t) • (∑ u ∈ Finset.range (t + 1), d u) := by
  induction M with
  | zero => simp [sub_smul]
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (n := M + 1)
        (f := fun t ↦ (c (t + 1) - c t) • _),
      Finset.sum_range_succ (n := M + 1) (f := d)]
    simp only [smul_add, sub_smul]; abel

private lemma partial_abel_box_identity {m : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : Finset (Fin m)) (N : Fin m → ℕ) (a : (Fin m → ℕ) → ℝ) (b : (Fin m → ℕ) → E) :
    ∑ i ∈ boxFinset N, a i • b i =
      ∑ s ∈ T.powerset, (-1 : ℝ) ^ (T.card - s.card) •
        ∑ r ∈ Fintype.piFinset (fun j ↦ if j ∈ s then {N j} else Finset.range (N j + 1)),
          (subsetDiff (T \ s) a (fun j ↦ if j ∈ s then N j + 1 else r j)) •
            ∑ i ∈ Fintype.piFinset (fun j ↦ if j ∈ T then Finset.range (r j + 1) else {r j}),
              b i := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [boxFinset_def]
  | insert j₀ T hj₀ ih =>
    rw [ih, Finset.powerset_insert, Finset.sum_union]
    · simp only [Finset.card_insert_of_notMem hj₀]
      have h_split (s : Finset (Fin m)) (hs : s ∈ T.powerset) :
          (∑ r ∈ Fintype.piFinset (fun j ↦ if j ∈ s then {N j} else Finset.range (N j + 1)),
            (subsetDiff (T \ s) a (fun j ↦ if j ∈ s then N j + 1 else r j)) •
              ∑ i ∈ Fintype.piFinset
                (fun j ↦ if j ∈ T then Finset.range (r j + 1) else {r j}), b i) =
          (∑ r ∈ Fintype.piFinset
              (fun j ↦ if j ∈ insert j₀ s then {N j} else Finset.range (N j + 1)),
            (subsetDiff (insert j₀ T \ insert j₀ s) a
              (fun j ↦ if j ∈ insert j₀ s then N j + 1 else r j)) •
              ∑ i ∈ Fintype.piFinset
                (fun j ↦ if j ∈ insert j₀ T then Finset.range (r j + 1) else {r j}), b i) -
          ∑ r ∈ Fintype.piFinset (fun j ↦ if j ∈ s then {N j} else Finset.range (N j + 1)),
            (subsetDiff (insert j₀ T \ s) a (fun j ↦ if j ∈ s then N j + 1 else r j)) •
              ∑ i ∈ Fintype.piFinset
                (fun j ↦ if j ∈ insert j₀ T then Finset.range (r j + 1) else {r j}), b i := by
        have hj₀s : j₀ ∉ s := fun h' ↦ hj₀ (Finset.mem_powerset.mp hs h')
        let rest (r : Fin m → ℕ) : Finset (Fin m → ℕ) :=
          Fintype.piFinset (fun j ↦ if j ∈ T then Finset.range (r j + 1) else {r j})
        have hbox_update (r : Fin m → ℕ) (t : ℕ) :
            (∑ i ∈ Fintype.piFinset (fun j ↦ if j ∈ insert j₀ T then
                Finset.range (Function.update r j₀ t j + 1) else {Function.update r j₀ t j}),
              b i) =
              ∑ u ∈ Finset.range (t + 1), ∑ i ∈ rest (Function.update r j₀ u), b i := by
          let K := fun j ↦ if j ∈ insert j₀ T then
            Finset.range (Function.update r j₀ t j + 1) else {Function.update r j₀ t j}
          rw [sum_piFinset_split_coord K j₀ (r j₀), Finset.sum_comm]
          have hK0 : K j₀ = Finset.range (t + 1) := by simp [K]
          have hupd : Fintype.piFinset (Function.update K j₀ {r j₀}) = rest r := by
            ext i; simp only [Fintype.mem_piFinset, rest]; refine forall_congr' fun j ↦ ?_
            by_cases hj : j = j₀
            · subst hj; simp [hj₀]
            · simp [K, hj]
          rw [hupd, hK0]
          refine Finset.sum_congr rfl fun u _ ↦
            Finset.sum_bij (fun x _ ↦ Function.update x j₀ u)
              (fun x hx ↦ Fintype.mem_piFinset.mpr fun j ↦ by
                by_cases hj : j = j₀
                · subst hj; simp [hj₀]
                · simpa [rest, Function.update_of_ne hj] using Fintype.mem_piFinset.mp hx j)
              (fun x₁ hx₁ x₂ hx₂ h ↦ by
                ext j; by_cases hj : j = j₀
                · have h1 : x₁ j₀ = r j₀ := by simpa [hj₀] using Fintype.mem_piFinset.mp hx₁ j₀
                  have h2 : x₂ j₀ = r j₀ := by simpa [hj₀] using Fintype.mem_piFinset.mp hx₂ j₀
                  rw [hj, h1, h2]
                · have := congr_fun h j; simpa [Function.update_of_ne hj] using this)
              (fun y hy ↦ ⟨Function.update y j₀ (r j₀), Fintype.mem_piFinset.mpr fun j ↦ by
                by_cases hj : j = j₀
                · subst hj; simp [hj₀]
                · simpa [rest, Function.update_of_ne hj] using Fintype.mem_piFinset.mp hy j,
                by
                  have hy0 : y j₀ = u := by simpa [hj₀] using Fintype.mem_piFinset.mp hy j₀
                  rw [Function.update_idem, ← hy0, Function.update_eq_self]⟩)
              (fun _ _ ↦ rfl)
        have hK_eq : Function.update (fun j ↦ if j ∈ s then {N j} else Finset.range (N j + 1))
            j₀ {N j₀} = fun j ↦ if j ∈ insert j₀ s then {N j} else Finset.range (N j + 1) := by
          ext j; by_cases hj : j = j₀ <;> simp [hj]
        have hsplit1 := sum_piFinset_split_coord
          (fun j ↦ if j ∈ s then {N j} else Finset.range (N j + 1)) j₀ (N j₀)
          (fun r ↦ (subsetDiff (T \ s) a (fun j ↦ if j ∈ s then N j + 1 else r j)) •
            ∑ i ∈ rest r, b i)
        rw [hK_eq, ite_eq_right_iff.mpr (fun h ↦ (hj₀s h).elim)] at hsplit1
        have hsplit2 := sum_piFinset_split_coord
          (fun j ↦ if j ∈ s then {N j} else Finset.range (N j + 1)) j₀ (N j₀)
          (fun r ↦ (subsetDiff (insert j₀ T \ s) a (fun j ↦ if j ∈ s then N j + 1 else r j)) •
            ∑ i ∈ Fintype.piFinset
              (fun j ↦ if j ∈ insert j₀ T then Finset.range (r j + 1) else {r j}), b i)
        rw [hK_eq, ite_eq_right_iff.mpr (fun h ↦ (hj₀s h).elim)] at hsplit2
        rw [hsplit1, hsplit2]
        have hRHS1 : (∑ r ∈ Fintype.piFinset
              (fun j ↦ if j ∈ insert j₀ s then {N j} else Finset.range (N j + 1)),
            (subsetDiff (insert j₀ T \ insert j₀ s) a
              (fun j ↦ if j ∈ insert j₀ s then N j + 1 else r j)) •
              ∑ i ∈ Fintype.piFinset
                (fun j ↦ if j ∈ insert j₀ T then Finset.range (r j + 1) else {r j}), b i) =
            ∑ r ∈ Fintype.piFinset
                (fun j ↦ if j ∈ insert j₀ s then {N j} else Finset.range (N j + 1)),
              (subsetDiff (T \ s) a (Function.update
                (fun j ↦ if j ∈ s then N j + 1 else r j) j₀ (N j₀ + 1))) •
                ∑ t ∈ Finset.range (N j₀ + 1), ∑ i ∈ rest (Function.update r j₀ t), b i := by
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          have hr0 : r j₀ = N j₀ := by simpa using Fintype.mem_piFinset.mp hr j₀
          have hup : Function.update (fun j ↦ if j ∈ s then N j + 1 else r j) j₀ (N j₀ + 1) =
              fun j ↦ if j ∈ insert j₀ s then N j + 1 else r j := by
            ext j; by_cases hj : j = j₀ <;> simp [hj, Function.update_of_ne]
          have hset : insert j₀ T \ insert j₀ s = T \ s := by
            ext j; simp only [Finset.mem_sdiff, Finset.mem_insert]
            exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.resolve_left (fun h ↦ h2 (Or.inl h)),
                fun hs' ↦ h2 (Or.inr hs')⟩,
              fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, fun h ↦ h.elim (fun h ↦ hj₀ (h ▸ h1)) h2⟩⟩
          rw [hup, hset]; congr 1
          conv_lhs => rw [← Function.update_eq_self j₀ r, hr0]
          exact hbox_update r (N j₀)
        rw [hRHS1, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hdiff : insert j₀ T \ s = insert j₀ (T \ s) := by
          ext j; simp only [Finset.mem_sdiff, Finset.mem_insert]
          exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim (fun h ↦ Or.inl h) (fun h ↦ Or.inr ⟨h, h2⟩),
            fun h ↦ h.elim (fun h ↦ ⟨Or.inl h, h ▸ hj₀s⟩) (fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, h2⟩)⟩
        have hjTs : j₀ ∉ T \ s := fun h ↦ hj₀ (Finset.mem_sdiff.mp h).1
        have hup_t (t : ℕ) :
            (fun j ↦ if j ∈ s then N j + 1 else Function.update r j₀ t j) =
              Function.update (fun j ↦ if j ∈ s then N j + 1 else r j) j₀ t := by
          ext j; by_cases hj : j = j₀ <;> simp [hj, hj₀s, Function.update_of_ne]
        have hterm (t : ℕ) : (subsetDiff (insert j₀ T \ s) a
              (fun j ↦ if j ∈ s then N j + 1 else Function.update r j₀ t j)) •
            ∑ i ∈ Fintype.piFinset (fun j ↦ if j ∈ insert j₀ T then
              Finset.range (Function.update r j₀ t j + 1) else {Function.update r j₀ t j}),
              b i =
            (subsetDiff (T \ s) a (Function.update (fun j ↦ if j ∈ s then N j + 1 else r j) j₀
                (t + 1)) -
              subsetDiff (T \ s) a (Function.update (fun j ↦ if j ∈ s then N j + 1 else r j) j₀
                t)) •
            ∑ u ∈ Finset.range (t + 1), ∑ i ∈ rest (Function.update r j₀ u), b i := by
          rw [hdiff, subsetDiff_insert hjTs, coordDiff_apply, hbox_update, hup_t t,
            Function.update_idem, Function.update_self]
          simp only [hj₀s, ↓reduceIte]
        have hterm0 (t : ℕ) : (subsetDiff (T \ s) a
              (fun j ↦ if j ∈ s then N j + 1 else Function.update r j₀ t j)) •
            ∑ i ∈ rest (Function.update r j₀ t), b i =
            (subsetDiff (T \ s) a (Function.update (fun j ↦ if j ∈ s then N j + 1 else r j) j₀
                t)) • ∑ i ∈ rest (Function.update r j₀ t), b i := by
          rw [hup_t t]
        simp_rw [hterm, hterm0]
        exact sum_range_succ_abel (N j₀)
          (fun t ↦ subsetDiff (T \ s) a
            (Function.update (fun j ↦ if j ∈ s then N j + 1 else r j) j₀ t))
          (fun t ↦ ∑ i ∈ rest (Function.update r j₀ t), b i)
      have h_comb : (∑ s ∈ T.powerset, (-1 : ℝ) ^ (T.card - s.card) •
            ∑ r ∈ Fintype.piFinset (fun j ↦ if j ∈ s then {N j} else Finset.range (N j + 1)),
              (subsetDiff (T \ s) a (fun j ↦ if j ∈ s then N j + 1 else r j)) •
                ∑ i ∈ Fintype.piFinset
                  (fun j ↦ if j ∈ T then Finset.range (r j + 1) else {r j}), b i) =
          (∑ s ∈ T.powerset, (-1 : ℝ) ^ (T.card + 1 - s.card) •
            ∑ r ∈ Fintype.piFinset (fun j ↦ if j ∈ s then {N j} else Finset.range (N j + 1)),
              (subsetDiff (insert j₀ T \ s) a (fun j ↦ if j ∈ s then N j + 1 else r j)) •
                ∑ i ∈ Fintype.piFinset
                  (fun j ↦ if j ∈ insert j₀ T then Finset.range (r j + 1) else {r j}), b i) +
          (∑ s ∈ T.powerset, (-1 : ℝ) ^ (T.card + 1 - (insert j₀ s).card) •
            ∑ r ∈ Fintype.piFinset
                (fun j ↦ if j ∈ insert j₀ s then {N j} else Finset.range (N j + 1)),
              (subsetDiff (insert j₀ T \ insert j₀ s) a
                (fun j ↦ if j ∈ insert j₀ s then N j + 1 else r j)) •
                ∑ i ∈ Fintype.piFinset
                  (fun j ↦ if j ∈ insert j₀ T then Finset.range (r j + 1) else {r j}), b i) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hj₀s : j₀ ∉ s := fun h' ↦ hj₀ (Finset.mem_powerset.mp hs h')
        have hle := Finset.card_le_card (Finset.mem_powerset.mp hs)
        rw [Finset.card_insert_of_notMem hj₀s, Nat.add_sub_add_right,
          show T.card + 1 - s.card = (T.card - s.card) + 1 by omega, pow_succ', neg_one_mul,
          neg_smul, h_split s hs, smul_sub, sub_eq_add_neg]; abel
      rw [h_comb, Finset.sum_image (fun s₁ hs₁ s₂ hs₂ h ↦ by
        rw [← Finset.erase_insert (fun h' ↦ hj₀ (Finset.mem_powerset.mp hs₁ h')),
          ← Finset.erase_insert (fun h' ↦ hj₀ (Finset.mem_powerset.mp hs₂ h')), h])]
    · rw [Finset.disjoint_left]; intro s hs hsi
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hsi
      exact hj₀ (Finset.mem_powerset.mp hs (Finset.mem_insert_self j₀ u))

/-- Exact finite rectangular box Abel summation identity in any real module `E`. -/
theorem mixedDiff_box_telescope {m : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (N : Fin m → ℕ) (a : (Fin m → ℕ) → ℝ) (b : (Fin m → ℕ) → E) :
    ∑ i ∈ boxFinset N, a i • b i =
      ∑ s : Finset (Fin m), (-1 : ℝ) ^ (m - s.card) •
        ∑ r ∈ Fintype.piFinset (fun j ↦ if j ∈ s then {N j} else Finset.range (N j + 1)),
          (subsetDiff (Finset.univ \ s) a (fun j ↦ if j ∈ s then N j + 1 else r j)) •
            boxPartialSum b r := by
  simpa [boxPartialSum_def, boxFinset_def, Fintype.card_fin] using
    partial_abel_box_identity Finset.univ N a b

private lemma tendsto_boxFinset_atTop {m : ℕ} : Tendsto (boxFinset (m := m)) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro s
  refine ⟨fun j ↦ s.sup (fun i ↦ i j), fun N hN α hα ↦ ?_⟩
  rw [mem_boxFinset_iff]
  exact fun j ↦ (Finset.le_sup (f := fun i : Fin m → ℕ ↦ i j) hα).trans (hN j)

private lemma tendsto_range_box_atTop {m : ℕ} :
    Tendsto (fun M : ℕ ↦ Fintype.piFinset fun _ : Fin m ↦ Finset.range M) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro s
  refine ⟨s.sup (fun i ↦ Finset.univ.sup i) + 1, fun M hM α hα ↦ ?_⟩
  rw [Fintype.mem_piFinset]; intro j; rw [Finset.mem_range]
  have h1 : α j ≤ Finset.univ.sup α := Finset.le_sup (Finset.mem_univ j)
  have h2 : Finset.univ.sup α ≤ s.sup (fun i ↦ Finset.univ.sup i) := Finset.le_sup hα
  omega

private lemma tendsto_finset_sum_filter {ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] {α : Type*} {l : Filter α} (s : Finset ι) (f : ι → α → E)
    (g : ι → E) (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma sum_Ico_succ_sub (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ t ∈ Finset.Ico a b, (f (t + 1) - f t) = f b - f a := by
  induction b with
  | zero => simp [Nat.le_zero.mp hab]
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · rw [Finset.sum_Ico_succ_top (Nat.lt_succ_iff.mp hlt), ih (Nat.lt_succ_iff.mp hlt)]; ring

private lemma subsetDiff_eq_sum_box {m : ℕ} (S : Finset (Fin m)) (a : (Fin m → ℕ) → ℝ)
    (x N : Fin m → ℕ) (hxN : ∀ j ∈ S, x j ≤ N j) :
    (∑ r ∈ Fintype.piFinset (fun j ↦ if j ∈ S then Finset.Ico (x j) (N j) else {x j}),
      mixedDiff a r) =
      ∑ t ∈ S.powerset, (-1 : ℝ) ^ (S.card - t.card) *
        subsetDiff (Finset.univ \ S) a (fun j ↦ if j ∈ t then N j else x j) := by
  classical
  induction S using Finset.induction_on generalizing x with
  | empty => simp [mixedDiff_def]
  | insert j₀ S hj₀ ih =>
    have hsplit_sum :
        (∑ r ∈ Fintype.piFinset
            (fun j ↦ if j ∈ insert j₀ S then Finset.Ico (x j) (N j) else {x j}),
          mixedDiff a r) =
          ∑ t ∈ Finset.Ico (x j₀) (N j₀),
            ∑ r ∈ Fintype.piFinset (fun j ↦
                if j ∈ S then Finset.Ico (Function.update x j₀ t j) (N j)
                else {Function.update x j₀ t j}),
              mixedDiff a r := by
      let K := fun j ↦ if j ∈ insert j₀ S then Finset.Ico (x j) (N j) else {x j}
      rw [sum_piFinset_split_coord K j₀ (x j₀), Finset.sum_comm]
      have hK0 : K j₀ = Finset.Ico (x j₀) (N j₀) := by simp [K]
      rw [hK0]
      refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_bij (fun r _ ↦ Function.update r j₀ t)
        (fun r hr ↦ Fintype.mem_piFinset.mpr fun j ↦ by
          by_cases hj : j = j₀
          · subst hj; simp [hj₀]
          · simpa [K, hj, Function.update_of_ne hj] using Fintype.mem_piFinset.mp hr j)
        (fun r₁ hr₁ r₂ hr₂ h ↦ by
          ext j; by_cases hj : j = j₀
          · have h1 : r₁ j₀ = x j₀ := by simpa using Fintype.mem_piFinset.mp hr₁ j₀
            have h2 : r₂ j₀ = x j₀ := by simpa using Fintype.mem_piFinset.mp hr₂ j₀
            rw [hj, h1, h2]
          · have := congr_fun h j; simpa [Function.update_of_ne hj] using this)
        (fun r hr ↦ ⟨Function.update r j₀ (x j₀), Fintype.mem_piFinset.mpr fun j ↦ by
          by_cases hj : j = j₀
          · subst hj; simp
          · simpa [K, hj, Function.update_of_ne hj] using Fintype.mem_piFinset.mp hr j,
          by
            have hr0 : r j₀ = t := by simpa [hj₀] using Fintype.mem_piFinset.mp hr j₀
            rw [Function.update_idem, ← hr0, Function.update_eq_self]⟩)
        (fun _ _ ↦ rfl)
    rw [hsplit_sum, Finset.sum_congr rfl fun t _ ↦ ih (Function.update x j₀ t) fun j hj ↦ by
      simpa [Function.update_of_ne (ne_of_mem_of_not_mem hj hj₀)] using
        hxN j (Finset.mem_insert_of_mem hj)]
    rw [Finset.sum_comm]
    have h_step (u : Finset (Fin m)) (hu : u ∈ S.powerset) :
        (∑ t ∈ Finset.Ico (x j₀) (N j₀), (-1 : ℝ) ^ (S.card - u.card) *
          subsetDiff (Finset.univ \ S) a
            (fun j ↦ if j ∈ u then N j else Function.update x j₀ t j)) =
          (-1 : ℝ) ^ (S.card - u.card) *
            (subsetDiff (Finset.univ \ insert j₀ S) a
                (fun j ↦ if j ∈ insert j₀ u then N j else x j) -
              subsetDiff (Finset.univ \ insert j₀ S) a
                (fun j ↦ if j ∈ u then N j else x j)) := by
      have hj₀u : j₀ ∉ u := fun h' ↦ hj₀ (Finset.mem_powerset.mp hu h')
      have h_sdiff : Finset.univ \ S = insert j₀ (Finset.univ \ insert j₀ S) := by
        ext j; simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, true_and, not_or]
        exact ⟨fun h ↦ if hj : j = j₀ then Or.inl hj else Or.inr ⟨hj, h⟩,
          fun h ↦ h.elim (fun h ↦ h ▸ hj₀) fun ⟨_, h⟩ ↦ h⟩
      have hj₀_not : j₀ ∉ Finset.univ \ insert j₀ S := by simp
      rw [← Finset.mul_sum, h_sdiff, subsetDiff_insert hj₀_not]
      have h_upd (t : ℕ) : (fun j ↦ if j ∈ u then N j else Function.update x j₀ t j) =
          Function.update (fun j ↦ if j ∈ u then N j else x j) j₀ t := by
        ext j; by_cases hj : j = j₀ <;> simp [hj, hj₀u, Function.update_of_ne]
      simp_rw [h_upd, coordDiff_apply, Function.update_idem, Function.update_self]
      rw [sum_Ico_succ_sub
        (fun t ↦ subsetDiff (Finset.univ \ insert j₀ S) a
          (Function.update (fun j ↦ if j ∈ u then N j else x j) j₀ t))
        (hxN j₀ (Finset.mem_insert_self j₀ S))]
      congr 3 <;> ext j <;> by_cases hj : j = j₀ <;> simp [hj, hj₀u]
    rw [Finset.sum_congr rfl h_step]
    rw [Finset.powerset_insert, Finset.sum_union, Finset.card_insert_of_notMem hj₀]
    · rw [Finset.sum_image (fun u₁ hu₁ u₂ hu₂ h ↦ by
        rw [← Finset.erase_insert (fun h' ↦ hj₀ (Finset.mem_powerset.mp hu₁ h')),
          ← Finset.erase_insert (fun h' ↦ hj₀ (Finset.mem_powerset.mp hu₂ h')), h])]
      rw [add_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hj₀u : j₀ ∉ u := fun h' ↦ hj₀ (Finset.mem_powerset.mp hu h')
      have hle := Finset.card_le_card (Finset.mem_powerset.mp hu)
      rw [Finset.card_insert_of_notMem hj₀u, Nat.add_sub_add_right,
        show S.card + 1 - u.card = (S.card - u.card) + 1 by omega, pow_succ', neg_one_mul]
      ring
    · rw [Finset.disjoint_left]; intro u hu hui
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hui
      exact hj₀ (Finset.mem_powerset.mp hu (Finset.mem_insert_self j₀ v))

private lemma abs_subsetDiff_le_tsum {m : ℕ} {S : Finset (Fin m)} (a : (Fin m → ℕ) → ℝ)
    (ha_lim : Tendsto a cofinite (𝓝 0)) (ha_sum : Summable (mixedDiff a)) (x : Fin m → ℕ) :
    |subsetDiff (Finset.univ \ S) a x| ≤
      ∑' r : ({r : Fin m → ℕ | (∀ j ∈ S, x j ≤ r j) ∧ (∀ j ∉ S, r j = x j)} : Set _),
        |mixedDiff a r.1| := by
  let P (r : Fin m → ℕ) : Prop := (∀ j ∈ S, x j ≤ r j) ∧ (∀ j ∉ S, r j = x j)
  have hf_sum : Summable (fun r : Fin m → ℕ ↦ if P r then mixedDiff a r else 0) :=
    Summable.of_norm_bounded ha_sum.norm fun r ↦ by split_ifs <;> simp
  have hlim : Tendsto (fun M : ℕ ↦
        ∑ r ∈ Fintype.piFinset (fun _ : Fin m ↦ Finset.range M),
          if P r then mixedDiff a r else 0) atTop
      (𝓝 (∑' r : Fin m → ℕ, if P r then mixedDiff a r else 0)) :=
    hf_sum.hasSum.comp tendsto_range_box_atTop
  have hlim_eq : Tendsto (fun M : ℕ ↦
        ∑ r ∈ Fintype.piFinset (fun j ↦ if j ∈ S then Finset.Ico (x j) M else {x j}),
          mixedDiff a r) atTop
      (𝓝 (∑' r : Fin m → ℕ, if P r then mixedDiff a r else 0)) := by
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (Finset.univ.sup x + 1)] with M hM
    have hM_ge (j : Fin m) : x j < M := lt_of_le_of_lt (Finset.le_sup (Finset.mem_univ j)) hM
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext r; simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, P]
    constructor
    · rintro ⟨hrM, hr1, hr2⟩ j; split_ifs with hj
      · exact Finset.mem_Ico.mpr ⟨hr1 j hj, hrM j⟩
      · exact Finset.mem_singleton.mpr (hr2 j hj)
    · intro hr; refine ⟨fun j ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
      · have h := hr j; split_ifs at h with hj
        · exact (Finset.mem_Ico.mp h).2
        · rw [Finset.mem_singleton.mp h]; exact hM_ge j
      · have h := hr j; simp only [hj, ↓reduceIte, Finset.mem_Ico] at h; exact h.1
      · have h := hr j; simp only [hj, ↓reduceIte, Finset.mem_singleton] at h; exact h
  have hlim_rhs : Tendsto (fun M : ℕ ↦
        ∑ t ∈ S.powerset, (-1 : ℝ) ^ (S.card - t.card) *
          subsetDiff (Finset.univ \ S) a (fun j ↦ if j ∈ t then M else x j)) atTop
      (𝓝 ((-1 : ℝ) ^ S.card * subsetDiff (Finset.univ \ S) a x)) := by
    have ht_lim (t : Finset (Fin m)) (_ : t ∈ S.powerset) :
        Tendsto (fun M : ℕ ↦ (-1 : ℝ) ^ (S.card - t.card) *
            subsetDiff (Finset.univ \ S) a (fun j ↦ if j ∈ t then M else x j)) atTop
          (𝓝 (if t = ∅ then (-1 : ℝ) ^ S.card * subsetDiff (Finset.univ \ S) a x else 0)) := by
      by_cases hte : t = ∅
      · subst hte; simp
      · simp only [hte, ↓reduceIte]
        rw [← mul_zero ((-1 : ℝ) ^ (S.card - t.card))]
        refine tendsto_const_nhds.mul ?_
        simp only [subsetDiff_def]
        rw [← Finset.sum_const_zero (s := (Finset.univ \ S).powerset)]
        refine tendsto_finset_sum_filter _ _ _ fun u _ ↦ ?_
        rw [← mul_zero ((-1 : ℝ) ^ ((Finset.univ \ S).card - u.card))]
        refine tendsto_const_nhds.mul ?_
        have hcorner : Tendsto (fun M : ℕ ↦ fun j : Fin m ↦
              if j ∈ u then (if j ∈ t then M else x j) + 1 else (if j ∈ t then M else x j))
            atTop cofinite := by
          obtain ⟨j₀, hj₀⟩ := Finset.nonempty_iff_ne_empty.mpr hte
          have hinj : Function.Injective (fun M : ℕ ↦ fun j : Fin m ↦
              if j ∈ u then (if j ∈ t then M else x j) + 1 else (if j ∈ t then M else x j)) :=
            fun M₁ M₂ h ↦ by
              have h0 := congr_fun h j₀
              by_cases hju : j₀ ∈ u <;> simp only [hj₀, hju, ↓reduceIte] at h0 <;> omega
          exact hinj.tendsto_cofinite.comp (Nat.cofinite_eq_atTop ▸ tendsto_id)
        exact ha_lim.comp hcorner
    simpa only [Finset.sum_ite_eq', Finset.mem_powerset, Finset.empty_subset, ↓reduceIte] using
      tendsto_finset_sum_filter S.powerset _ _ ht_lim
  have hlim_rhs' : Tendsto (fun M : ℕ ↦
        ∑ r ∈ Fintype.piFinset (fun j ↦ if j ∈ S then Finset.Ico (x j) M else {x j}),
          mixedDiff a r) atTop
      (𝓝 ((-1 : ℝ) ^ S.card * subsetDiff (Finset.univ \ S) a x)) := by
    refine hlim_rhs.congr' ?_
    filter_upwards [eventually_ge_atTop (Finset.univ.sup x)] with M hM
    exact (subsetDiff_eq_sum_box S a x (fun _ ↦ M) fun j _ ↦
      (Finset.le_sup (Finset.mem_univ j)).trans hM).symm
  have heq := tendsto_nhds_unique hlim_rhs' hlim_eq
  rw [show |subsetDiff (Finset.univ \ S) a x| =
      |∑' r : Fin m → ℕ, if P r then mixedDiff a r else 0| by
    rw [← heq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]]
  have hf_abs : Summable (fun r : Fin m → ℕ ↦ if P r then |mixedDiff a r| else 0) :=
    Summable.of_nonneg_of_le (fun r ↦ by split_ifs <;> simp)
      (fun r ↦ by split_ifs <;> simp) ha_sum.abs
  have hf_norm : Summable (fun r : Fin m → ℕ ↦ ‖if P r then mixedDiff a r else 0‖) := by
    refine hf_abs.congr fun r ↦ ?_
    by_cases hP : P r <;> simp [hP]
  have hnorm : |∑' r : Fin m → ℕ, if P r then mixedDiff a r else 0| ≤
      ∑' r : Fin m → ℕ, if P r then |mixedDiff a r| else 0 :=
    (norm_tsum_le_tsum_norm hf_norm).trans_eq (tsum_congr fun r ↦ by
      by_cases hP : P r <;> simp [hP])
  refine hnorm.trans_eq ?_
  rw [_root_.tsum_subtype ({r : Fin m → ℕ | P r}) (fun r ↦ |mixedDiff a r|)]
  exact tsum_congr fun r ↦ by by_cases hP : P r <;> simp [Set.indicator, P, hP]

/-- Multidimensional Abel summation in `Lp ℝ 1 μ` along rectangular partial sums, under a
coordinatewise monotone `L¹` envelope `B` for `boxPartialSum b r`. -/
theorem multi_abel_l1 {m : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (a : (Fin m → ℕ) → ℝ) (b : (Fin m → ℕ) → Lp ℝ 1 μ)
    (ha_lim : Tendsto a cofinite (𝓝 0)) (ha_sum : Summable (mixedDiff a))
    (B : (Fin m → ℕ) → ℝ) (hB_mono : Monotone B) (hB_le : ∀ r, ‖boxPartialSum b r‖ ≤ B r)
    (hb_sum : Summable (fun r ↦ |mixedDiff a r| * B r)) :
    Tendsto (fun N : Fin m → ℕ ↦ ∑ i ∈ boxFinset N, a i • b i) atTop
      (𝓝 ((-1 : ℝ) ^ m • ∑' r : Fin m → ℕ, mixedDiff a r • boxPartialSum b r)) := by
  have hsum_lp : Summable (fun r : Fin m → ℕ ↦ mixedDiff a r • boxPartialSum b r) :=
    Summable.of_norm_bounded hb_sum fun r ↦ by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hB_le r) (abs_nonneg _)
  have hmain : Tendsto (fun N : Fin m → ℕ ↦ (-1 : ℝ) ^ m •
        ∑ r ∈ boxFinset N, mixedDiff a r • boxPartialSum b r) atTop
      (𝓝 ((-1 : ℝ) ^ m • ∑' r : Fin m → ℕ, mixedDiff a r • boxPartialSum b r)) :=
    tendsto_const_nhds.smul (hsum_lp.hasSum.comp tendsto_boxFinset_atTop)
  have hbd (s : Finset (Fin m)) (hs : s.Nonempty) :
      Tendsto (fun N : Fin m → ℕ ↦ (-1 : ℝ) ^ (m - s.card) •
        ∑ r ∈ Fintype.piFinset (fun j ↦ if j ∈ s then {N j} else Finset.range (N j + 1)),
          (subsetDiff (Finset.univ \ s) a (fun j ↦ if j ∈ s then N j + 1 else r j)) •
            boxPartialSum b r) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    let tailSet (N : Fin m → ℕ) : Set (Fin m → ℕ) := {r' | ∀ j ∈ s, N j + 1 ≤ r' j}
    have hnorm_le (N : Fin m → ℕ) : ‖(-1 : ℝ) ^ (m - s.card) •
          ∑ r ∈ Fintype.piFinset (fun j ↦ if j ∈ s then {N j} else Finset.range (N j + 1)),
            (subsetDiff (Finset.univ \ s) a (fun j ↦ if j ∈ s then N j + 1 else r j)) •
              boxPartialSum b r‖ ≤
        ∑' r' : tailSet N, |mixedDiff a r'.1| * B r'.1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      refine (norm_sum_le _ _).trans ?_
      let Rbox := Fintype.piFinset (fun j ↦ if j ∈ s then {N j} else Finset.range (N j + 1))
      let slice (r : Fin m → ℕ) : Set (Fin m → ℕ) :=
        {r' | (∀ j ∈ s, N j + 1 ≤ r' j) ∧ (∀ j ∉ s, r' j = r j)}
      have hterm (r : Fin m → ℕ) (hr : r ∈ Rbox) :
          ‖(subsetDiff (Finset.univ \ s) a (fun j ↦ if j ∈ s then N j + 1 else r j)) •
              boxPartialSum b r‖ ≤
            ∑' r' : slice r, |mixedDiff a r'.1| * B r'.1 := by
        rw [norm_smul, Real.norm_eq_abs]
        have hsd := abs_subsetDiff_le_tsum (S := s) a ha_lim ha_sum
          (fun j ↦ if j ∈ s then N j + 1 else r j)
        have hset : {r' : Fin m → ℕ | (∀ j ∈ s, (if j ∈ s then N j + 1 else r j) ≤ r' j) ∧
              (∀ j ∉ s, r' j = if j ∈ s then N j + 1 else r j)} = slice r := by
          ext r'; simp only [Set.mem_ofPred_eq, slice]
          refine and_congr (forall₂_congr fun j hj ↦ by simp [hj])
            (forall₂_congr fun j hj ↦ by simp [hj])
        have hsd' : |subsetDiff (Finset.univ \ s) a (fun j ↦ if j ∈ s then N j + 1 else r j)| ≤
            ∑' r' : slice r, |mixedDiff a r'.1| := by
          refine hsd.trans_eq ?_
          have e1 := _root_.tsum_subtype {r' : Fin m → ℕ |
            (∀ j ∈ s, (if j ∈ s then N j + 1 else r j) ≤ r' j) ∧
              (∀ j ∉ s, r' j = if j ∈ s then N j + 1 else r j)} (fun u ↦ |mixedDiff a u|)
          have e2 := _root_.tsum_subtype (slice r) (fun u ↦ |mixedDiff a u|)
          rw [e1, e2, hset]
        have h1 : |subsetDiff (Finset.univ \ s) a (fun j ↦ if j ∈ s then N j + 1 else r j)| *
              ‖boxPartialSum b r‖ ≤ (∑' r' : slice r, |mixedDiff a r'.1|) * B r :=
          mul_le_mul hsd' (hB_le r) (norm_nonneg _) (tsum_nonneg fun _ ↦ abs_nonneg _)
        refine h1.trans ?_
        have hsub_s : Summable fun r' : slice r ↦ |mixedDiff a r'.1| := ha_sum.abs.subtype _
        have hsub_sB : Summable fun r' : slice r ↦ |mixedDiff a r'.1| * B r'.1 := hb_sum.subtype _
        rw [← tsum_mul_right]
        refine (hsub_s.mul_right (B r)).tsum_le_tsum (fun r' ↦ ?_) hsub_sB
        refine mul_le_mul_of_nonneg_left (hB_mono fun j ↦ ?_) (abs_nonneg _)
        by_cases hj : j ∈ s
        · have hrj : r j = N j := by simpa [hj] using Fintype.mem_piFinset.mp hr j
          rw [hrj]; exact Nat.le_of_lt (Nat.lt_of_succ_le (r'.2.1 j hj))
        · rw [r'.2.2 j hj]
      refine (Finset.sum_le_sum hterm).trans ?_
      have hdisj : PairwiseDisjoint (Rbox : Set (Fin m → ℕ)) slice := by
        intro r₁ hr₁ r₂ hr₂ hne
        dsimp only [Function.onFun]
        rw [Set.disjoint_left]; intro r' hr₁' hr₂'; apply hne; ext j
        by_cases hj : j ∈ s
        · have h1 := Fintype.mem_piFinset.mp (Finset.mem_coe.mp hr₁) j
          have h2 := Fintype.mem_piFinset.mp (Finset.mem_coe.mp hr₂) j
          simp only [hj, ↓reduceIte, Finset.mem_singleton] at h1 h2; exact h1.trans h2.symm
        · exact (hr₁'.2 j hj).symm.trans (hr₂'.2 j hj)
      let indSlice (r r' : Fin m → ℕ) : ℝ :=
        Set.indicator (slice r) (fun u ↦ |mixedDiff a u| * B u) r'
      have h_eq1 : (∑ r ∈ Rbox, ∑' r' : slice r, |mixedDiff a r'.1| * B r'.1) =
          ∑' r' : Fin m → ℕ, ∑ r ∈ Rbox, indSlice r r' := by
        have h_rw (r : Fin m → ℕ) :
            (∑' r' : slice r, |mixedDiff a r'.1| * B r'.1) = ∑' r' : Fin m → ℕ, indSlice r r' :=
          _root_.tsum_subtype (slice r) (fun u ↦ |mixedDiff a u| * B u)
        simp_rw [h_rw]
        exact (Summable.tsum_finsetSum fun r _ ↦ hb_sum.indicator (slice r)).symm
      rw [h_eq1, _root_.tsum_subtype (tailSet N) (fun u ↦ |mixedDiff a u| * B u)]
      refine (summable_sum fun r _ ↦ hb_sum.indicator (slice r)).tsum_le_tsum
        (fun r' ↦ ?_) (hb_sum.indicator (tailSet N))
      by_cases hmem : ∃ r ∈ Rbox, r' ∈ slice r
      · obtain ⟨r₀, hr₀, hr₀'⟩ := hmem
        rw [Finset.sum_eq_single r₀ (fun r hr hne ↦ by
            dsimp only [indSlice]
            exact Set.indicator_of_notMem
              (Set.disjoint_left.mp (hdisj hr₀ hr hne.symm) hr₀') _)
            (fun h ↦ (h hr₀).elim)]
        dsimp only [indSlice]
        rw [Set.indicator_of_mem hr₀', Set.indicator_of_mem hr₀'.1]
      · push Not at hmem
        rw [Finset.sum_eq_zero fun r hr ↦ by
            dsimp only [indSlice]; exact Set.indicator_of_notMem (hmem r hr) _]
        exact Set.indicator_nonneg (fun u _ ↦
          mul_nonneg (abs_nonneg _) ((norm_nonneg _).trans (hB_le u))) r'
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hnorm_le ?_
    obtain ⟨j₀, hj₀⟩ := hs
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨F, hF⟩ := eventually_atTop.mp (hb_sum.hasSum (Metric.ball_mem_nhds _ hε))
    let N₀ : Fin m → ℕ := fun j ↦ F.sup (fun r' ↦ r' j)
    refine ⟨N₀, fun N hN ↦ ?_⟩
    have hnn : 0 ≤ ∑' r' : tailSet N, |mixedDiff a r'.1| * B r'.1 :=
      tsum_nonneg fun r' ↦ mul_nonneg (abs_nonneg _) ((norm_nonneg _).trans (hB_le r'.1))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn,
      _root_.tsum_subtype (tailSet N) (fun u ↦ |mixedDiff a u| * B u)]
    have hdisjF : Disjoint (F : Set (Fin m → ℕ)) (tailSet N) := by
      rw [Set.disjoint_left]; intro r' hr'F hr't
      have h1 : r' j₀ ≤ N₀ j₀ := Finset.le_sup (f := fun r' ↦ r' j₀) (Finset.mem_coe.mp hr'F)
      have h2 : N j₀ + 1 ≤ r' j₀ := hr't j₀ hj₀
      have h3 : N₀ j₀ ≤ N j₀ := hN j₀
      omega
    have hle_compl : ∑' r' : Fin m → ℕ, Set.indicator (tailSet N)
          (fun u ↦ |mixedDiff a u| * B u) r' +
        ∑ r' ∈ F, |mixedDiff a r'| * B r' ≤
        ∑' r' : Fin m → ℕ, |mixedDiff a r'| * B r' := by
      have hF_eq : ∑ r' ∈ F, |mixedDiff a r'| * B r' =
          ∑' r' : Fin m → ℕ, Set.indicator (F : Set (Fin m → ℕ))
            (fun u ↦ |mixedDiff a u| * B u) r' := by
        rw [tsum_eq_sum (s := F) fun r' hr' ↦ Set.indicator_of_notMem hr' _]
        exact Finset.sum_congr rfl fun r' hr' ↦
          (Set.indicator_of_mem (Finset.mem_coe.mpr hr') (fun u ↦ |mixedDiff a u| * B u)).symm
      rw [hF_eq, ← (hb_sum.indicator _).tsum_add (hb_sum.indicator _)]
      refine ((hb_sum.indicator _).add (hb_sum.indicator _)).tsum_le_tsum (fun r' ↦ ?_) hb_sum
      by_cases hr'F : r' ∈ (F : Set (Fin m → ℕ))
      · have hr't : r' ∉ tailSet N := Set.disjoint_left.mp hdisjF hr'F
        simp [Set.indicator_of_notMem hr't, Set.indicator_of_mem hr'F]
      · simp only [Set.indicator_of_notMem hr'F, add_zero]
        by_cases hr't : r' ∈ tailSet N
        · simp [Set.indicator_of_mem hr't]
        · simp [Set.indicator_of_notMem hr't,
            mul_nonneg (abs_nonneg _) ((norm_nonneg _).trans (hB_le r'))]
    have hFball := hF F le_rfl
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at hFball
    linarith
  have hsum_eq : (fun N : Fin m → ℕ ↦ ∑ i ∈ boxFinset N, a i • b i) =
      fun N ↦ ((-1 : ℝ) ^ m • ∑ r ∈ boxFinset N, mixedDiff a r • boxPartialSum b r) +
        ∑ s ∈ (Finset.univ : Finset (Finset (Fin m))).erase ∅,
          (-1 : ℝ) ^ (m - s.card) •
            ∑ r ∈ Fintype.piFinset (fun j ↦ if j ∈ s then {N j} else Finset.range (N j + 1)),
              (subsetDiff (Finset.univ \ s) a (fun j ↦ if j ∈ s then N j + 1 else r j)) •
                boxPartialSum b r := by
    ext1 N
    rw [mixedDiff_box_telescope N a b,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset (Fin m)))]
    simp [boxFinset_def, mixedDiff_def]
  rw [hsum_eq]
  have htail : Tendsto (fun N : Fin m → ℕ ↦
      ∑ s ∈ (Finset.univ : Finset (Finset (Fin m))).erase ∅, (-1 : ℝ) ^ (m - s.card) •
        ∑ r ∈ Fintype.piFinset (fun j ↦ if j ∈ s then {N j} else Finset.range (N j + 1)),
          (subsetDiff (Finset.univ \ s) a (fun j ↦ if j ∈ s then N j + 1 else r j)) •
            boxPartialSum b r) atTop (𝓝 0) := by
    rw [← Finset.sum_const_zero (s := (Finset.univ : Finset (Finset (Fin m))).erase ∅)]
    exact tendsto_finset_sum_filter _ _ _ fun s hs ↦
      hbd s (Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hs))
  simpa only [add_zero] using hmain.add htail

/-- Failure of unconditional `HasSum` in `multi_abel_l1` when interpreted as unconditional
convergence rather than rectangular partial sums: `a_i = 1/(i+1)`, `b_i = (-1)^i` in `m = 1`
satisfies all `ℓ¹` and decay hypotheses of `\label{lem:multi_abel}` yet `a • b` is not summable. -/
theorem not_multi_abel_l1_unconditional :
    ∃ (a : (Fin 1 → ℕ) → ℝ) (b : (Fin 1 → ℕ) → Lp ℝ 1 (Measure.dirac ())),
      Tendsto a cofinite (𝓝 0) ∧ Summable (mixedDiff a) ∧
        Summable (fun r ↦ |mixedDiff a r| * ‖boxPartialSum b r‖) ∧
        ¬ Summable (fun i ↦ a i • b i) := by
  let μ : Measure Unit := Measure.dirac ()
  let u0 : Lp ℝ 1 μ := (memLp_const (1 : ℝ)).toLp (fun _ ↦ 1)
  have hu0_ae : (⇑u0 : Unit → ℝ) =ᵐ[μ] fun _ ↦ 1 := (memLp_const (1 : ℝ)).coeFn_toLp
  have hu0_norm : ‖u0‖ = 1 := by
    rw [MeasureTheory.L1.norm_eq_integral_norm,
      integral_congr_ae (hu0_ae.mono fun _ hy ↦ by rw [hy, Real.norm_of_nonneg zero_le_one])]
    simp [μ]
  have hu0_int : ∫ x, u0 x ∂μ = 1 := by
    rw [integral_congr_ae hu0_ae]; simp [μ]
  let a : (Fin 1 → ℕ) → ℝ := fun i ↦ 1 / ((i 0 : ℝ) + 1)
  let b : (Fin 1 → ℕ) → Lp ℝ 1 μ := fun i ↦ ((-1 : ℝ) ^ i 0) • u0
  have ha_lim : Tendsto a cofinite (𝓝 0) :=
    ((Nat.cofinite_eq_atTop ▸ tendsto_one_div_add_atTop_nhds_zero_nat) :
      Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) cofinite (𝓝 0)).comp
      (Equiv.funUnique (Fin 1) ℕ).injective.tendsto_cofinite
  have hm_eq (r : Fin 1 → ℕ) :
      mixedDiff a r = -(1 / (((r 0 : ℝ) + 1) * ((r 0 : ℝ) + 2))) := by
    rw [mixedDiff_eq_sum]
    have hpow : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by
      ext s; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      by_cases h0 : (0 : Fin 1) ∈ s
      · right; ext j; fin_cases j; simp [h0]
      · left; ext j; fin_cases j; simp [h0]
    rw [hpow, Finset.sum_pair (by decide)]; simp only [Finset.card_empty, Finset.card_singleton,
      Nat.sub_zero, pow_one, Nat.sub_self, pow_zero, one_mul, Finset.notMem_empty, ↓reduceIte,
      Finset.mem_singleton, Nat.cast_add, Nat.cast_one, neg_mul, a]
    have h1 : (r 0 : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (r 0 : ℝ) + 2 ≠ 0 := by positivity
    field_simp; ring
  have hm_sum : Summable (mixedDiff a) := by
    have htel (n : ℕ) : 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) =
        1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) := by
      have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
      field_simp; ring
    have h0 : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) :=
      ⟨1, (hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ by
        rw [← htel n]; positivity) _).mpr <| by
        have hs (N : ℕ) : ∑ n ∈ Finset.range N, (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) =
            1 - 1 / ((N : ℝ) + 1) := by
          have hsub := Finset.sum_range_sub' (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) N
          simpa [Nat.cast_add, add_assoc, one_add_one_eq_two] using hsub
        have hlim : Tendsto (fun N : ℕ ↦ 1 - 1 / ((N : ℝ) + 1)) atTop (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
            tendsto_one_div_add_atTop_nhds_zero_nat
        exact hlim.congr fun N ↦ (hs N).symm⟩
    rw [← (Equiv.funUnique (Fin 1) ℕ).symm.summable_iff]
    exact h0.neg.congr fun n ↦ by simp [htel, hm_eq]
  refine ⟨a, b, ha_lim, hm_sum, ?_, ?_⟩
  · refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (abs_nonneg _) (norm_nonneg _))
      (fun r ↦ ?_) hm_sum.abs
    have hbd : ‖boxPartialSum b r‖ ≤ 1 := by
      have hsum_b : boxPartialSum b r = (∑ k ∈ Finset.range (r 0 + 1), (-1 : ℝ) ^ k) • u0 := by
        rw [boxPartialSum_apply, boxFinset_def]
        calc ∑ i ∈ Fintype.piFinset (fun _ : Fin 1 ↦ Finset.range (r 0 + 1)),
              ((-1 : ℝ) ^ i 0) • u0
          _ = (∑ i ∈ Fintype.piFinset (fun _ : Fin 1 ↦ Finset.range (r 0 + 1)),
                (-1 : ℝ) ^ i 0) • u0 := Finset.sum_smul.symm
          _ = (∑ k ∈ Finset.range (r 0 + 1), (-1 : ℝ) ^ k) • u0 := by
              congr 1
              exact Finset.sum_bij (fun i _ ↦ i 0)
                (fun i hi ↦ by simpa using Fintype.mem_piFinset.mp hi 0)
                (fun i₁ _ i₂ _ h ↦ funext fun j ↦ by fin_cases j; exact h)
                (fun k hk ↦ ⟨fun _ ↦ k, Fintype.mem_piFinset.mpr fun _ ↦ hk, rfl⟩)
                (fun _ _ ↦ rfl)
      rw [hsum_b, norm_smul, hu0_norm, mul_one, Real.norm_eq_abs]
      have halt (N : ℕ) : |∑ k ∈ Finset.range N, (-1 : ℝ) ^ k| ≤ 1 := by
        rcases Nat.even_or_odd' N with ⟨m, rfl | rfl⟩
        · have h2 (m : ℕ) : ∑ k ∈ Finset.range (2 * m), (-1 : ℝ) ^ k = 0 := by
            induction m with | zero => simp | succ m ih =>
              rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.sum_range_succ,
                Finset.sum_range_succ, ih]; simp [pow_add]
          rw [h2 m]; norm_num
        · have h2 (m : ℕ) : ∑ k ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ k = 1 := by
            induction m with | zero => simp | succ m ih =>
              rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by omega, Finset.sum_range_succ,
                Finset.sum_range_succ, ih]; simp [pow_add]
          rw [h2 m]; norm_num
      exact halt (r 0 + 1)
    exact mul_le_of_le_one_right (abs_nonneg _) hbd
  · intro hsum
    let L0 : Lp ℝ 1 μ →ₗ[ℝ] ℝ :=
      { toFun := fun f ↦ ∫ x, f x ∂μ
        map_add' := fun f g ↦ by
          rw [integral_congr_ae (Lp.coeFn_add f g)]
          exact integral_add ((Lp.memLp f).integrable le_rfl) ((Lp.memLp g).integrable le_rfl)
        map_smul' := fun c f ↦ by
          rw [integral_congr_ae (Lp.coeFn_smul c f)]
          exact integral_const_mul c _ }
    let L : Lp ℝ 1 μ →L[ℝ] ℝ := L0.mkContinuous 1 fun f ↦ by
      rw [one_mul, Real.norm_eq_abs, MeasureTheory.L1.norm_eq_integral_norm]
      exact abs_integral_le_integral_abs
    have hnorm := (L.summable hsum).abs
    rw [← (Equiv.funUnique (Fin 1) ℕ).symm.summable_iff] at hnorm
    change Summable (fun n : ℕ ↦ |L (a (fun _ ↦ n) • b (fun _ ↦ n))|) at hnorm
    have heq : (fun n : ℕ ↦ |L (a (fun _ ↦ n) • b (fun _ ↦ n))|) =
        fun n : ℕ ↦ 1 / ((n : ℝ) + 1) := by
      ext n
      have hl : L (a (fun _ ↦ n) • b (fun _ ↦ n)) = a (fun _ ↦ n) * (-1 : ℝ) ^ n := by
        simp only [b, smul_smul, L.map_smul, smul_eq_mul]; change _ * ∫ x, u0 x ∂μ = _
        rw [hu0_int, mul_one]
      rw [hl, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
        abs_of_pos (by positivity : (0 : ℝ) < a (fun _ ↦ n))]
    rw [heq] at hnorm
    exact Real.not_summable_one_div_natCast
      ((summable_nat_add_iff 1).mp (by simpa [Nat.cast_add, add_comm] using hnorm))

/-- Failure of rectangular partial-sum convergence in `multi_abel_l1` without a coordinatewise
monotone `L¹` majorant `B` (`\label{lem:multi_abel}`, `main.tex:939-949`): in `m = 1`,
`a_{2q} = a_{2q+1} = 2^{-q}` and `b_{2q} = 10^q`, `b_{2q+1} = -10^q` satisfy `a_i → 0`,
`Δ^1 a ∈ ℓ¹`, and `∑_r |Δ^1 a_r| ‖(I_1 b)_r‖_{L¹} = 0 < ∞`, yet the rectangular partial sums
`∑_{i ∈ boxFinset N} a_i • b_i` diverge (`‖S_{2q}‖_{L¹} = 5^q → ∞`). -/
theorem not_multi_abel_l1_rectangular :
    ∃ (a : (Fin 1 → ℕ) → ℝ) (b : (Fin 1 → ℕ) → Lp ℝ 1 (Measure.dirac ())),
      Tendsto a cofinite (𝓝 0) ∧ Summable (mixedDiff a) ∧
        Summable (fun r ↦ |mixedDiff a r| * ‖boxPartialSum b r‖) ∧
        ¬ ∃ L : Lp ℝ 1 (Measure.dirac ()),
          Tendsto (fun N : Fin 1 → ℕ ↦ ∑ i ∈ boxFinset N, a i • b i) atTop (𝓝 L) := by
  let μ : Measure Unit := Measure.dirac ()
  let u0 : Lp ℝ 1 μ := (memLp_const (1 : ℝ)).toLp (fun _ ↦ 1)
  have hu0_ae : (⇑u0 : Unit → ℝ) =ᵐ[μ] fun _ ↦ 1 := (memLp_const (1 : ℝ)).coeFn_toLp
  have hu0_norm : ‖u0‖ = 1 := by
    rw [MeasureTheory.L1.norm_eq_integral_norm,
      integral_congr_ae (hu0_ae.mono fun _ hy ↦ by rw [hy, Real.norm_of_nonneg zero_le_one])]
    simp [μ]
  let a : (Fin 1 → ℕ) → ℝ := fun i ↦ (1 / 2 : ℝ) ^ (i 0 / 2)
  let b : (Fin 1 → ℕ) → Lp ℝ 1 μ := fun i ↦
    (if i 0 % 2 = 0 then (10 : ℝ) ^ (i 0 / 2) else -((10 : ℝ) ^ (i 0 / 2))) • u0
  have ha_lim : Tendsto a cofinite (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hdiv : Tendsto (fun n : ℕ ↦ n / 2) atTop atTop :=
      tendsto_atTop_atTop.mpr fun K ↦ ⟨2 * K, fun n hn ↦ by omega⟩
    exact ((Nat.cofinite_eq_atTop ▸ hpow.comp hdiv) :
      Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n / 2)) cofinite (𝓝 0)).comp
      (Equiv.funUnique (Fin 1) ℕ).injective.tendsto_cofinite
  have hm_eq (r : Fin 1 → ℕ) :
      mixedDiff a r = a (fun j ↦ r j + 1) - a r := by
    rw [mixedDiff_eq_sum]
    have hpow : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by
      ext s; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      by_cases h0 : (0 : Fin 1) ∈ s
      · right; ext j; fin_cases j; simp [h0]
      · left; ext j; fin_cases j; simp [h0]
    rw [hpow, Finset.sum_pair (by decide)]
    simp only [Finset.card_empty, Finset.card_singleton, Nat.sub_zero, pow_one, Nat.sub_self,
      pow_zero, one_mul, Finset.notMem_empty, ↓reduceIte, Finset.mem_singleton, neg_mul]
    simp only [a, ↓reduceIte]
    ring
  have hm_even (q : ℕ) (r : Fin 1 → ℕ) (hr : r 0 = 2 * q) : mixedDiff a r = 0 := by
    rw [hm_eq]
    simp only [a, hr, show (2 * q + 1) / 2 = q by omega, show (2 * q) / 2 = q by omega, sub_self]
  have hm_odd (q : ℕ) (r : Fin 1 → ℕ) (hr : r 0 = 2 * q + 1) :
      mixedDiff a r = -((1 / 2 : ℝ) ^ (q + 1)) := by
    rw [hm_eq]
    simp only [a, hr, show (2 * q + 1 + 1) / 2 = q + 1 by omega,
      show (2 * q + 1) / 2 = q by omega]
    rw [pow_succ]; ring
  have hm_sum : Summable (mixedDiff a) := by
    rw [← (Equiv.funUnique (Fin 1) ℕ).symm.summable_iff]
    refine Summable.of_norm_bounded (summable_geometric_of_lt_one (by norm_num) (by norm_num) :
      Summable (fun n : ℕ ↦ (3 / 4 : ℝ) ^ n)) fun n ↦ ?_
    change ‖mixedDiff a (fun _ ↦ n)‖ ≤ (3 / 4 : ℝ) ^ n
    rcases Nat.even_or_odd' n with ⟨q, rfl | rfl⟩
    · rw [hm_even q _ rfl, norm_zero]; positivity
    · rw [hm_odd q _ rfl, norm_neg, Real.norm_of_nonneg (by positivity), pow_succ,
        show (2 * q + 1) = 2 * q + 1 from rfl, pow_succ, pow_mul]
      refine mul_le_mul (pow_le_pow_left₀ (by norm_num) (by norm_num) q) (by norm_num)
        (by positivity) (by positivity)
  have hbox_even (q : ℕ) :
      (∑ k ∈ Finset.range (2 * q),
        (if k % 2 = 0 then (10 : ℝ) ^ (k / 2) else -((10 : ℝ) ^ (k / 2)))) = 0 := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show 2 * (q + 1) = 2 * q + 1 + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, ih]
      simp [show (2 * q) % 2 = 0 by omega, show (2 * q) / 2 = q by omega,
        show (2 * q + 1) / 2 = q by omega]
  have hbox_sum : Summable (fun r ↦ |mixedDiff a r| * ‖boxPartialSum b r‖) := by
    have hzero : (fun r ↦ |mixedDiff a r| * ‖boxPartialSum b r‖) = 0 := by
      ext r
      rcases Nat.even_or_odd' (r 0) with ⟨q, hq | hq⟩
      · simp [hm_even q r hq]
      · have hsum_b : boxPartialSum b r =
            (∑ k ∈ Finset.range (r 0 + 1),
              (if k % 2 = 0 then (10 : ℝ) ^ (k / 2) else -((10 : ℝ) ^ (k / 2)))) • u0 := by
          rw [boxPartialSum_apply, boxFinset_def]
          calc ∑ i ∈ Fintype.piFinset (fun _ : Fin 1 ↦ Finset.range (r 0 + 1)), b i
            _ = (∑ i ∈ Fintype.piFinset (fun _ : Fin 1 ↦ Finset.range (r 0 + 1)),
                  (if i 0 % 2 = 0 then (10 : ℝ) ^ (i 0 / 2)
                  else -((10 : ℝ) ^ (i 0 / 2)))) • u0 := by
                simp only [b]; exact Finset.sum_smul.symm
            _ = _ := by
                congr 1
                exact Finset.sum_bij (fun i _ ↦ i 0)
                  (fun i hi ↦ by simpa using Fintype.mem_piFinset.mp hi 0)
                  (fun i₁ _ i₂ _ h ↦ funext fun j ↦ by fin_cases j; exact h)
                  (fun k hk ↦ ⟨fun _ ↦ k, Fintype.mem_piFinset.mpr fun _ ↦ hk, rfl⟩)
                  (fun _ _ ↦ rfl)
        rw [hsum_b, hq, show 2 * q + 1 + 1 = 2 * (q + 1) by omega, hbox_even (q + 1),
          zero_smul, norm_zero, mul_zero, Pi.zero_apply]
    rw [hzero]; exact summable_zero
  refine ⟨a, b, ha_lim, hm_sum, hbox_sum, ?_⟩
  rintro ⟨L, hL⟩
  have hsum_q (q : ℕ) :
      (∑ k ∈ Finset.range (2 * q + 1),
        (1 / 2 : ℝ) ^ (k / 2) *
          (if k % 2 = 0 then (10 : ℝ) ^ (k / 2) else -((10 : ℝ) ^ (k / 2)))) = (5 : ℝ) ^ q := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show 2 * (q + 1) + 1 = (2 * q + 1) + 1 + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, ih]
      simp only [show (2 * q + 1) % 2 ≠ 0 by omega, ↓reduceIte,
        show (2 * q + 1 + 1) % 2 = 0 by omega, show (2 * q + 1) / 2 = q by omega,
        show (2 * q + 1 + 1) / 2 = q + 1 by omega]
      have h5 (k : ℕ) : (1 / 2 : ℝ) ^ k * (10 : ℝ) ^ k = (5 : ℝ) ^ k := by
        rw [← mul_pow]; norm_num
      rw [mul_neg, h5 q, h5 (q + 1)]
      ring
  have hS_eq (q : ℕ) :
      (∑ i ∈ boxFinset (fun _ : Fin 1 ↦ 2 * q), a i • b i) = ((5 : ℝ) ^ q) • u0 := by
    rw [boxFinset_def]
    calc ∑ i ∈ Fintype.piFinset (fun _ : Fin 1 ↦ Finset.range (2 * q + 1)), a i • b i
      _ = (∑ i ∈ Fintype.piFinset (fun _ : Fin 1 ↦ Finset.range (2 * q + 1)),
            a i * (if i 0 % 2 = 0 then (10 : ℝ) ^ (i 0 / 2)
              else -((10 : ℝ) ^ (i 0 / 2)))) • u0 := by
          simp only [b, smul_smul]; exact Finset.sum_smul.symm
      _ = (∑ k ∈ Finset.range (2 * q + 1),
            (1 / 2 : ℝ) ^ (k / 2) *
              (if k % 2 = 0 then (10 : ℝ) ^ (k / 2) else -((10 : ℝ) ^ (k / 2)))) • u0 := by
          congr 1
          exact Finset.sum_bij (fun i _ ↦ i 0)
            (fun i hi ↦ by simpa using Fintype.mem_piFinset.mp hi 0)
            (fun i₁ _ i₂ _ h ↦ funext fun j ↦ by fin_cases j; exact h)
            (fun k hk ↦ ⟨fun _ ↦ k, Fintype.mem_piFinset.mpr fun _ ↦ hk, rfl⟩)
            (fun _ _ ↦ rfl)
      _ = ((5 : ℝ) ^ q) • u0 := by rw [hsum_q q]
  have hnorm_lim := hL.norm
  obtain ⟨N₀, hN₀⟩ :=
    eventually_atTop.mp (hnorm_lim.eventually (Metric.ball_mem_nhds _ zero_lt_one))
  obtain ⟨q₀, hq₀⟩ := eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 5)).eventually_gt_atTop
      (‖L‖ + 1))
  let q := max q₀ (N₀ 0)
  have hle : N₀ ≤ fun _ : Fin 1 ↦ 2 * q := fun j ↦ by
    fin_cases j; dsimp only [q]; exact (le_max_right q₀ (N₀ 0)).trans (by omega)
  have hbd := hN₀ (fun _ : Fin 1 ↦ 2 * q) hle
  rw [Real.dist_eq, abs_sub_lt_iff] at hbd
  have h5q : ‖∑ i ∈ boxFinset (fun _ : Fin 1 ↦ 2 * q), a i • b i‖ = (5 : ℝ) ^ q := by
    rw [hS_eq q, norm_smul, hu0_norm, mul_one, Real.norm_of_nonneg (by positivity)]
  have hgt : ‖L‖ + 1 < (5 : ℝ) ^ q := hq₀ q (le_max_left q₀ (N₀ 0))
  linarith

end MultiDimAbel

/-! ### 3. Multivariate Fourier-Diagonal Lebesgue Constant Bound -/

section MultivariateLebesgueBound

/-- Multivariate Fourier-diagonal Lebesgue constant bound:
for any Mercer decomposition on `unitCube m` under `uniformCubeMeasure m` whose eigenfunctions
are `∏ j, realFourierBasis1D (e i j) (coordProj m x j)`,
`lebesgueConst M tau ≤ 6^m * ∑' α, |mixedDiff h α| * ∏ j, log(e + α_j + 1)`. -/
theorem lebesgueConst_productMercer_le {m : ℕ} (e : ℕ ≃ (Fin m → ℕ))
    {k : unitCube m → unitCube m → ℝ} (M : MercerDecomposition k (uniformCubeMeasure m))
    (hφ : ∀ i x, M.eigenfun i x = ∏ j : Fin m, realFourierBasis1D (e i j) (coordProj m x j))
    {tau : ℝ} (htau : 0 < tau)
    (hSum : Summable (fun α : Fin m → ℕ ↦
      |mixedDiff (fun β ↦ M.eigenval (e.symm β) / (tau + M.eigenval (e.symm β))) α| *
        ∏ j : Fin m, Real.log (Real.exp 1 + (α j + 1 : ℝ)))) :
    lebesgueConst M tau ≤ (6 : ℝ) ^ m * ∑' α : Fin m → ℕ,
      |mixedDiff (fun β ↦ M.eigenval (e.symm β) / (tau + M.eigenval (e.symm β))) α| *
        ∏ j : Fin m, Real.log (Real.exp 1 + (α j + 1 : ℝ)) := by
  have : IsProbabilityMeasure (uniformCubeMeasure m) := isProbabilityMeasure_uniformCubeMeasure m
  have : IsProbabilityMeasure witnessMeasure := isProbabilityMeasure_witnessMeasure
  let h (β : Fin m → ℕ) : ℝ := M.eigenval (e.symm β) / (tau + M.eigenval (e.symm β))
  let L (α : Fin m → ℕ) : ℝ := ∏ j : Fin m, Real.log (Real.exp 1 + (α j + 1 : ℝ))
  let B (α : Fin m → ℕ) : ℝ := (6 : ℝ) ^ m * L α
  have hL_ge (α : Fin m → ℕ) : 1 ≤ L α := by
    have : ∏ _j : Fin m, (1 : ℝ) ≤ L α := Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one)
      fun j _ ↦ one_le_log_exp_one_add_nat (α j)
    simpa using this
  have hB_mono : Monotone B := fun r₁ r₂ hr ↦ mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun j _ ↦ zero_le_one.trans (one_le_log_exp_one_add_nat (r₁ j)))
      fun j _ ↦ Real.log_le_log (by positivity) (by gcongr; exact hr j)) (by positivity)
  have h_sum_diff : Summable (mixedDiff h) := by
    refine Summable.of_norm_bounded hSum fun α ↦ ?_
    rw [Real.norm_eq_abs]; exact le_mul_of_one_le_right (abs_nonneg _) (hL_ge α)
  have h_lim : Tendsto h cofinite (𝓝 0) := by
    have he_lim : Tendsto (fun β ↦ M.eigenval (e.symm β)) cofinite (𝓝 0) :=
      M.summable_eigenval.tendsto_cofinite_zero.comp e.symm.injective.tendsto_cofinite
    refine squeeze_zero (fun β ↦ div_nonneg (M.eigenval_nonneg _)
        (add_nonneg htau.le (M.eigenval_nonneg _)))
      (fun β ↦ div_le_div_of_nonneg_left (M.eigenval_nonneg _) htau
        (le_add_of_nonneg_right (M.eigenval_nonneg _)))
      (by simpa only [zero_div] using he_lim.div_const tau)
  have h_B_sum : Summable (fun r ↦ |mixedDiff h r| * B r) := by
    rw [show (fun r ↦ |mixedDiff h r| * B r) = fun r ↦ (6 : ℝ) ^ m * (|mixedDiff h r| * L r) from
      funext fun r ↦ by dsimp [B]; ring]
    exact hSum.mul_left ((6 : ℝ) ^ m)
  refine lebesgueConst_le_of_l1Norm_le M htau fun x ↦ ?_
  let D := uniformCubeMeasure m
  let φProd (α : Fin m → ℕ) (y : unitCube m) : ℝ :=
    M.eigenfun (e.symm α) x * M.eigenfun (e.symm α) y
  have hmem1 (α : Fin m → ℕ) : MemLp (φProd α) 1 D :=
    ((memLp_mercerEigenfun M (e.symm α)).const_mul (M.eigenfun (e.symm α) x)).mono_exponent
      one_le_two
  let b (α : Fin m → ℕ) : Lp ℝ 1 D := (hmem1 α).toLp (φProd α)
  have hb_ae (α : Fin m → ℕ) : (⇑(b α) : unitCube m → ℝ) =ᵐ[D] φProd α := (hmem1 α).coeFn_toLp
  have hbox_ae (r : Fin m → ℕ) : (⇑(boxPartialSum b r) : unitCube m → ℝ) =ᵐ[D]
      fun y ↦ ∏ j : Fin m, ∑ k ∈ Finset.range (r j + 1),
        realFourierBasis1D k (coordProj m x j) * realFourierBasis1D k (coordProj m y j) := by
    rw [boxPartialSum_apply]
    filter_upwards [Lp.coeFn_fun_finsetSum (boxFinset r) b,
      (eventually_all_finset (boxFinset r)).mpr fun α _ ↦ hb_ae α] with y hy hα
    rw [hy]
    have hprod_term (α : Fin m → ℕ) : φProd α y = ∏ j : Fin m,
        (realFourierBasis1D (α j) (coordProj m x j) *
          realFourierBasis1D (α j) (coordProj m y j)) := by
      dsimp only [φProd]; rw [hφ, hφ, e.apply_symm_apply, Finset.prod_mul_distrib]
    calc ∑ α ∈ boxFinset r, (b α : unitCube m → ℝ) y
      _ = ∑ α ∈ boxFinset r, φProd α y := Finset.sum_congr rfl fun α hα' ↦ hα α hα'
      _ = ∑ α ∈ boxFinset r, ∏ j : Fin m, (realFourierBasis1D (α j) (coordProj m x j) *
            realFourierBasis1D (α j) (coordProj m y j)) :=
          Finset.sum_congr rfl fun α _ ↦ hprod_term α
      _ = ∏ j : Fin m, ∑ k ∈ Finset.range (r j + 1),
            (realFourierBasis1D k (coordProj m x j) * realFourierBasis1D k (coordProj m y j)) :=
          boxPartialSum_product
            (fun j k ↦ realFourierBasis1D k (coordProj m x j) *
              realFourierBasis1D k (coordProj m y j)) r
  have hB_le (r : Fin m → ℕ) : ‖boxPartialSum b r‖ ≤ B r := by
    rw [MeasureTheory.L1.norm_eq_integral_norm,
      integral_congr_ae ((hbox_ae r).mono fun y hy ↦ by rw [hy, Real.norm_eq_abs])]
    have hmp := measurePreserving_unitCubePiHomeomorph m
    have hint_eq : (∫ y : unitCube m, |∏ j : Fin m, ∑ k ∈ Finset.range (r j + 1),
          realFourierBasis1D k (coordProj m x j) * realFourierBasis1D k (coordProj m y j)| ∂D) =
        ∫ z : Fin m → unitCube 1, ∏ j : Fin m, |∑ k ∈ Finset.range (r j + 1),
          realFourierBasis1D k (coordProj m x j) * realFourierBasis1D k (z j)|
          ∂(Measure.pi fun _ : Fin m ↦ witnessMeasure) := by
      dsimp only [D]
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable]
      · refine integral_congr_ae (.of_forall fun z ↦ ?_); simp [Finset.abs_prod]
      · exact ((continuous_finsetProd Finset.univ fun j _ ↦
          continuous_finsetSum _ fun k _ ↦ continuous_const.mul
            ((continuous_realFourierBasis1D k).comp
              (continuous_coordProj m j))).abs).aestronglyMeasurable
    rw [hint_eq, MeasureTheory.integral_fin_nat_prod_eq_prod (f := fun j u ↦
      |∑ k ∈ Finset.range (r j + 1), realFourierBasis1D k (coordProj m x j) *
        realFourierBasis1D k u|)]
    calc ∏ j : Fin m, ∫ u : unitCube 1, |∑ k ∈ Finset.range (r j + 1),
            realFourierBasis1D k (coordProj m x j) * realFourierBasis1D k u| ∂witnessMeasure
      _ ≤ ∏ j : Fin m, (6 * Real.log (Real.exp 1 + (r j + 1 : ℝ))) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
            (fun j _ ↦ integral_abs_sum_realFourierBasis1D_le (r j) (coordProj m x j))
      _ = B r := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have habel_norm := (multi_abel_l1 h b h_lim h_sum_diff B hB_mono hB_le h_B_sum).norm
  let c (i : ℕ) : ℝ := M.eigenval i * M.eigenfun i x / (tau + M.eigenval i)
  let U₂ (N : Fin m → ℕ) : Lp ℝ 2 D :=
    ∑ α ∈ boxFinset N, c (e.symm α) • mercerEigenfunLp M (e.symm α)
  have hU₂_t : Tendsto U₂ atTop (𝓝 (popKRRKernelLp M tau x)) :=
    (e.symm.hasSum_iff.mpr (hasSum_popKRRKernelLp M htau x)).comp tendsto_boxFinset_atTop
  have hU₂_l1 : Tendsto (fun N : Fin m → ℕ ↦ ∫ y, |U₂ N y| ∂D) atTop
      (𝓝 (∫ y, |popKRRKernelLp M tau x y| ∂D)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun N ↦ ?_) (tendsto_iff_norm_sub_tendsto_zero.mp hU₂_t))
    have h1 := ((Lp.memLp (U₂ N)).integrable one_le_two).abs
    have h2 := ((Lp.memLp (popKRRKernelLp M tau x)).integrable one_le_two).abs
    rw [Real.norm_eq_abs, ← integral_sub h1 h2]
    refine (abs_integral_le_integral_abs.trans (integral_mono_ae
      (by simpa [Real.norm_eq_abs] using (h1.sub h2).abs)
      ((Lp.memLp (U₂ N - popKRRKernelLp M tau x)).integrable one_le_two).abs ?_)).trans
      (integral_abs_le_l2Norm _)
    filter_upwards [Lp.coeFn_sub (U₂ N) (popKRRKernelLp M tau x)] with y hy
    rw [hy, Pi.sub_apply]; exact abs_abs_sub_abs_le_abs_sub _ _
  have h_norm_eq (N : Fin m → ℕ) : ‖∑ α ∈ boxFinset N, h α • b α‖ = ∫ y, |U₂ N y| ∂D := by
    rw [MeasureTheory.L1.norm_eq_integral_norm]
    have hae_l1 : (⇑(∑ α ∈ boxFinset N, h α • b α) : unitCube m → ℝ) =ᵐ[D]
        fun y ↦ ∑ α ∈ boxFinset N, h α * φProd α y := by
      have hae_smul (α : Fin m → ℕ) : (⇑(h α • b α) : unitCube m → ℝ) =ᵐ[D]
          fun y ↦ h α * φProd α y := by
        filter_upwards [Lp.coeFn_smul (h α) (b α), hb_ae α] with y hsm hby
        rw [hsm, Pi.smul_apply, hby, smul_eq_mul]
      filter_upwards [Lp.coeFn_fun_finsetSum (boxFinset N) (fun α ↦ h α • b α),
        (eventually_all_finset (boxFinset N)).mpr fun α _ ↦ hae_smul α] with y hy hα
      rw [hy]; exact Finset.sum_congr rfl hα
    have hae_l2 : (⇑(U₂ N) : unitCube m → ℝ) =ᵐ[D]
        fun y ↦ ∑ α ∈ boxFinset N, h α * φProd α y := by
      have hae_smul (α : Fin m → ℕ) : (⇑(c (e.symm α) • mercerEigenfunLp M (e.symm α)) :
          unitCube m → ℝ) =ᵐ[D] fun y ↦ h α * φProd α y := by
        filter_upwards [Lp.coeFn_smul (c (e.symm α)) (mercerEigenfunLp M (e.symm α)),
          coeFn_mercerEigenfunLp M (e.symm α)] with y hsm hjy
        rw [hsm, Pi.smul_apply, hjy, smul_eq_mul]; dsimp only [c, h, φProd]; ring
      filter_upwards [Lp.coeFn_fun_finsetSum (boxFinset N)
          (fun α ↦ c (e.symm α) • mercerEigenfunLp M (e.symm α)),
        (eventually_all_finset (boxFinset N)).mpr fun α _ ↦ hae_smul α] with y hy hα
      rw [hy]; exact Finset.sum_congr rfl hα
    refine integral_congr_ae ?_
    filter_upwards [hae_l1, hae_l2] with y hy1 hy2
    rw [hy1, hy2, Real.norm_eq_abs]
  have hlim_eq := tendsto_nhds_unique (habel_norm.congr h_norm_eq) hU₂_l1
  rw [← hlim_eq, norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hsum_lp : Summable (fun r : Fin m → ℕ ↦ ‖mixedDiff h r • boxPartialSum b r‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun r ↦ by
      rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hB_le r) (abs_nonneg _))
      h_B_sum
  calc ‖∑' r : Fin m → ℕ, mixedDiff h r • boxPartialSum b r‖
    _ ≤ ∑' r : Fin m → ℕ, ‖mixedDiff h r • boxPartialSum b r‖ := norm_tsum_le_tsum_norm hsum_lp
    _ ≤ ∑' r : Fin m → ℕ, |mixedDiff h r| * B r := hsum_lp.tsum_le_tsum
        (fun r ↦ by rw [norm_smul, Real.norm_eq_abs]
                    exact mul_le_mul_of_nonneg_left (hB_le r) (abs_nonneg _)) h_B_sum
    _ = (6 : ℝ) ^ m * ∑' α : Fin m → ℕ, |mixedDiff h α| * L α := by
        rw [show (fun r ↦ |mixedDiff h r| * B r) = fun r ↦ (6 : ℝ) ^ m * (|mixedDiff h r| * L r)
          from funext fun r ↦ by dsimp [B]; ring, tsum_mul_left]

/-- Specialization of `lebesgueConst_productMercer_le` to `productMercer hm M₀` when
`M₀.eigenfun = realFourierBasis1D`. -/
theorem lebesgueConst_productMercer_realFourier_le {m : ℕ} (hm : 1 ≤ m)
    {k₀ : unitCube 1 → unitCube 1 → ℝ} (M₀ : MercerDecomposition k₀ witnessMeasure)
    (hφ₀ : M₀.eigenfun = realFourierBasis1D) {tau : ℝ} (htau : 0 < tau)
    (hSum : Summable (fun α : Fin m → ℕ ↦
      |mixedDiff (fun β ↦ (∏ j : Fin m, M₀.eigenval (β j)) /
        (tau + ∏ j : Fin m, M₀.eigenval (β j))) α| *
      ∏ j : Fin m, Real.log (Real.exp 1 + (α j + 1 : ℝ)))) :
    lebesgueConst (productMercer hm M₀) tau ≤ (6 : ℝ) ^ m * ∑' α : Fin m → ℕ,
      |mixedDiff (fun β ↦ (∏ j : Fin m, M₀.eigenval (β j)) /
        (tau + ∏ j : Fin m, M₀.eigenval (β j))) α| *
      ∏ j : Fin m, Real.log (Real.exp 1 + (α j + 1 : ℝ)) := by
  have hev (β : Fin m → ℕ) :
      (productMercer hm M₀).eigenval ((productMercerIndexEquiv hm).symm β) =
        ∏ j : Fin m, M₀.eigenval (β j) := by
    simp [productMercer_eigenval]
  have h1 := lebesgueConst_productMercer_le (productMercerIndexEquiv hm) (productMercer hm M₀)
    (fun i x ↦ by simp [productMercer_eigenfun, hφ₀]) htau
  simpa only [hev] using h1 (by simpa only [hev] using hSum)

end MultivariateLebesgueBound

end Papers.arxiv_2605_05967

end
