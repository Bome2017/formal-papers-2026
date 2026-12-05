module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Ranjan Bhowal, Debashis Paul, Gopal K
   Basak, Samarjit Das, "Estimation of multiple precision matrices under shared support with
   heterogeneous edge strengths", arXiv:2607.23577 (v1), https://arxiv.org/abs/2607.23577v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_23577/README.md.
-/

public import Papers.arxiv_2607_23577.Carriers
public import Papers.arxiv_2607_23577.BiConvexity
public import Papers.arxiv_2607_23577.TailBounds
public import Papers.arxiv_2607_23577.StrictConvexity
public import Papers.arxiv_2607_23577.NeumannGlasso
public import Papers.arxiv_2607_23577.LocalMinimizer
public import Papers.arxiv_2607_23577.PrimalDualWitness
public import Papers.arxiv_2607_23577.MainResult
public import Papers.arxiv_2607_23577.Theorem3AndCorollary
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Distributions.Uniform

import PaperLib.Analysis.Matrix.Perturbation
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.Normed
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Joint Non-Vacuity Witness for Mglasso (`arXiv:2607.23577v1`)

Concrete joint non-vacuity witness on two `3 × 3` positive-definite block precision matrices
`witnessOmega0`, shared support `witnessEdgeSet`, and discrete independent sub-Gaussian product
space `witnessProb` simultaneously inhabiting `theorem_2`, `theorem_2_repaired_rpow`,
`theorem_2_of_boundedHeterogeneity`, `theorem_3_glasso_init`, `corollary_1_1`,
`corollary_1_1_uniform_n`, and `mglasso_hadamard_reconstruction_and_factored_isMinOn`,
proved under standard Lean axioms.

## Main declarations

- `witnessBlock3`, `witnessEdgeSet`, `witnessOmega0`, `witnessSampleX`, `witnessProb`,
  `joint_nonvacuity_theorem_2_and_corollary_1_1`.

## Source correspondence (`main2.tex`)

Joint non-vacuity of Assumptions 3, 5, 6 and Theorems 2–3 / Corollary 1.1 (`main2.tex:285-437`).
-/

public section

noncomputable section

namespace Papers.arxiv_2607_23577

open Filter MeasureTheory Topology
open scoped BigOperators Matrix

/-! ### 5. Joint Non-Vacuity Witness -/

section JointNonVacuity

/-- Symmetric `3 × 3` block-diagonal matrix `[[d, a, 0], [a, d, 0], [0, 0, d]]`. -/
def witnessBlock3 (d a : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![d, a, 0; a, d, 0; 0, 0, d]

lemma witnessBlock3_def (d a : ℝ) : witnessBlock3 d a = !![d, a, 0; a, d, 0; 0, 0, d] := by rfl

/-- Shared 5-element edge set `E = {(0,0), (0,1), (1,0), (1,1), (2,2)}` on `Fin 3`. -/
def witnessEdgeSet : Finset (Fin 3 × Fin 3) := {(0, 0), (0, 1), (1, 0), (1, 1), (2, 2)}

lemma witnessEdgeSet_def : witnessEdgeSet = {(0, 0), (0, 1), (1, 0), (1, 1), (2, 2)} := by rfl

/-- Two-population precision matrices `Ω₀ l = block3 100 a_l` (`a₀ = 50 + 1/1000`,
`a₁ = 50 - 1/1000`). -/
def witnessOmega0 (l : Fin 2) : Matrix (Fin 3) (Fin 3) ℝ :=
  witnessBlock3 100 (if l = 0 then 50 + 1 / 1000 else 50 - 1 / 1000)

lemma witnessOmega0_def (l : Fin 2) :
    witnessOmega0 l = witnessBlock3 100 (if l = 0 then 50 + 1 / 1000 else 50 - 1 / 1000) := by
  rfl

private def witnessRad1 (x : Fin 4) : ℝ := if x.val < 2 then 1 else -1
private def witnessRad2 (x : Fin 4) : ℝ := if x.val % 2 = 0 then 1 else -1
private def witnessRad3 (w : Bool) : ℝ := if w then 1 else -1

/-- Discrete sample vector `X l k ω : Fin 3 → ℝ` matching covariance `(witnessOmega0 l)⁻¹`. -/
def witnessSampleX (l : Fin 2) (k : Fin (10 ^ 20))
    (ω : Fin (10 ^ 20) → (Fin 4 × Bool) × (Fin 4 × Bool)) : Fin 3 → ℝ :=
  let u := if l = 0 then (ω k).1 else (ω k).2
  let b := (witnessOmega0 l)⁻¹ 0 0; let c := (witnessOmega0 l)⁻¹ 0 1
  let r₁ : ℝ := if u.1.val < 2 then 1 else -1
  let r₂ : ℝ := if u.1.val % 2 = 0 then 1 else -1
  let r₃ : ℝ := if u.2 then 1 else -1
  ![(Real.sqrt (b + c) * r₁ + Real.sqrt (b - c) * r₂) / Real.sqrt 2,
    (Real.sqrt (b + c) * r₁ - Real.sqrt (b - c) * r₂) / Real.sqrt 2, r₃ / 10]

lemma witnessSampleX_def (l : Fin 2) (k : Fin (10 ^ 20))
    (ω : Fin (10 ^ 20) → (Fin 4 × Bool) × (Fin 4 × Bool)) :
    witnessSampleX l k ω =
      let u := if l = 0 then (ω k).1 else (ω k).2
      let b := (witnessOmega0 l)⁻¹ 0 0; let c := (witnessOmega0 l)⁻¹ 0 1
      let r₁ : ℝ := if u.1.val < 2 then 1 else -1
      let r₂ : ℝ := if u.1.val % 2 = 0 then 1 else -1
      let r₃ : ℝ := if u.2 then 1 else -1
      ![(Real.sqrt (b + c) * r₁ + Real.sqrt (b - c) * r₂) / Real.sqrt 2,
        (Real.sqrt (b + c) * r₁ - Real.sqrt (b - c) * r₂) / Real.sqrt 2, r₃ / 10] := by rfl

/-- Product uniform probability measure on `Fin (10 ^ 20) → (Fin 4 × Bool) × (Fin 4 × Bool)`. -/
def witnessProb : Measure (Fin (10 ^ 20) → (Fin 4 × Bool) × (Fin 4 × Bool)) :=
  Measure.pi fun _ ↦ Measure.uniformOfFinset Finset.univ

lemma witnessProb_def :
    witnessProb = Measure.pi fun _ : Fin (10 ^ 20) ↦
      Measure.uniformOfFinset (Finset.univ : Finset ((Fin 4 × Bool) × (Fin 4 × Bool))) := by rfl

private lemma witnessOmega0_isHermitian (l : Fin 2) : (witnessOmega0 l).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]; ext i j
  fin_cases l <;> fin_cases i <;> fin_cases j <;> simp [witnessOmega0_def, witnessBlock3_def]

private lemma witness_eig_bounds (l : Fin 2) (k : Fin 3) :
    49 ≤ (witnessOmega0_isHermitian l).eigenvalues k ∧
      (witnessOmega0_isHermitian l).eigenvalues k ≤ 151 := by
  let hA := witnessOmega0_isHermitian l
  have hne : (hA.eigenvectorBasis k).ofLp ≠ 0 := fun h0 ↦ by
    have hn := hA.eigenvectorBasis.norm_eq_one k
    rw [show hA.eigenvectorBasis k = 0 from WithLp.ofLp_injective 2 h0, norm_zero] at hn
    exact zero_ne_one hn
  obtain ⟨i, hi⟩ :=
    Matrix.exists_mem_gershgorinRowDisk_of_mulVec_eq_smul (hA.mulVec_eigenvectorBasis k) hne
  rw [Matrix.mem_gershgorinRowDisk_iff, Matrix.offDiagRowSum_def, Real.norm_eq_abs] at hi
  have hdiag : witnessOmega0 l i i = 100 := by
    fin_cases l <;> fin_cases i <;> simp [witnessOmega0_def, witnessBlock3_def]
  have hsum : (∑ j ∈ Finset.univ.erase i, ‖witnessOmega0 l i j‖) + 100 =
      ∑ j : Fin 3, |witnessOmega0 l i j| := by
    have h := Finset.add_sum_erase Finset.univ (fun j ↦ |witnessOmega0 l i j|) (Finset.mem_univ i)
    simpa only [Real.norm_eq_abs, hdiag, abs_of_pos (by norm_num : (0 : ℝ) < 100),
      add_comm] using h
  have hrow : ∑ j : Fin 3, |witnessOmega0 l i j| ≤ 151 := by
    fin_cases l <;> fin_cases i <;>
      simp [Fin.sum_univ_three, witnessOmega0_def, witnessBlock3_def] <;> norm_num
  rw [hdiag] at hi
  have habs := abs_le.mp (by linarith : |hA.eigenvalues k - 100| ≤ 51)
  exact ⟨by linarith, by linarith⟩

private lemma witness_hasEigenvalueBounds : HasEigenvalueBounds witnessOmega0 (1 / 200) := by
  rw [hasEigenvalueBounds_iff]
  refine ⟨by norm_num, fun l ↦ ⟨witnessOmega0_isHermitian l, ?_, ?_⟩⟩
  · obtain ⟨k, hk⟩ := (witnessOmega0_isHermitian l).isLeast_range_eigenvalues_minEigenvalue.1
    rw [← hk]; linarith [(witness_eig_bounds l k).1]
  · obtain ⟨k, hk⟩ := (witnessOmega0_isHermitian l).isGreatest_range_eigenvalues_maxEigenvalue.1
    rw [← hk]; linarith [(witness_eig_bounds l k).2]

private lemma witnessOmega0_inv_eq (l : Fin 2) :
    let a : ℝ := if l = 0 then 50 + 1 / 1000 else 50 - 1 / 1000
    let det2 := 10000 - a ^ 2
    (witnessOmega0 l)⁻¹ =
      !![100 / det2, -a / det2, 0; -a / det2, 100 / det2, 0; 0, 0, 1 / 100] := by
  intro a det2
  have hdet2 : det2 ≠ 0 := by fin_cases l <;> dsimp only [det2, a] <;> norm_num
  refine Matrix.inv_eq_right_inv ?_; ext i j
  fin_cases l <;> fin_cases i <;> fin_cases j <;>
    simp [witnessOmega0_def, witnessBlock3_def, Matrix.mul_apply, Fin.sum_univ_three,
      det2, a] <;> field_simp [hdet2] <;> norm_num

private lemma mem_witnessEdgeSet_iff (i j : Fin 3) :
    (i, j) ∈ witnessEdgeSet ↔ (i = 2 ↔ j = 2) := by
  fin_cases i <;> fin_cases j <;> simp [witnessEdgeSet_def]

private lemma witnessOmega0_eq_zero (l : Fin 2) {i j : Fin 3} (h : (i, j) ∉ witnessEdgeSet) :
    witnessOmega0 l i j = 0 := by
  fin_cases i <;> fin_cases j <;>
    simp_all [witnessEdgeSet_def, witnessOmega0_def, witnessBlock3_def]

private lemma witnessOmega0_inv_eq_zero (l : Fin 2) {i j : Fin 3} (h : (i, j) ∉ witnessEdgeSet) :
    (witnessOmega0 l)⁻¹ i j = 0 := by
  rw [witnessOmega0_inv_eq l]; fin_cases i <;> fin_cases j <;> simp_all [witnessEdgeSet_def]

private lemma witness_notMem_pair_or {p q : Fin 3 × Fin 3} (hp : p ∉ witnessEdgeSet)
    (hq : q ∈ witnessEdgeSet) : (p.1, q.1) ∉ witnessEdgeSet ∨ (p.2, q.2) ∉ witnessEdgeSet := by
  rw [mem_witnessEdgeSet_iff] at hp hq
  rw [mem_witnessEdgeSet_iff, mem_witnessEdgeSet_iff]; tauto

private lemma witness_irrepresentable :
    IsIrrepresentable (fun l ↦ (witnessOmega0 l)⁻¹) witnessEdgeSet 1 := by
  rw [isIrrepresentable_iff]; refine ⟨by norm_num, le_rfl, fun l ↦ ?_⟩
  have hzero : edgeHessianBlock (witnessOmega0 l)⁻¹ witnessEdgeSetᶜ witnessEdgeSet = 0 := by
    ext ⟨p, hp⟩ ⟨q, hq⟩; rw [edgeHessianBlock_apply, Matrix.zero_apply]
    rcases witness_notMem_pair_or (Finset.mem_compl.mp hp) hq with h1 | h2
    · rw [witnessOmega0_inv_eq_zero l h1, zero_mul]
    · rw [witnessOmega0_inv_eq_zero l h2, mul_zero]
  rw [hzero, Matrix.zero_mul, lInfOpNorm_zero]; norm_num

private lemma witness_kappaSigma_bounds (l : Fin 2) :
    1 / 51 ≤ kappaSigma (witnessOmega0 l)⁻¹ ∧ kappaSigma (witnessOmega0 l)⁻¹ ≤ 1 / 49 := by
  rw [kappaSigma_def, witnessOmega0_inv_eq l]
  set a : ℝ := if l = 0 then 50 + 1 / 1000 else 50 - 1 / 1000
  set det2 := 10000 - a ^ 2
  have ha_ge : 49 ≤ a := by fin_cases l <;> dsimp only [a] <;> norm_num
  have ha_le : a ≤ 51 := by fin_cases l <;> dsimp only [a] <;> norm_num
  have hdet_gt : 0 < det2 := by fin_cases l <;> dsimp only [det2, a] <;> norm_num
  have hrow0 : ∑ j : Fin 3, |(!![100 / det2, -a / det2, 0;
      -a / det2, 100 / det2, 0; 0, 0, 1 / 100] : Matrix (Fin 3) (Fin 3) ℝ) 0 j| =
      1 / (100 - a) := by
    simp [Fin.sum_univ_three, abs_div, abs_neg, abs_of_pos hdet_gt,
      abs_of_pos (by linarith : 0 < a)]
    dsimp only [det2] at hdet_gt ⊢
    field_simp [hdet_gt.ne', show (100 - a : ℝ) ≠ 0 by linarith]; ring
  have hrow1 : ∑ j : Fin 3, |(!![100 / det2, -a / det2, 0;
      -a / det2, 100 / det2, 0; 0, 0, 1 / 100] : Matrix (Fin 3) (Fin 3) ℝ) 1 j| =
      1 / (100 - a) := by
    simp [Fin.sum_univ_three, abs_div, abs_neg, abs_of_pos hdet_gt,
      abs_of_pos (by linarith : 0 < a)]
    dsimp only [det2] at hdet_gt ⊢
    field_simp [hdet_gt.ne', show (100 - a : ℝ) ≠ 0 by linarith]; ring
  have hrow0_lb : 1 / 51 ≤ 1 / (100 - a) := one_div_le_one_div_of_le (by linarith) (by linarith)
  have hrow0_ub : 1 / (100 - a) ≤ 1 / 49 := one_div_le_one_div_of_le (by linarith) (by linarith)
  refine ⟨hrow0_lb.trans (hrow0.symm.trans_le (((lInfOpNorm_le_iff _).mp le_rfl).2 0)),
    (lInfOpNorm_le_iff _).mpr ⟨by norm_num, fun i ↦ ?_⟩⟩
  fin_cases i
  · exact hrow0.trans_le hrow0_ub
  · exact hrow1.trans_le hrow0_ub
  · simp [Fin.sum_univ_three]; norm_num

private lemma witnessEdgeSet_symm : IsSymmSupport witnessEdgeSet := fun i j ↦ by
  rw [mem_witnessEdgeSet_iff, mem_witnessEdgeSet_iff]; exact iff_comm

private lemma witnessOmega0_hasCommonSupport : HasCommonSupport witnessOmega0 witnessEdgeSet :=
  fun l i j ↦ by
    fin_cases l <;> fin_cases i <;> fin_cases j <;>
      simp [witnessEdgeSet_def, witnessOmega0_def, witnessBlock3_def] <;> norm_num

private lemma witness_maxRowCard : maxRowCard witnessEdgeSet = 2 := by rw [maxRowCard_def]; decide

private lemma witness_kappaEta_inv_eq (l : Fin 2) :
    (edgeHessianBlock (witnessOmega0 l)⁻¹ witnessEdgeSet witnessEdgeSet)⁻¹ =
      edgeHessianBlock (witnessOmega0 l) witnessEdgeSet witnessEdgeSet := by
  have hunit : (witnessOmega0 l)⁻¹ * witnessOmega0 l = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
      (arePosDef_of_hasEigenvalueBounds witness_hasEigenvalueBounds l).isUnit)
  refine Matrix.inv_eq_right_inv ?_; ext ⟨p, hp⟩ ⟨q, hq⟩; rw [Matrix.mul_apply, Matrix.one_apply]
  have hsum : (∑ r : witnessEdgeSet,
      edgeHessianBlock (witnessOmega0 l)⁻¹ witnessEdgeSet witnessEdgeSet ⟨p, hp⟩ r *
      edgeHessianBlock (witnessOmega0 l) witnessEdgeSet witnessEdgeSet r ⟨q, hq⟩) =
      ∑ r : Fin 3 × Fin 3, ((witnessOmega0 l)⁻¹ p.1 r.1 * witnessOmega0 l r.1 q.1) *
        ((witnessOmega0 l)⁻¹ p.2 r.2 * witnessOmega0 l r.2 q.2) := by
    simp only [edgeHessianBlock_apply]
    rw [Finset.sum_coe_sort witnessEdgeSet (fun r ↦
      ((witnessOmega0 l)⁻¹ p.1 r.1 * (witnessOmega0 l)⁻¹ p.2 r.2) *
        (witnessOmega0 l r.1 q.1 * witnessOmega0 l r.2 q.2))]
    calc (∑ r ∈ witnessEdgeSet, ((witnessOmega0 l)⁻¹ p.1 r.1 * (witnessOmega0 l)⁻¹ p.2 r.2) *
          (witnessOmega0 l r.1 q.1 * witnessOmega0 l r.2 q.2))
        = ∑ r ∈ witnessEdgeSet, ((witnessOmega0 l)⁻¹ p.1 r.1 * witnessOmega0 l r.1 q.1) *
            ((witnessOmega0 l)⁻¹ p.2 r.2 * witnessOmega0 l r.2 q.2) :=
          Finset.sum_congr rfl fun r _ ↦ by ring
      _ = ∑ r : Fin 3 × Fin 3, ((witnessOmega0 l)⁻¹ p.1 r.1 * witnessOmega0 l r.1 q.1) *
            ((witnessOmega0 l)⁻¹ p.2 r.2 * witnessOmega0 l r.2 q.2) := by
          refine Finset.sum_subset (Finset.subset_univ witnessEdgeSet) fun r _ hr ↦ ?_
          rcases witness_notMem_pair_or hr hq with h1 | h2
          · rw [witnessOmega0_eq_zero l h1, mul_zero, zero_mul]
          · rw [witnessOmega0_eq_zero l h2, mul_zero, mul_zero]
  rw [hsum, Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Matrix.mul_apply, hunit, Matrix.one_apply]
  by_cases hpq : (⟨p, hp⟩ : witnessEdgeSet) = ⟨q, hq⟩
  · have hpq' : p = q := congrArg Subtype.val hpq
    simp [hpq']
  · have hneq : p.1 ≠ q.1 ∨ p.2 ≠ q.2 := by
      by_contra! h; exact hpq (Subtype.ext (Prod.ext h.1 h.2))
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpq]
    rcases hneq with h1 | h2
    · simp [h1]
    · simp [h2]

private lemma witness_kappaEta_bounds (l : Fin 2) :
    10000 ≤ kappaEta (witnessOmega0 l)⁻¹ witnessEdgeSet ∧
      kappaEta (witnessOmega0 l)⁻¹ witnessEdgeSet ≤ 22801 := by
  rw [kappaEta_def, witness_kappaEta_inv_eq l]
  have h22 : ((2 : Fin 3), (2 : Fin 3)) ∈ witnessEdgeSet := by simp [witnessEdgeSet_def]
  have hdiag : (10000 : ℝ) = |edgeHessianBlock (witnessOmega0 l) witnessEdgeSet witnessEdgeSet
      ⟨(2, 2), h22⟩ ⟨(2, 2), h22⟩| := by
    fin_cases l <;>
      simp [edgeHessianBlock_apply, witnessOmega0_def, witnessBlock3_def] <;> norm_num
  have hlb : 10000 ≤ ∑ q : witnessEdgeSet,
      |edgeHessianBlock (witnessOmega0 l) witnessEdgeSet witnessEdgeSet ⟨(2, 2), h22⟩ q| := by
    rw [hdiag]
    exact Finset.single_le_sum (f := fun q : witnessEdgeSet ↦ |edgeHessianBlock
      (witnessOmega0 l) witnessEdgeSet witnessEdgeSet ⟨(2, 2), h22⟩ q|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (⟨(2, 2), h22⟩ : witnessEdgeSet))
  refine ⟨hlb.trans (((lInfOpNorm_le_iff _).mp le_rfl).2 (⟨(2, 2), h22⟩ : witnessEdgeSet)),
    (lInfOpNorm_le_iff _).mpr ⟨by norm_num, fun ⟨p, _⟩ ↦ ?_⟩⟩
  have hrow_le : ∀ r : Fin 3, ∑ q : Fin 3, |witnessOmega0 l r q| ≤ 151 := fun r ↦ by
    fin_cases l <;> fin_cases r <;>
      simp [Fin.sum_univ_three, witnessOmega0_def, witnessBlock3_def] <;> norm_num
  calc ∑ q : witnessEdgeSet,
        |edgeHessianBlock (witnessOmega0 l) witnessEdgeSet witnessEdgeSet ⟨p, ‹_›⟩ q|
      = ∑ q ∈ witnessEdgeSet, |witnessOmega0 l p.1 q.1| * |witnessOmega0 l p.2 q.2| := by
        simp only [edgeHessianBlock_apply]
        rw [Finset.sum_coe_sort witnessEdgeSet
          (fun q ↦ |witnessOmega0 l p.1 q.1 * witnessOmega0 l p.2 q.2|)]
        exact Finset.sum_congr rfl fun q _ ↦ abs_mul _ _
    _ ≤ ∑ q : Fin 3 × Fin 3, |witnessOmega0 l p.1 q.1| * |witnessOmega0 l p.2 q.2| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ by positivity
    _ = (∑ q₁ : Fin 3, |witnessOmega0 l p.1 q₁|) * (∑ q₂ : Fin 3, |witnessOmega0 l p.2 q₂|) := by
        rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ 151 * 151 := mul_le_mul (hrow_le p.1) (hrow_le p.2)
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by norm_num)
    _ = 22801 := by norm_num

private lemma witness_constC1_bounds :
    1 ≤ constC1 (fun l ↦ (witnessOmega0 l)⁻¹) witnessEdgeSet ∧
      constC1 (fun l ↦ (witnessOmega0 l)⁻¹) witnessEdgeSet ≤ 17 := by
  refine ⟨?_, ?_⟩
  · rw [constC1_def, Finset.le_inf'_iff]; intro l _
    have hks_ub := (witness_kappaSigma_bounds l).2
    have hke_ub := (witness_kappaEta_bounds l).2
    have hks_nn := kappaSigma_nonneg (witnessOmega0 l)⁻¹
    have hke_nn := kappaEta_nonneg (witnessOmega0 l)⁻¹ witnessEdgeSet
    have hinv_pd := (arePosDef_of_hasEigenvalueBounds witness_hasEigenvalueBounds l).inv
    have hks_pos := kappaSigma_pos hinv_pd
    have hke_pos := kappaEta_pos hinv_pd (E := witnessEdgeSet)
      ⟨(0, 0), by simp [witnessEdgeSet_def]⟩
    refine le_min (by rw [le_div_iff₀ (by positivity)]; linarith)
      (by rw [le_div_iff₀ (by positivity)]
          have hpow := pow_le_pow_left₀ hks_nn hks_ub 3
          have h3 : 3 * (kappaSigma (witnessOmega0 l)⁻¹) ^ 3 ≤ 3 * (1 / 49 : ℝ) ^ 3 :=
            mul_le_mul_of_nonneg_left hpow (by norm_num)
          have hprod : 3 * (kappaSigma (witnessOmega0 l)⁻¹) ^ 3 *
              kappaEta (witnessOmega0 l)⁻¹ witnessEdgeSet ≤ 1 := by
            calc 3 * (kappaSigma (witnessOmega0 l)⁻¹) ^ 3 *
                  kappaEta (witnessOmega0 l)⁻¹ witnessEdgeSet
                ≤ 3 * (1 / 49 : ℝ) ^ 3 * 22801 := mul_le_mul h3 hke_ub hke_nn (by norm_num)
              _ ≤ 1 := by norm_num
          linarith)
  · refine (constC1_le (fun l ↦ (witnessOmega0 l)⁻¹) witnessEdgeSet 0).trans
      ((min_le_left _ _).trans ?_)
    have hks_lb := (witness_kappaSigma_bounds 0).1
    rw [div_le_iff₀ (mul_pos (by norm_num) (by linarith))]; linarith

private lemma witness_hasMinSignalStrength :
    HasMinSignalStrength witnessOmega0 witnessEdgeSet := by
  rw [hasMinSignalStrength_iff]
  refine ⟨by rw [witness_maxRowCard]; norm_num, fun p hp ↦ ?_⟩
  obtain ⟨hC₁_lb, hC₁_ub⟩ := witness_constC1_bounds
  have hε_lt : constC1 (fun l ↦ (witnessOmega0 l)⁻¹) witnessEdgeSet /
      (maxRowCard witnessEdgeSet : ℝ) < 16 := by rw [witness_maxRowCard]; linarith
  have hpow : (constC1 (fun l ↦ (witnessOmega0 l)⁻¹) witnessEdgeSet /
      (maxRowCard witnessEdgeSet : ℝ)) ^ ((1 : ℝ) / 4) < 2 := by
    have h16 : (16 : ℝ) ^ ((1 : ℝ) / 4) = 2 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    exact (Real.rpow_lt_rpow (by positivity) hε_lt (by norm_num)).trans_eq h16
  have hmean50 : 50 ≤ |meanMat witnessOmega0 p.1 p.2| := by
    rw [witnessEdgeSet_def] at hp; rcases p with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      simp_all [meanMat_apply, Fin.sum_univ_two, witnessOmega0_def, witnessBlock3_def] <;>
      norm_num
  linarith

private lemma isProbabilityMeasure_witnessAtom :
    IsProbabilityMeasure
      (Measure.uniformOfFinset (Finset.univ : Finset ((Fin 4 × Bool) × (Fin 4 × Bool)))) :=
  ⟨by rw [Measure.uniformOfFinset_apply]; simp [ENNReal.div_self]⟩

private lemma isProbabilityMeasure_witnessProb : IsProbabilityMeasure witnessProb := by
  have := isProbabilityMeasure_witnessAtom; rw [witnessProb_def]; infer_instance

private def witnessAtomVec (l : Fin 2) (u : Fin 4 × Bool) : Fin 3 → ℝ :=
  let b := (witnessOmega0 l)⁻¹ 0 0; let c := (witnessOmega0 l)⁻¹ 0 1
  ![(Real.sqrt (b + c) * witnessRad1 u.1 + Real.sqrt (b - c) * witnessRad2 u.1) / Real.sqrt 2,
    (Real.sqrt (b + c) * witnessRad1 u.1 - Real.sqrt (b - c) * witnessRad2 u.1) / Real.sqrt 2,
    witnessRad3 u.2 / 10]

private def witnessSymAtomVec (b c : ℝ) (u : Fin 4 × Bool) : Fin 3 → ℝ :=
  ![(Real.sqrt (b + c) * witnessRad1 u.1 + Real.sqrt (b - c) * witnessRad2 u.1) / Real.sqrt 2,
    (Real.sqrt (b + c) * witnessRad1 u.1 - Real.sqrt (b - c) * witnessRad2 u.1) / Real.sqrt 2,
    witnessRad3 u.2 / 10]

private lemma witnessSymAtomVec_0 (b c : ℝ) (u : Fin 4 × Bool) :
    witnessSymAtomVec b c u 0 =
      (Real.sqrt (b + c) * witnessRad1 u.1 + Real.sqrt (b - c) * witnessRad2 u.1) /
        Real.sqrt 2 :=
  rfl

private lemma witnessSymAtomVec_1 (b c : ℝ) (u : Fin 4 × Bool) :
    witnessSymAtomVec b c u 1 =
      (Real.sqrt (b + c) * witnessRad1 u.1 - Real.sqrt (b - c) * witnessRad2 u.1) /
        Real.sqrt 2 :=
  rfl

private lemma witnessSymAtomVec_2 (b c : ℝ) (u : Fin 4 × Bool) :
    witnessSymAtomVec b c u 2 = witnessRad3 u.2 / 10 :=
  rfl

private lemma witnessSymAtomVec_cov (b c : ℝ) (hb1 : 0 ≤ b + c) (hb2 : 0 ≤ b - c)
    (i j : Fin 3) :
    (∑ u : Fin 4 × Bool, witnessSymAtomVec b c u i * witnessSymAtomVec b c u j) =
      8 * !![b, c, 0; c, b, 0; 0, 0, 1 / 100] i j := by
  have hsq1 : Real.sqrt (b + c) ^ 2 = b + c := Real.sq_sqrt hb1
  have hsq2 : Real.sqrt (b - c) ^ 2 = b - c := Real.sq_sqrt hb2
  have hsq2n : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2inv : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by rw [inv_pow, hsq2n]; norm_num
  have hr10 : witnessRad1 0 = 1 := by simp [witnessRad1]
  have hr11 : witnessRad1 1 = 1 := by simp [witnessRad1]
  have hr12 : witnessRad1 2 = -1 := by simp [witnessRad1]
  have hr13 : witnessRad1 3 = -1 := by simp [witnessRad1]
  have hr20 : witnessRad2 0 = 1 := by simp [witnessRad2]
  have hr21 : witnessRad2 1 = -1 := by simp [witnessRad2]
  have hr22 : witnessRad2 2 = 1 := by simp [witnessRad2]
  have hr23 : witnessRad2 3 = -1 := by simp [witnessRad2]
  have hr3t : witnessRad3 true = 1 := rfl
  have hr3f : witnessRad3 false = -1 := rfl
  rw [Fintype.sum_prod_type]
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
  · change (∑ x : Fin 4, ∑ y : Bool,
        witnessSymAtomVec b c (x, y) 0 * witnessSymAtomVec b c (x, y) 0) = 8 * b
    simp only [witnessSymAtomVec_0, Fin.sum_univ_four, Fintype.sum_bool,
      hr10, hr11, hr12, hr13, hr20, hr21, hr22, hr23]
    ring_nf; rw [hsq1, hsq2, h2inv]; ring
  · change (∑ x : Fin 4, ∑ y : Bool,
        witnessSymAtomVec b c (x, y) 0 * witnessSymAtomVec b c (x, y) 1) = 8 * c
    simp only [witnessSymAtomVec_0, witnessSymAtomVec_1, Fin.sum_univ_four, Fintype.sum_bool,
      hr10, hr11, hr12, hr13, hr20, hr21, hr22, hr23]
    ring_nf; rw [hsq1, hsq2, h2inv]; ring
  · change (∑ x : Fin 4, ∑ y : Bool,
        witnessSymAtomVec b c (x, y) 0 * witnessSymAtomVec b c (x, y) 2) = 8 * 0
    simp only [witnessSymAtomVec_0, witnessSymAtomVec_2, Fin.sum_univ_four, Fintype.sum_bool,
      hr3t, hr3f]
    ring
  · change (∑ x : Fin 4, ∑ y : Bool,
        witnessSymAtomVec b c (x, y) 1 * witnessSymAtomVec b c (x, y) 0) = 8 * c
    simp only [witnessSymAtomVec_0, witnessSymAtomVec_1, Fin.sum_univ_four, Fintype.sum_bool,
      hr10, hr11, hr12, hr13, hr20, hr21, hr22, hr23]
    ring_nf; rw [hsq1, hsq2, h2inv]; ring
  · change (∑ x : Fin 4, ∑ y : Bool,
        witnessSymAtomVec b c (x, y) 1 * witnessSymAtomVec b c (x, y) 1) = 8 * b
    simp only [witnessSymAtomVec_1, Fin.sum_univ_four, Fintype.sum_bool,
      hr10, hr11, hr12, hr13, hr20, hr21, hr22, hr23]
    ring_nf; rw [hsq1, hsq2, h2inv]; ring
  · change (∑ x : Fin 4, ∑ y : Bool,
        witnessSymAtomVec b c (x, y) 1 * witnessSymAtomVec b c (x, y) 2) = 8 * 0
    simp only [witnessSymAtomVec_1, witnessSymAtomVec_2, Fin.sum_univ_four, Fintype.sum_bool,
      hr3t, hr3f]
    ring
  · change (∑ x : Fin 4, ∑ y : Bool,
        witnessSymAtomVec b c (x, y) 2 * witnessSymAtomVec b c (x, y) 0) = 8 * 0
    simp only [witnessSymAtomVec_2, witnessSymAtomVec_0, Fin.sum_univ_four, Fintype.sum_bool,
      hr3t, hr3f]
    ring
  · change (∑ x : Fin 4, ∑ y : Bool,
        witnessSymAtomVec b c (x, y) 2 * witnessSymAtomVec b c (x, y) 1) = 8 * 0
    simp only [witnessSymAtomVec_2, witnessSymAtomVec_1, Fin.sum_univ_four, Fintype.sum_bool,
      hr3t, hr3f]
    ring
  · change (∑ x : Fin 4, ∑ y : Bool,
        witnessSymAtomVec b c (x, y) 2 * witnessSymAtomVec b c (x, y) 2) = 8 * (1 / 100)
    simp only [witnessSymAtomVec_2, Fin.sum_univ_four, Fintype.sum_bool, hr3t, hr3f]
    norm_num

private lemma witnessSymAtomVec_mean (b c : ℝ) (i : Fin 3) :
    ∑ u : Fin 4 × Bool, witnessSymAtomVec b c u i = 0 := by
  have hr10 : witnessRad1 0 = 1 := by simp [witnessRad1]
  have hr11 : witnessRad1 1 = 1 := by simp [witnessRad1]
  have hr12 : witnessRad1 2 = -1 := by simp [witnessRad1]
  have hr13 : witnessRad1 3 = -1 := by simp [witnessRad1]
  have hr20 : witnessRad2 0 = 1 := by simp [witnessRad2]
  have hr21 : witnessRad2 1 = -1 := by simp [witnessRad2]
  have hr22 : witnessRad2 2 = 1 := by simp [witnessRad2]
  have hr23 : witnessRad2 3 = -1 := by simp [witnessRad2]
  have hr3t : witnessRad3 true = 1 := rfl
  have hr3f : witnessRad3 false = -1 := rfl
  rw [Fintype.sum_prod_type]
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rcases hi with rfl | rfl | rfl
  · simp only [witnessSymAtomVec_0, Fin.sum_univ_four, Fintype.sum_bool,
      hr10, hr11, hr12, hr13, hr20, hr21, hr22, hr23]
    ring
  · simp only [witnessSymAtomVec_1, Fin.sum_univ_four, Fintype.sum_bool,
      hr10, hr11, hr12, hr13, hr20, hr21, hr22, hr23]
    ring
  · simp only [witnessSymAtomVec_2, Fin.sum_univ_four, Fintype.sum_bool, hr3t, hr3f]
    norm_num

private lemma witness_integral_atom (l : Fin 2) (k : Fin (10 ^ 20)) (g : Fin 4 × Bool → ℝ) :
    ∫ ω, g (if l = 0 then (ω k).1 else (ω k).2) ∂witnessProb =
      (8 : ℝ)⁻¹ * ∑ u : Fin 4 × Bool, g u := by
  have := isProbabilityMeasure_witnessAtom; have := isProbabilityMeasure_witnessProb
  let μ₀ := Measure.uniformOfFinset (Finset.univ : Finset ((Fin 4 × Bool) × (Fin 4 × Bool)))
  let proj : (Fin 4 × Bool) × (Fin 4 × Bool) → Fin 4 × Bool := fun a ↦ if l = 0 then a.1 else a.2
  have hmp : MeasurePreserving (Function.eval k) witnessProb μ₀ :=
    measurePreserving_eval (fun _ ↦ μ₀) k
  have heq : ∫ ω, g (if l = 0 then (ω k).1 else (ω k).2) ∂witnessProb =
      ∫ a : (Fin 4 × Bool) × (Fin 4 × Bool), (g ∘ proj) a ∂μ₀ := by
    have hmap : ∫ a : (Fin 4 × Bool) × (Fin 4 × Bool), (g ∘ proj) a
          ∂(Measure.map (Function.eval k) witnessProb) =
        ∫ ω, (g ∘ proj) (Function.eval k ω) ∂witnessProb :=
      MeasureTheory.integral_map (measurable_pi_apply k).aemeasurable
        (measurable_of_finite (g ∘ proj)).aestronglyMeasurable
    rw [← hmp.map_eq, hmap]
    rfl
  rw [heq, integral_fintype Integrable.of_finite]
  have hreal : ∀ a : (Fin 4 × Bool) × (Fin 4 × Bool), μ₀.real {a} = (64 : ℝ)⁻¹ := fun a ↦ by
    rw [measureReal_def, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ a)]
    simp [Fintype.card_prod]
  simp_rw [hreal, smul_eq_mul, ← Finset.mul_sum, Function.comp_apply]
  rw [Fintype.sum_prod_type]
  rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl
  · simp only [Fin.isValue, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool, Nat.reduceMul, nsmul_eq_mul, Nat.cast_ofNat, proj]
    rw [← Finset.mul_sum]; ring
  · simp only [proj, one_ne_zero, ↓reduceIte]
    rw [Finset.sum_comm (f := fun _ a₂ ↦ g a₂)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, Nat.reduceMul, nsmul_eq_mul, Nat.cast_ofNat]
    rw [← Finset.mul_sum]; ring

private lemma witness_bc_pos (l : Fin 2) :
    let b := (witnessOmega0 l)⁻¹ 0 0; let c := (witnessOmega0 l)⁻¹ 0 1
    0 < b ∧ 0 < b + c ∧ 0 < b - c := by
  rw [witnessOmega0_inv_eq l]; fin_cases l <;> norm_num

private lemma witness_iIndepFun :
    ∀ l : Fin 2, ProbabilityTheory.iIndepFun (fun k ω ↦ witnessSampleX l k ω) witnessProb := by
  intro l; have := isProbabilityMeasure_witnessAtom; rw [witnessProb_def]
  let φ : Fin (10 ^ 20) → ((Fin 4 × Bool) × (Fin 4 × Bool)) → (Fin 3 → ℝ) :=
    fun _ a ↦ witnessAtomVec l (if l = 0 then a.1 else a.2)
  have hmeas : ∀ k : Fin (10 ^ 20), AEMeasurable (φ k) (Measure.uniformOfFinset Finset.univ) :=
    fun k ↦ (Measurable.of_discrete : Measurable (φ k)).aemeasurable
  rw [show (fun k ω ↦ witnessSampleX l k ω) =
    (fun k ω ↦ witnessAtomVec l (if l = 0 then (ω k).1 else (ω k).2)) from rfl]
  exact ProbabilityTheory.iIndepFun_pi hmeas

private lemma witness_std_sq_le_two (l : Fin 2) (i : Fin 3) (u : Fin 4 × Bool) :
    (witnessAtomVec l u i / Real.sqrt ((witnessOmega0 l)⁻¹ i i)) ^ 2 ≤ 2 := by
  obtain ⟨hb_pos, hbc1, hbc2⟩ := witness_bc_pos l
  let b := (witnessOmega0 l)⁻¹ 0 0; let c := (witnessOmega0 l)⁻¹ 0 1
  rcases u with ⟨x, w⟩
  have hr1_sq : witnessRad1 x ^ 2 = 1 := by fin_cases x <;> simp [witnessRad1]
  have hr2_sq : witnessRad2 x ^ 2 = 1 := by fin_cases x <;> simp [witnessRad2]
  have hr3_sq : witnessRad3 w ^ 2 = 1 := by cases w <;> simp [witnessRad3]
  have hdiag1 : (witnessOmega0 l)⁻¹ 1 1 = b := by
    dsimp only [b]; rw [witnessOmega0_inv_eq l]; simp
  have hdiag2 : (witnessOmega0 l)⁻¹ 2 2 = 1 / 100 := by rw [witnessOmega0_inv_eq l]; simp
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rcases hi with rfl | rfl | rfl
  · change ((Real.sqrt (b + c) * witnessRad1 x + Real.sqrt (b - c) * witnessRad2 x) /
        Real.sqrt 2 / Real.sqrt b) ^ 2 ≤ 2
    rw [div_pow, div_pow, Real.sq_sqrt hb_pos.le, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hcs : (Real.sqrt (b + c) * witnessRad1 x +
        Real.sqrt (b - c) * witnessRad2 x) ^ 2 ≤ 4 * b := by
      have h1 := sq_nonneg (Real.sqrt (b + c) * witnessRad1 x - Real.sqrt (b - c) * witnessRad2 x)
      nlinarith [mul_pow (Real.sqrt (b + c)) (witnessRad1 x) 2,
        mul_pow (Real.sqrt (b - c)) (witnessRad2 x) 2,
        Real.sq_sqrt hbc1.le, Real.sq_sqrt hbc2.le, hr1_sq, hr2_sq]
    rw [div_le_iff₀ hb_pos, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]; linarith
  · rw [hdiag1]
    change ((Real.sqrt (b + c) * witnessRad1 x - Real.sqrt (b - c) * witnessRad2 x) /
        Real.sqrt 2 / Real.sqrt b) ^ 2 ≤ 2
    rw [div_pow, div_pow, Real.sq_sqrt hb_pos.le, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hcs : (Real.sqrt (b + c) * witnessRad1 x -
        Real.sqrt (b - c) * witnessRad2 x) ^ 2 ≤ 4 * b := by
      have h1 := sq_nonneg (Real.sqrt (b + c) * witnessRad1 x + Real.sqrt (b - c) * witnessRad2 x)
      nlinarith [mul_pow (Real.sqrt (b + c)) (witnessRad1 x) 2,
        mul_pow (Real.sqrt (b - c)) (witnessRad2 x) 2,
        Real.sq_sqrt hbc1.le, Real.sq_sqrt hbc2.le, hr1_sq, hr2_sq]
    rw [div_le_iff₀ hb_pos, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]; linarith
  · rw [hdiag2]
    change (witnessRad3 w / 10 / Real.sqrt (1 / 100)) ^ 2 ≤ 2
    rw [div_pow, div_pow, hr3_sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 100)]
    norm_num

private lemma witness_isSubGaussianPop :
    IsSubGaussianPop witnessProb (fun _ ↦ 10 ^ 20) witnessSampleX
      (fun l ↦ (witnessOmega0 l)⁻¹) 2 := by
  have := isProbabilityMeasure_witnessAtom; have := isProbabilityMeasure_witnessProb
  rw [isSubGaussianPop_iff]
  have hdiag : ∀ l : Fin 2, ∀ i : Fin 3, 0 < (witnessOmega0 l)⁻¹ i i := fun l i ↦ by
    rw [witnessOmega0_inv_eq l]; fin_cases l <;> fin_cases i <;> norm_num
  refine ⟨by norm_num, hdiag, fun l k i j ↦ ?_, fun l k i ↦ ?_⟩
  · let g : Fin 4 × Bool → ℝ := fun u ↦ witnessAtomVec l u i * witnessAtomVec l u j
    rw [show (fun ω ↦ witnessSampleX l k ω i * witnessSampleX l k ω j) =
        fun ω ↦ g (if l = 0 then (ω k).1 else (ω k).2) from rfl, witness_integral_atom l k g]
    obtain ⟨_, hbc1, hbc2⟩ := witness_bc_pos l
    have hcov := witnessSymAtomVec_cov ((witnessOmega0 l)⁻¹ 0 0) ((witnessOmega0 l)⁻¹ 0 1)
      hbc1.le hbc2.le i j
    have hmat : !![(witnessOmega0 l)⁻¹ 0 0, (witnessOmega0 l)⁻¹ 0 1, (0 : ℝ);
        (witnessOmega0 l)⁻¹ 0 1, (witnessOmega0 l)⁻¹ 0 0, 0; 0, 0, 1 / 100] i j =
        (witnessOmega0 l)⁻¹ i j := by
      rw [witnessOmega0_inv_eq l]
      fin_cases i <;> fin_cases j <;> simp
    have hsum_prod : (∑ u : Fin 4 × Bool, g u) = 8 * (witnessOmega0 l)⁻¹ i j := by
      change (∑ u : Fin 4 × Bool, witnessSymAtomVec ((witnessOmega0 l)⁻¹ 0 0)
        ((witnessOmega0 l)⁻¹ 0 1) u i * witnessSymAtomVec ((witnessOmega0 l)⁻¹ 0 0)
        ((witnessOmega0 l)⁻¹ 0 1) u j) = _
      rw [hcov, hmat]
    rw [hsum_prod]; ring
  · let h_u : Fin 4 × Bool → ℝ :=
      fun u ↦ witnessAtomVec l u i / Real.sqrt ((witnessOmega0 l)⁻¹ i i)
    have hY_eq : (fun ω ↦ witnessSampleX l k ω i / Real.sqrt ((witnessOmega0 l)⁻¹ i i)) =
        fun ω ↦ h_u (if l = 0 then (ω k).1 else (ω k).2) := rfl
    have hm_sel : Measurable (fun ω : Fin (10 ^ 20) → (Fin 4 × Bool) × (Fin 4 × Bool) ↦
        if l = 0 then (ω k).1 else (ω k).2) := by
      fin_cases l <;> [exact measurable_fst.comp (measurable_pi_apply k);
        exact measurable_snd.comp (measurable_pi_apply k)]
    have hm_hu : Measurable (fun ω : Fin (10 ^ 20) → (Fin 4 × Bool) × (Fin 4 × Bool) ↦
        h_u (if l = 0 then (ω k).1 else (ω k).2)) :=
      (Measurable.of_discrete : Measurable h_u).comp hm_sel
    have hexp_le : ∀ ω : Fin (10 ^ 20) → (Fin 4 × Bool) × (Fin 4 × Bool),
        Real.exp ((h_u (if l = 0 then (ω k).1 else (ω k).2)) ^ 2 / 4) ≤ 2 :=
      fun ω ↦ by
        have hexp12 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
          have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 < 2 ^ 2 := by
            rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
          nlinarith [Real.exp_pos (1 / 2 : ℝ)]
        exact (Real.exp_le_exp.mpr (by
          linarith [witness_std_sq_le_two l i (if l = 0 then (ω k).1 else (ω k).2)])).trans hexp12
    have hY_pt : ∀ ω : Fin (10 ^ 20) → (Fin 4 × Bool) × (Fin 4 × Bool),
        witnessSampleX l k ω i / Real.sqrt ((witnessOmega0 l)⁻¹ i i) =
          h_u (if l = 0 then (ω k).1 else (ω k).2) := fun _ ↦ rfl
    have hexp_eq : (fun ω ↦ Real.exp ((witnessSampleX l k ω i /
        Real.sqrt ((witnessOmega0 l)⁻¹ i i)) ^ 2 / (2 : ℝ) ^ 2)) =
        fun ω ↦ Real.exp ((h_u (if l = 0 then (ω k).1 else (ω k).2)) ^ 2 / 4) := by
      ext ω; rw [hY_pt]; norm_num
    have hint_exp : Integrable (fun ω ↦ Real.exp ((witnessSampleX l k ω i /
        Real.sqrt ((witnessOmega0 l)⁻¹ i i)) ^ 2 / (2 : ℝ) ^ 2)) witnessProb := by
      rw [hexp_eq]
      exact Integrable.of_bound (Real.measurable_exp.comp ((hm_hu.pow_const 2).div_const 4)
        ).aestronglyMeasurable 2 (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact hexp_le ω)
    have hmean0 : ∫ ω, witnessSampleX l k ω i / Real.sqrt ((witnessOmega0 l)⁻¹ i i)
        ∂witnessProb = 0 := by
      rw [hY_eq, witness_integral_atom l k h_u]
      have hsum0 : ∑ u : Fin 4 × Bool, h_u u = 0 := by
        change (∑ u : Fin 4 × Bool, witnessSymAtomVec ((witnessOmega0 l)⁻¹ 0 0)
          ((witnessOmega0 l)⁻¹ 0 1) u i / Real.sqrt ((witnessOmega0 l)⁻¹ i i)) = 0
        rw [← Finset.sum_div, witnessSymAtomVec_mean, zero_div]
      rw [hsum0, mul_zero]
    have hexp_int_le : ∫ ω, Real.exp ((witnessSampleX l k ω i /
        Real.sqrt ((witnessOmega0 l)⁻¹ i i)) ^ 2 / (2 : ℝ) ^ 2) ∂witnessProb ≤ 2 := by
      rw [hexp_eq]
      exact (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
        (integrable_const 2) (ae_of_all _ hexp_le)).trans_eq (by simp)
    exact ⟨by norm_num, hm_hu.aestronglyMeasurable, hmean0, hint_exp, hexp_int_le⟩

private lemma witness_M_bounds (l : Fin 2) :
    let M_l := Finset.univ.sup' Finset.univ_nonempty fun r : Fin 3 ↦ (witnessOmega0 l)⁻¹ r r
    1 / 76 ≤ M_l ∧ M_l ≤ 1 / 74 ∧
      (l = 0 → Finset.univ.sup' Finset.univ_nonempty (fun l' : Fin 2 ↦
        Finset.univ.sup' Finset.univ_nonempty
          fun r : Fin 3 ↦ (witnessOmega0 l')⁻¹ r r) = M_l) := by
  intro M_l
  have hdiag : ∀ l' : Fin 2,
      (Finset.univ.sup' Finset.univ_nonempty fun r : Fin 3 ↦ (witnessOmega0 l')⁻¹ r r) =
      (witnessOmega0 l')⁻¹ 0 0 := fun l' ↦ by
    refine le_antisymm (Finset.sup'_le _ _ fun r _ ↦ ?_)
      (Finset.le_sup' (fun r : Fin 3 ↦ (witnessOmega0 l')⁻¹ r r) (Finset.mem_univ 0))
    rw [witnessOmega0_inv_eq l']; fin_cases l' <;> fin_cases r <;> norm_num
  have hMl_eq : M_l = (witnessOmega0 l)⁻¹ 0 0 := hdiag l
  refine ⟨by rw [hMl_eq, witnessOmega0_inv_eq l]; fin_cases l <;> norm_num,
    by rw [hMl_eq, witnessOmega0_inv_eq l]; fin_cases l <;> norm_num, fun hl ↦ ?_⟩
  subst hl
  refine le_antisymm (Finset.sup'_le _ _ fun l' _ ↦ ?_)
    (Finset.le_sup' (fun l' : Fin 2 ↦ Finset.univ.sup' Finset.univ_nonempty
      fun r : Fin 3 ↦ (witnessOmega0 l')⁻¹ r r) (Finset.mem_univ 0))
  rw [hdiag l', hMl_eq, witnessOmega0_inv_eq l', witnessOmega0_inv_eq 0]
  fin_cases l' <;> norm_num

private lemma witness_log_bounds :
    1 < Real.log (4 * (Fintype.card (Fin 3) : ℝ) ^ (4 : ℝ)) ∧
      Real.log (4 * (Fintype.card (Fin 3) : ℝ) ^ (4 : ℝ)) < 6 := by
  rw [show (4 : ℝ) * (Fintype.card (Fin 3) : ℝ) ^ (4 : ℝ) = 324 by norm_num]
  refine ⟨(Real.lt_log_iff_exp_lt (by norm_num)).mpr (by linarith [Real.exp_one_lt_d9]),
    (Real.log_lt_iff_lt_exp (by norm_num)).mpr ?_⟩
  have h6 : (2.7 : ℝ) ^ 6 < Real.exp 6 := by
    rw [show (6 : ℝ) = (6 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    exact pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by norm_num)
  linarith [show (324 : ℝ) < (2.7 : ℝ) ^ 6 by norm_num]

private lemma witness_entry_het_le (l : Fin 2) {p : Fin 3 × Fin 3} (hp : p ∈ witnessEdgeSet) :
    meanMat witnessOmega0 p.1 p.2 ≠ 0 ∧
      |witnessOmega0 l p.1 p.2 - meanMat witnessOmega0 p.1 p.2| /
        |meanMat witnessOmega0 p.1 p.2| ≤ 1 / 50000 := by
  have hmem : p = (0, 0) ∨ p = (0, 1) ∨ p = (1, 0) ∨ p = (1, 1) ∨ p = (2, 2) := by
    simpa [witnessEdgeSet_def] using hp
  have hl : l = 0 ∨ l = 1 := Fin.exists_fin_two.mp ⟨l, rfl⟩
  rcases hl with rfl | rfl <;> rcases hmem with rfl | rfl | rfl | rfl | rfl
  all_goals refine ⟨?_, ?_⟩
  all_goals simp [meanMat_apply, Fin.sum_univ_two, witnessOmega0_def, witnessBlock3_def]
  all_goals norm_num

private lemma witness_entry_ge_49 (l : Fin 2) {p : Fin 3 × Fin 3} (hp : p ∈ witnessEdgeSet) :
    (49 : ℝ) ≤ |witnessOmega0 l p.1 p.2| := by
  have hmem : p = (0, 0) ∨ p = (0, 1) ∨ p = (1, 0) ∨ p = (1, 1) ∨ p = (2, 2) := by
    simpa [witnessEdgeSet_def] using hp
  have hl : l = 0 ∨ l = 1 := Fin.exists_fin_two.mp ⟨l, rfl⟩
  rcases hl with rfl | rfl <;> rcases hmem with rfl | rfl | rfl | rfl | rfl <;>
    · simp [witnessOmega0_def, witnessBlock3_def]; norm_num

/-- **Joint Non-Vacuity Witness** for `theorem_2`, `theorem_2_repaired_rpow`,
`theorem_2_of_boundedHeterogeneity`, `theorem_3_glasso_init`, `corollary_1_1`,
`corollary_1_1_uniform_n`, and `mglasso_hadamard_reconstruction_and_factored_isMinOn` (including
`HasTailCondition`, `IsGlassoInitFamily`, and `IsMglassoInitSolver`) on the concrete
2-population `3 × 3` block precision matrices `witnessOmega0`, shared support `witnessEdgeSet`,
and discrete sub-Gaussian sample space `Fin (10 ^ 20) → (Fin 4 × Bool) × (Fin 4 × Bool)` with
`L₁ = 1 / 200`, `α = 1`, `γ = 4`, `K₁ = 2`, `c = 1`, `n = 10 ^ 20`. -/
theorem joint_nonvacuity_theorem_2_and_corollary_1_1 :
    let Ω₀ := witnessOmega0
    let E := witnessEdgeSet
    let ℙ := witnessProb
    let X := witnessSampleX
    let n : Fin 2 → ℕ := fun _ ↦ 10 ^ 20
    let L₁ : ℝ := 1 / 200
    let α : ℝ := 1
    let gamma : ℝ := 4
    let K₁ : ℝ := 2
    let c : ℝ := 1
    let M_max := Finset.univ.sup' Finset.univ_nonempty fun l : Fin 2 ↦
      Finset.univ.sup' Finset.univ_nonempty fun r : Fin 3 ↦ (Ω₀ l)⁻¹ r r
    let v₀ : Fin 2 → ℝ := fun l ↦
      (8 * (1 + 12 * K₁ ^ 2) *
        Finset.univ.sup' Finset.univ_nonempty fun r : Fin 3 ↦ (Ω₀ l)⁻¹ r r)⁻¹
    let delta := Finset.univ.sup' Finset.univ_nonempty fun l : Fin 2 ↦
      subGaussianDeltaFormula K₁
        (Finset.univ.sup' Finset.univ_nonempty fun r : Fin 3 ↦ (Ω₀ l)⁻¹ r r)
        (n l) ((Fintype.card (Fin 3) : ℝ) ^ gamma)
    let κsup := Finset.univ.sup' Finset.univ_nonempty fun l : Fin 2 ↦ kappaEta (Ω₀ l)⁻¹ E
    let r_max := 2 * κsup * (1 + 8 / α) * delta
    let C₁ := constC1 (fun l ↦ (Ω₀ l)⁻¹) E
    let d := (maxRowCard E : ℝ)
    let M_C1 := Finset.univ.sup' Finset.univ_nonempty fun l₁ : Fin 2 ↦
      max (kappaSigma (Ω₀ l₁)⁻¹) ((kappaSigma (Ω₀ l₁)⁻¹) ^ 3 * kappaEta (Ω₀ l₁)⁻¹ E)
    let C_unif := (48 * Real.sqrt 2 * κsup * (1 + 12 * K₁ ^ 2) * M_max * M_C1) ^ 2
    let hE : E.Nonempty := ⟨(0, 0), by simp [E, witnessEdgeSet_def]⟩
    let m₁ := Finset.univ.sup' Finset.univ_nonempty fun l : Fin 2 ↦
      E.sup' hE fun p ↦ |Ω₀ l p.1 p.2 - meanMat Ω₀ p.1 p.2| / |meanMat Ω₀ p.1 p.2|
    Eᶜ.Nonempty ∧
    maxRowCard E = 2 ∧
    HasCommonSupport Ω₀ E ∧
    HasEigenvalueBounds Ω₀ L₁ ∧
    IsIrrepresentable (fun l ↦ (Ω₀ l)⁻¹) E α ∧
    HasMinSignalStrength Ω₀ E ∧
    HasBoundedHeterogeneity Ω₀ E delta c ∧
    c ^ 4 ≤ κsup * (1 + 8 / α) / 8 ∧
    r_max ≤ 1 / 256 ∧
    m₁ + (m₁ + 2) * r_max ^ ((3 : ℝ) / 4) ≤
      (-1 + Real.sqrt (1 + 2 * r_max ^ ((1 : ℝ) / 4))) / 2 ∧
    (∀ l : Fin 2, sampleThresholdN (subGaussianTailFun K₁ M_max)
      (glassoSampleThreshold Ω₀ E v₀ α) ((Fintype.card (Fin 3) : ℝ) ^ gamma) < n l) ∧
    (∀ l : Fin 2, C_unif * d ^ 2 * (1 + 8 / α) ^ 4 *
      Real.log (4 * (Fintype.card (Fin 3) : ℝ) ^ gamma) < (n l : ℝ)) ∧
    IsSubGaussianPop ℙ n X (fun l ↦ (Ω₀ l)⁻¹) K₁ ∧
    (∀ l : Fin 2, ProbabilityTheory.iIndepFun (fun k ω ↦ X l k ω) ℙ) ∧
    (0 < 1 - (2 : ℝ) * (2 : ℝ) * (3 : ℝ) ^ (2 - (4 : ℝ))) ∧
    HasTailCondition ℙ (fun l ω ↦ sampleCovMat (n l) (X l) ω) (fun l ↦ (Ω₀ l)⁻¹) n
      (subGaussianTailFun K₁ M_max) v₀ ∧
    ∃ (lam mu : ℝ)
      (Ωhat : (Fin (10 ^ 20) → (Fin 4 × Bool) × (Fin 4 × Bool)) →
        Fin 2 → Matrix (Fin 3) (Fin 3) ℝ)
      (Ωg : Fin 2 → (Fin (10 ^ 20) → (Fin 4 × Bool) × (Fin 4 × Bool)) →
        Matrix (Fin 3) (Fin 3) ℝ),
      0 < lam ∧ 0 < mu ∧ mu < mglassoMuBound Ω₀ E L₁ α lam ∧
      mu + lam / (Fintype.card (Fin 2) : ℝ) = (8 / α) * delta ∧
      IsGlassoInitFamily (fun l ω ↦ sampleCovMat (n l) (X l) ω) Ω₀ E n
        (subGaussianTailFun K₁ M_max) α gamma Ωg ∧
      IsMglassoInitSolver (fun l ω ↦ sampleCovMat (n l) (X l) ω) Ω₀ E lam mu Ωg Ωhat ∧
      (∀ ω, Ωhat ω ∈ supNormSupportPosDefBall Ω₀ E (C₁ / d) ∧
        IsMinOn (mglassoObj (fun l ↦ sampleCovMat (n l) (X l) ω) lam mu)
          (supNormSupportPosDefBall Ω₀ E (C₁ / d)) (Ωhat ω)) ∧
      (∀ ω, let Θhat := meanMat (Ωhat ω)
        let Γhat : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ := fun l ↦
          Matrix.of fun i j ↦ if Θhat i j = 0 then 0 else Ωhat ω l i j / Θhat i j
        (∀ i j, Θhat i j = 0 → ∀ l, Ωhat ω l i j = 0) ∧
        (∀ l, Ωhat ω l = Θhat ⊙ Γhat l) ∧
        IdentifiableHadamard Θhat Γhat ∧
        IsMinOn (fun p : Matrix (Fin 3) (Fin 3) ℝ × (Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) ↦
            mglassoPenObj (fun l ↦ sampleCovMat (n l) (X l) ω) lam mu p.1 p.2)
          {p | IdentifiableHadamard p.1 p.2 ∧
            (fun l ↦ p.1 ⊙ p.2 l) ∈ supNormSupportPosDefBall Ω₀ E (C₁ / d)}
          (Θhat, Γhat)) ∧
      ℙ.real {ω | ∀ l, HasSupportIn (Ωhat ω l) E} = 1 ∧
      1 - (2 : ℝ) * (3 : ℝ) ^ (2 - (4 : ℝ)) ≤
        ℙ.real {ω | ∀ l : Fin 2,
          Matrix.entryMaxNorm (Ωhat ω l - Ω₀ l) ≤
            16 * Real.sqrt 2 * kappaEta (Ω₀ l)⁻¹ E * (1 + 8 / α) * (1 + 12 * K₁ ^ 2) *
              M_max * Real.sqrt (Real.log (4 * (Fintype.card (Fin 3) : ℝ) ^ gamma) /
                (10 ^ 20 : ℝ)) ∧
          (∀ i j : Fin 3,
            16 * Real.sqrt 2 * kappaEta (Ω₀ l)⁻¹ E * (1 + 8 / α) * (1 + 12 * K₁ ^ 2) *
              M_max * Real.sqrt (Real.log (4 * (Fintype.card (Fin 3) : ℝ) ^ gamma) /
                (10 ^ 20 : ℝ)) < |Ω₀ l i j| → Ωhat ω l i j ≠ 0)} ∧
      1 - 2 * (2 : ℝ) * (3 : ℝ) ^ (2 - (4 : ℝ)) ≤
        ℙ.real {ω | ∀ l : Fin 2,
          Matrix.entryMaxNorm (Ωhat ω l - Ω₀ l) ≤ 2 * kappaEta (Ω₀ l)⁻¹ E * (1 + 8 / α) * delta ∧
          (∀ i j : Fin 3,
            2 * kappaEta (Ω₀ l)⁻¹ E * (1 + 8 / α) * delta < |Ω₀ l i j| →
              Ωhat ω l i j ≠ 0)} := by
  classical
  have := isProbabilityMeasure_witnessAtom
  have := isProbabilityMeasure_witnessProb
  intro Ω₀ E ℙ X n L₁ α gamma K₁ c M_max v₀ delta κsup r_max C₁ d M_C1 C_unif hE m₁
  have hsupp := witnessOmega0_hasCommonSupport
  have heig := witness_hasEigenvalueBounds
  have hpd := arePosDef_of_hasEigenvalueBounds heig
  have hIrrep := witness_irrepresentable
  have hsig := witness_hasMinSignalStrength
  have hsubg := witness_isSubGaussianPop
  have hindep := witness_iIndepFun
  obtain ⟨hlog_gt, hlog_lt⟩ := witness_log_bounds
  have hM0_max : M_max = Finset.univ.sup' Finset.univ_nonempty
      fun r : Fin 3 ↦ (Ω₀ 0)⁻¹ r r := (witness_M_bounds 0).2.2 rfl
  have hdelta_eq_Mmax : delta = subGaussianDeltaFormula K₁ M_max (10 ^ 20)
      ((Fintype.card (Fin 3) : ℝ) ^ gamma) := by
    refine le_antisymm (Finset.sup'_le _ _ fun l _ ↦ ?_) ?_
    · rw [subGaussianDeltaFormula_def, subGaussianDeltaFormula_def]
      have hMl_le : (Finset.univ.sup' Finset.univ_nonempty fun r : Fin 3 ↦ (Ω₀ l)⁻¹ r r) ≤
          M_max :=
        Finset.le_sup' (fun l' : Fin 2 ↦ Finset.univ.sup' Finset.univ_nonempty
          fun r : Fin 3 ↦ (Ω₀ l')⁻¹ r r) (Finset.mem_univ l)
      gcongr
    · rw [hM0_max]
      exact Finset.le_sup' (fun l : Fin 2 ↦ subGaussianDeltaFormula K₁
        (Finset.univ.sup' Finset.univ_nonempty fun r : Fin 3 ↦ (Ω₀ l)⁻¹ r r)
        (n l) ((Fintype.card (Fin 3) : ℝ) ^ gamma)) (Finset.mem_univ 0)
  have hdelta_tail_eq : delta = Finset.univ.sup' Finset.univ_nonempty fun l : Fin 2 ↦
      tailDeviationDelta (subGaussianTailFun K₁ M_max) (n l)
        ((Fintype.card (Fin 3) : ℝ) ^ gamma) := by
    have hMmax_pos : 0 < M_max := by linarith [(witness_M_bounds 0).1, hM0_max]
    have h1 : ∀ l : Fin 2, tailDeviationDelta (subGaussianTailFun K₁ M_max) (n l)
        ((Fintype.card (Fin 3) : ℝ) ^ gamma) =
        subGaussianDeltaFormula K₁ M_max (10 ^ 20) ((Fintype.card (Fin 3) : ℝ) ^ gamma) :=
      fun l ↦ tailDeviationDelta_subGaussianTailFun hMmax_pos (by norm_num : 0 < 10 ^ 20)
        (by norm_num)
    simp_rw [h1]
    rw [hdelta_eq_Mmax]
    refine le_antisymm
      (Finset.le_sup' (fun _ : Fin 2 ↦
        subGaussianDeltaFormula K₁ M_max (10 ^ 20) ((Fintype.card (Fin 3) : ℝ) ^ gamma))
        (Finset.mem_univ (0 : Fin 2)))
      (Finset.sup'_le _ _ fun _ _ ↦ le_rfl)
  have hdelta_lb : (10 : ℝ) ^ (-12 : ℝ) ≤ delta := by
    rw [hdelta_eq_Mmax, hM0_max, subGaussianDeltaFormula_def]
    have hM0_lb : 1 / 76 ≤ Finset.univ.sup' Finset.univ_nonempty
        fun r : Fin 3 ↦ (Ω₀ 0)⁻¹ r r := (witness_M_bounds 0).1
    have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
    have hsqrtlog : (10 : ℝ) ^ (-10 : ℝ) ≤
        Real.sqrt (Real.log (4 * (Fintype.card (Fin 3) : ℝ) ^ gamma) /
          ((10 ^ 20 : ℕ) : ℝ)) := by
      have harg : (10 : ℝ) ^ (-20 : ℝ) ≤
          Real.log (4 * (Fintype.card (Fin 3) : ℝ) ^ gamma) / ((10 ^ 20 : ℕ) : ℝ) := by
        rw [show (10 : ℝ) ^ (-20 : ℝ) = 1 / ((10 ^ 20 : ℕ) : ℝ) by norm_num]
        exact div_le_div_of_nonneg_right hlog_gt.le (by positivity)
      have h10 : Real.sqrt ((10 : ℝ) ^ (-20 : ℝ)) = (10 : ℝ) ^ (-10 : ℝ) := by
        rw [show (10 : ℝ) ^ (-20 : ℝ) = ((10 : ℝ) ^ (-10 : ℝ)) ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      exact h10 ▸ Real.sqrt_le_sqrt harg
    calc (10 : ℝ) ^ (-12 : ℝ)
        ≤ 8 * 1 * (1 + 12 * 2 ^ 2) * (1 / 76) * (10 : ℝ) ^ (-10 : ℝ) := by norm_num
      _ ≤ 8 * Real.sqrt 2 * (1 + 12 * K₁ ^ 2) *
            (Finset.univ.sup' Finset.univ_nonempty fun r : Fin 3 ↦ (Ω₀ 0)⁻¹ r r) *
            Real.sqrt (Real.log (4 * (Fintype.card (Fin 3) : ℝ) ^ gamma) /
              ((10 ^ 20 : ℕ) : ℝ)) := by
          gcongr
  have hdelta_ub : delta ≤ 5 * (10 : ℝ) ^ (-9 : ℝ) := by
    rw [hdelta_eq_Mmax, hM0_max, subGaussianDeltaFormula_def]
    have hM0_ub : (Finset.univ.sup' Finset.univ_nonempty fun r : Fin 3 ↦ (Ω₀ 0)⁻¹ r r) ≤ 1 / 74 :=
      (witness_M_bounds 0).2.1
    have hM0_nn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty fun r : Fin 3 ↦ (Ω₀ 0)⁻¹ r r := by
      linarith [(witness_M_bounds 0).1]
    have hsqrt2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hsqrtlog :
        Real.sqrt (Real.log (4 * (Fintype.card (Fin 3) : ℝ) ^ gamma) / ((10 ^ 20 : ℕ) : ℝ)) ≤
          3 * (10 : ℝ) ^ (-10 : ℝ) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have hdiv : Real.log (4 * (Fintype.card (Fin 3) : ℝ) ^ gamma) / ((10 ^ 20 : ℕ) : ℝ) ≤
          6 / ((10 ^ 20 : ℕ) : ℝ) := div_le_div_of_nonneg_right hlog_lt.le (by positivity)
      exact hdiv.trans (by norm_num)
    calc 8 * Real.sqrt 2 * (1 + 12 * K₁ ^ 2) *
          (Finset.univ.sup' Finset.univ_nonempty fun r : Fin 3 ↦ (Ω₀ 0)⁻¹ r r) *
          Real.sqrt (Real.log (4 * (Fintype.card (Fin 3) : ℝ) ^ gamma) / ((10 ^ 20 : ℕ) : ℝ))
        ≤ 8 * 2 * (1 + 12 * 2 ^ 2) * (1 / 74) * (3 * (10 : ℝ) ^ (-10 : ℝ)) := by
          gcongr
      _ ≤ 5 * (10 : ℝ) ^ (-9 : ℝ) := by norm_num
  have hdelta_pos : 0 < delta := lt_of_lt_of_le (by positivity) hdelta_lb
  have hκsup_lb : 10000 ≤ κsup :=
    (witness_kappaEta_bounds 0).1.trans
      (Finset.le_sup' (fun l : Fin 2 ↦ kappaEta (Ω₀ l)⁻¹ E) (Finset.mem_univ (0 : Fin 2)))
  have hκsup_ub : κsup ≤ 22801 := Finset.sup'_le _ _ fun l _ ↦ (witness_kappaEta_bounds l).2
  have hc_le : c ^ 4 ≤ κsup * (1 + 8 / α) / 8 := by dsimp only [c, α]; linarith
  have hr_small : r_max ≤ 1 / 256 := by
    have hr_ub : r_max ≤ 2 * 22801 * (1 + 8 / 1) * (5 * (10 : ℝ) ^ (-9 : ℝ)) := by
      dsimp only [r_max, α]; gcongr
    linarith [hr_ub, show (2 : ℝ) * 22801 * (1 + 8 / 1) * (5 * (10 : ℝ) ^ (-9 : ℝ)) ≤ 1 / 256 by
      norm_num]
  have hhet : HasBoundedHeterogeneity Ω₀ E delta c := by
    rw [hasBoundedHeterogeneity_iff]
    refine ⟨by norm_num, hdelta_pos.le, fun l p hp ↦ ?_⟩
    have hdelta14 : (10 : ℝ) ^ (-3 : ℝ) ≤ delta ^ ((1 : ℝ) / 4) := by
      have h1 : (10 : ℝ) ^ (-3 : ℝ) = ((10 : ℝ) ^ (-12 : ℝ)) ^ ((1 : ℝ) / 4) := by
        rw [← Real.rpow_mul (by norm_num)]; norm_num
      rw [h1]
      exact Real.rpow_le_rpow (by positivity) hdelta_lb (by norm_num)
    have hrhs_ge : 1 / 50000 ≤ (-1 + Real.sqrt (1 + 2 * c * delta ^ ((1 : ℝ) / 4))) / 2 := by
      have hsq : (25001 / 25000 : ℝ) ^ 2 ≤ 1 + 2 * c * delta ^ ((1 : ℝ) / 4) := by
        dsimp only [c]
        have h10 : (25001 / 25000 : ℝ) ^ 2 ≤ 1 + 2 * (10 : ℝ) ^ (-3 : ℝ) := by norm_num
        linarith [hdelta14, h10]
      have hrt : (25001 / 25000 : ℝ) ≤ Real.sqrt (1 + 2 * c * delta ^ ((1 : ℝ) / 4)) :=
        Real.le_sqrt_of_sq_le hsq
      linarith
    have hhet_p := witness_entry_het_le l hp
    exact ⟨hhet_p.1, hhet_p.2.trans hrhs_ge⟩
  have hrep : m₁ + (m₁ + 2) * r_max ^ ((3 : ℝ) / 4) ≤
      (-1 + Real.sqrt (1 + 2 * r_max ^ ((1 : ℝ) / 4))) / 2 :=
    repaired_rpow_of_boundedHeterogeneity hE (by norm_num : (0 : ℝ) < α) hdelta_pos hhet hc_le
      hr_small
  have hMC1_ub : M_C1 ≤ 1 / 5 := by
    refine Finset.sup'_le _ _ fun l₁ _ ↦ max_le ?_ ?_
    · exact (witness_kappaSigma_bounds l₁).2.trans (by norm_num)
    · have hks_nn := kappaSigma_nonneg (witnessOmega0 l₁)⁻¹
      have hke_nn := kappaEta_nonneg (witnessOmega0 l₁)⁻¹ witnessEdgeSet
      have hpow : (kappaSigma (witnessOmega0 l₁)⁻¹) ^ 3 ≤ (1 / 49 : ℝ) ^ 3 :=
        pow_le_pow_left₀ hks_nn (witness_kappaSigma_bounds l₁).2 3
      calc (kappaSigma (witnessOmega0 l₁)⁻¹) ^ 3 * kappaEta (witnessOmega0 l₁)⁻¹ E
          ≤ (1 / 49 : ℝ) ^ 3 * 22801 :=
            mul_le_mul hpow (witness_kappaEta_bounds l₁).2 hke_nn (by norm_num)
        _ ≤ 1 / 5 := by norm_num
  have hCunif_ub : C_unif * d ^ 2 * (1 + 8 / α) ^ 4 *
      Real.log (4 * (Fintype.card (Fin 3) : ℝ) ^ gamma) < (10 ^ 20 : ℝ) := by
    have hsqrt2 : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hM_ub : M_max ≤ 1 / 74 := hM0_max ▸ (witness_M_bounds 0).2.1
    have hκ_nn : 0 ≤ κsup := by linarith
    have hMC1_nn : 0 ≤ M_C1 := (kappaSigma_nonneg _).trans ((le_max_left _ _).trans
      (Finset.le_sup' (fun l₁ : Fin 2 ↦ max (kappaSigma (Ω₀ l₁)⁻¹)
        ((kappaSigma (Ω₀ l₁)⁻¹) ^ 3 * kappaEta (Ω₀ l₁)⁻¹ E)) (Finset.mem_univ (0 : Fin 2))))
    have hM_nn : 0 ≤ M_max := by linarith [(witness_M_bounds 0).1, hM0_max]
    have hbase_nn : 0 ≤ 48 * Real.sqrt 2 * κsup * (1 + 12 * K₁ ^ 2) * M_max * M_C1 := by
      positivity
    have hbase_ub : 48 * Real.sqrt 2 * κsup * (1 + 12 * K₁ ^ 2) * M_max * M_C1 ≤ 250000 := by
      calc 48 * Real.sqrt 2 * κsup * (1 + 12 * K₁ ^ 2) * M_max * M_C1
          ≤ 48 * (3 / 2) * 22801 * (1 + 12 * 2 ^ 2) * (1 / 74) * (1 / 5) := by gcongr
        _ ≤ 250000 := by norm_num
    have hC_ub : C_unif ≤ 250000 ^ 2 := pow_le_pow_left₀ hbase_nn hbase_ub 2
    have hd2 : d ^ 2 = 4 := by dsimp only [d]; rw [witness_maxRowCard]; norm_num
    have h18_4 : (1 + 8 / α) ^ 4 = 6561 := by dsimp only [α]; norm_num
    have hC_nn : 0 ≤ C_unif := sq_nonneg _
    calc C_unif * d ^ 2 * (1 + 8 / α) ^ 4 * Real.log (4 * (Fintype.card (Fin 3) : ℝ) ^ gamma)
        ≤ 250000 ^ 2 * 4 * 6561 * 6 := by
          rw [hd2, h18_4]
          gcongr
      _ < (10 ^ 20 : ℝ) := by norm_num
  have hn_exp : ∀ l : Fin 2, C_unif * d ^ 2 * (1 + 8 / α) ^ 4 *
      Real.log (4 * (Fintype.card (Fin 3) : ℝ) ^ gamma) < (n l : ℝ) := fun l ↦ by
    rw [show (n l : ℝ) = (10 ^ 20 : ℝ) by dsimp only [n]; norm_num]
    exact hCunif_ub
  have hn_unif : ∀ l : Fin 2, subGaussianNFormula K₁ M_max (glassoSampleThreshold Ω₀ E v₀ α)
      ((Fintype.card (Fin 3) : ℝ) ^ gamma) < (n l : ℝ) := fun l ↦
    (subGaussianNFormula_le_explicit_48_sqrt2 hsupp heig (by norm_num) (by norm_num)
      (by norm_num : (2 : ℝ) < gamma)).trans_lt (hn_exp l)
  have hMmax_pos : 0 < M_max := by linarith [(witness_M_bounds 0).1, hM0_max]
  have hv₀_pos : ∀ l : Fin 2, 0 < v₀ l := fun l ↦ by
    have := (witness_M_bounds l).1; dsimp only [v₀]; positivity
  have hthresh_pos : 0 < glassoSampleThreshold Ω₀ E v₀ α :=
    glassoSampleThreshold_pos hpd hsupp hv₀_pos (by norm_num)
  have hsampleN_lt : ∀ l : Fin 2, sampleThresholdN (subGaussianTailFun K₁ M_max)
      (glassoSampleThreshold Ω₀ E v₀ α) ((Fintype.card (Fin 3) : ℝ) ^ gamma) < n l := fun l ↦ by
    rw [← Nat.cast_lt (α := ℝ)]
    exact (coe_sampleThresholdN_subGaussianTailFun_le hMmax_pos hthresh_pos
      (by norm_num : (1 / 4 : ℝ) ≤ (Fintype.card (Fin 3) : ℝ) ^ gamma)).trans_lt (hn_unif l)
  obtain ⟨lam, mu, hlam_pos, hmu_pos, hmu_lt, hpen_eq⟩ :=
    exists_admissible_mglasso_penalties hsupp heig (by norm_num : (0 : ℝ) < α) le_rfl hdelta_pos
  have hpen_eq' : mu + lam / (Fintype.card (Fin 2) : ℝ) = (8 / α) *
      Finset.univ.sup' Finset.univ_nonempty fun l : Fin 2 ↦
        tailDeviationDelta (subGaussianTailFun K₁ M_max) (n l)
          ((Fintype.card (Fin 3) : ℝ) ^ gamma) := by
    rw [← hdelta_tail_eq]; exact hpen_eq
  have htail := hasTailCondition_of_isSubGaussianPop (fun _ ↦ by norm_num : ∀ l : Fin 2, 0 < n l)
    hindep hsubg
  have hcont : ∀ l : Fin 2, ContinuousOn (subGaussianTailFun K₁ M_max (n l)) (Set.Ioi 0) :=
    fun l ↦ subGaussianTailFun_continuousOn K₁ M_max (n l)
  have hmono : ∀ l : Fin 2, MonotoneOn (subGaussianTailFun K₁ M_max (n l)) (Set.Ioi 0) :=
    fun l ↦ subGaussianTailFun_monotoneOn K₁ M_max (n l)
  have hδ_pos : ∀ l : Fin 2, 0 < tailDeviationDelta (subGaussianTailFun K₁ M_max) (n l)
      ((Fintype.card (Fin 3) : ℝ) ^ gamma) := fun l ↦ by
    rw [tailDeviationDelta_subGaussianTailFun hMmax_pos (by norm_num : 0 < n l) (by norm_num),
      subGaussianDeltaFormula_def]
    have hlog0 : 0 < Real.log (4 * (Fintype.card (Fin 3) : ℝ) ^ gamma) := by linarith
    positivity
  have hδ_bdd : ∀ l : Fin 2, BddAbove {δ : ℝ | 0 < δ ∧
      subGaussianTailFun K₁ M_max (n l) δ ≤ (Fintype.card (Fin 3) : ℝ) ^ gamma} := fun l ↦
    bddAbove_subGaussianTailFun_delta hMmax_pos (by norm_num : 0 < n l) (by norm_num)
  have hbdd_n : BddAbove {m : ℕ | subGaussianTailFun K₁ M_max m
      (glassoSampleThreshold Ω₀ E v₀ α) ≤ (Fintype.card (Fin 3) : ℝ) ^ gamma} :=
    bddAbove_subGaussianTailFun_nat hMmax_pos hthresh_pos (by norm_num)
  have hthm2 := theorem_2_of_boundedHeterogeneity htail hsampleN_lt
    (fun l ω ↦ isHermitian_sampleCovMat (n l) (X l) ω)
    (fun l ↦ aemeasurable_sampleCovMat_of_isSubGaussianPop hsubg l)
    hcont hmono hδ_pos hδ_bdd hbdd_n hsupp heig hIrrep hsig hlam_pos hmu_pos hmu_lt hpen_eq'
    (by rw [← hdelta_tail_eq]; exact hhet) hc_le (by rw [← hdelta_tail_eq]; exact hr_small)
  rw [mglassoProbRecovery_iff] at hthm2
  let Ωhat : (Fin (10 ^ 20) → (Fin 4 × Bool) × (Fin 4 × Bool)) →
      Fin 2 → Matrix (Fin 3) (Fin 3) ℝ := fun ω ↦
    Classical.choose (hthm2.1 ω).exists
  have hΩhat : ∀ ω, Ωhat ω ∈ supNormSupportPosDefBall Ω₀ E (C₁ / d) ∧
      IsMinOn (mglassoObj (fun l ↦ sampleCovMat (n l) (X l) ω) lam mu)
        (supNormSupportPosDefBall Ω₀ E (C₁ / d)) (Ωhat ω) := fun ω ↦
    Classical.choose_spec (hthm2.1 ω).exists
  have hmin_sig : ∀ l : Fin 2, ∀ p ∈ E,
      2 * kappaEta (Ω₀ l)⁻¹ E * (1 + 8 / α) * delta < |Ω₀ l p.1 p.2| := by
    intro l p hp
    have hr_le_rmax : 2 * kappaEta (Ω₀ l)⁻¹ E * (1 + 8 / α) * delta ≤ r_max := by
      dsimp only [r_max, κsup]
      gcongr
      exact Finset.le_sup' (fun l' : Fin 2 ↦ kappaEta (Ω₀ l')⁻¹ E) (Finset.mem_univ l)
    have h49 : (49 : ℝ) ≤ |Ω₀ l p.1 p.2| := witness_entry_ge_49 l hp
    linarith [hr_le_rmax, hr_small]
  have hdelta_le_thresh : delta ≤ glassoSampleThreshold Ω₀ E v₀ α := by
    rw [hdelta_tail_eq]
    refine Finset.sup'_le _ _ fun l _ ↦
      tailDeviationDelta_le_of_sampleThresholdN_lt hthresh_pos hbdd_n (hmono l) (hsampleN_lt l)
  have hgl_ex : ∀ l : Fin 2, ∀ ω,
      Matrix.entryMaxNorm (sampleCovMat (n l) (X l) ω - (Ω₀ l)⁻¹) ≤ delta →
      ∃! Ωg0 : Matrix (Fin 3) (Fin 3) ℝ, Ωg0.PosDef ∧
        IsMinOn (glassoObj (sampleCovMat (n l) (X l) ω) ((8 / α) * delta))
          {M : Matrix (Fin 3) (Fin 3) ℝ | M.PosDef} Ωg0 := by
    intro l ω hW
    have hC1_le := constC1_le (fun l' ↦ (Ω₀ l')⁻¹) E l
    have hks_pos := kappaSigma_pos (hpd l).inv
    have hκη_pos := kappaEta_pos (hpd l).inv hE
    have hd_pos : (0 : ℝ) < maxRowCard E :=
      Nat.cast_pos.mpr (maxRowCard_pos_of_commonSupport hsupp hpd)
    have hκ_le : kappaEta (Ω₀ l)⁻¹ E ≤ κsup :=
      Finset.le_sup' (fun l' : Fin 2 ↦ kappaEta (Ω₀ l')⁻¹ E) (Finset.mem_univ l)
    have hδ_l : delta ≤
        min (1 / (3 * kappaSigma (Ω₀ l)⁻¹))
          (1 / (3 * (kappaSigma (Ω₀ l)⁻¹) ^ 3 * kappaEta (Ω₀ l)⁻¹ E)) /
          (2 * (maxRowCard E : ℝ) * (1 + 8 / α) ^ 2 * kappaEta (Ω₀ l)⁻¹ E) :=
      (hdelta_le_thresh.trans (by rw [glassoSampleThreshold_def]; exact min_le_left _ _)).trans
        (div_le_div₀ (le_min (by positivity) (by positivity)) hC1_le (by positivity)
          (by gcongr))
    exact (glasso_support_recovery_deterministic (isHermitian_sampleCovMat (n l) (X l) ω)
      (hpd l) ((hasCommonSupport_iff witnessOmega0 E).mp hsupp l) (by norm_num) le_rfl
      (((isIrrepresentable_iff (fun l ↦ (witnessOmega0 l)⁻¹) E 1).mp hIrrep).2.2 l)
      hdelta_pos.le rfl hW hδ_l).1
  let Ωg : Fin 2 → (Fin (10 ^ 20) → (Fin 4 × Bool) × (Fin 4 × Bool)) →
      Matrix (Fin 3) (Fin 3) ℝ := fun l ω ↦
    if h : Matrix.entryMaxNorm (sampleCovMat (n l) (X l) ω - (Ω₀ l)⁻¹) ≤ delta then
      Classical.choose (hgl_ex l ω h).exists
    else 1
  have hΩg : ∀ l ω, Matrix.entryMaxNorm (sampleCovMat (n l) (X l) ω - (Ω₀ l)⁻¹) ≤ delta →
      (Ωg l ω).PosDef ∧
        IsMinOn (glassoObj (sampleCovMat (n l) (X l) ω) ((8 / α) * delta))
          {M : Matrix (Fin 3) (Fin 3) ℝ | M.PosDef} (Ωg l ω) := by
    intro l ω hW
    dsimp only [Ωg]
    rw [dite_eq_left hW]
    exact Classical.choose_spec (hgl_ex l ω hW).exists
  have hr_sig : r_max + r_max ^ ((1 : ℝ) / 4) < E.inf' hE fun p ↦ |meanMat Ω₀ p.1 p.2| := by
    have hrmax_le_ε : r_max ≤ C₁ / d := by
      have h18_ge : 1 ≤ 1 + 8 / α := le_add_of_nonneg_right (by positivity)
      have hd_pos : 0 < d := by dsimp only [d]; rw [witness_maxRowCard]; norm_num
      have hκ_pos : 0 < κsup := by linarith
      have hmul := (le_div_iff₀ (by positivity : 0 < 2 * d * (1 + 8 / α) ^ 2 * κsup)).mp
        (hdelta_le_thresh.trans (by rw [glassoSampleThreshold_def]; exact min_le_left _ _))
      have hsc : (1 + 8 / α) * r_max ≤ C₁ / d := by
        rw [le_div_iff₀ hd_pos]; dsimp only [r_max]; nlinarith
      exact (le_mul_of_one_le_left (by positivity) h18_ge).trans hsc
    have hrpow : r_max ^ ((1 : ℝ) / 4) ≤ (C₁ / d) ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow (by positivity) hrmax_le_ε (by norm_num)
    exact (add_le_add hrmax_le_ε hrpow).trans_lt
      ((Finset.lt_inf'_iff hE).mpr ((hasMinSignalStrength_iff Ω₀ E).mp hsig).2)
  have hm₁_nn : 0 ≤ m₁ := (div_nonneg (abs_nonneg _) (abs_nonneg _)).trans
    ((Finset.le_sup' (fun p : Fin 3 × Fin 3 ↦
      |Ω₀ 0 p.1 p.2 - meanMat Ω₀ p.1 p.2| / |meanMat Ω₀ p.1 p.2|) hE.choose_spec).trans
      (Finset.le_sup' (fun l : Fin 2 ↦ E.sup' hE fun p ↦
        |Ω₀ l p.1 p.2 - meanMat Ω₀ p.1 p.2| / |meanMat Ω₀ p.1 p.2|) (Finset.mem_univ 0)))
  have hquad_sg := quad_bound_of_repaired_rpow (by
      have := kappaEta_pos (hpd 0).inv hE
      have hκ_pos : 0 < κsup := this.trans_le
        (Finset.le_sup' (fun l : Fin 2 ↦ kappaEta (Ω₀ l)⁻¹ E) (Finset.mem_univ (0 : Fin 2)))
      positivity : 0 < r_max)
    hm₁_nn hr_sig hrep
  have hcor_unif := corollary_1_1_uniform_n (by norm_num : 0 < 10 ^ 20) hindep hsubg
    (by norm_num : (2 : ℝ) < gamma) hsupp heig hIrrep hsig (hn_unif 0) hlam_pos hmu_pos hmu_lt
    (by have h := hpen_eq; rw [hdelta_eq_Mmax] at h; exact h)
    (by have h := hquad_sg; dsimp only [r_max] at h; rw [hdelta_eq_Mmax] at h; exact h)
  rw [mglassoProbRecovery_iff] at hcor_unif
  have hthm3 := theorem_3_glasso_init htail hsampleN_lt
    (fun l ω ↦ isHermitian_sampleCovMat (n l) (X l) ω)
    (fun l ↦ aemeasurable_sampleCovMat_of_isSubGaussianPop hsubg l)
    hcont hmono hδ_pos hδ_bdd hbdd_n hsupp heig hIrrep hsig hlam_pos hmu_pos hmu_lt hpen_eq'
    (by have h := hquad_sg; dsimp only [r_max] at h; rw [hdelta_tail_eq] at h; exact h) Ωg
    (by have h := hmin_sig; rw [hdelta_tail_eq] at h; exact h)
    (by have h := hΩg; rw [hdelta_tail_eq] at h; exact h) Ωhat
    (fun ω hEq ↦ by rw [hEq]; exact hΩhat ω)
  have hrecon : ∀ ω, let Θhat := meanMat (Ωhat ω)
      let Γhat : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ := fun l ↦
        Matrix.of fun i j ↦ if Θhat i j = 0 then 0 else Ωhat ω l i j / Θhat i j
      (∀ i j, Θhat i j = 0 → ∀ l, Ωhat ω l i j = 0) ∧
      (∀ l, Ωhat ω l = Θhat ⊙ Γhat l) ∧
      IdentifiableHadamard Θhat Γhat ∧
      IsMinOn (fun p : Matrix (Fin 3) (Fin 3) ℝ × (Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) ↦
          mglassoPenObj (fun l ↦ sampleCovMat (n l) (X l) ω) lam mu p.1 p.2)
        {p | IdentifiableHadamard p.1 p.2 ∧
          (fun l ↦ p.1 ⊙ p.2 l) ∈ supNormSupportPosDefBall Ω₀ E (C₁ / d)}
        (Θhat, Γhat) := fun ω ↦ by
    obtain ⟨h1, h2, h3, _, h5⟩ := mglasso_hadamard_reconstruction_and_factored_isMinOn
      (fun l ↦ sampleCovMat (n l) (X l) ω) hsupp heig hsig (hΩhat ω).1 (hΩhat ω).2
    exact ⟨h1, h2, h3, h5⟩
  refine ⟨⟨(0, 2), by simp [E, witnessEdgeSet_def]⟩, witness_maxRowCard, hsupp, heig, hIrrep,
    hsig, hhet, hc_le, hr_small, hrep, hsampleN_lt, hn_exp, hsubg, hindep, by norm_num, htail,
    lam, mu, Ωhat, Ωg, hlam_pos, hmu_pos, hmu_lt, hpen_eq, ?_, ?_, hΩhat, hrecon, ?_, ?_, ?_⟩
  · exact (isGlassoInitFamily_iff _ _ _ _ _ _ _ _).mpr
      ⟨by rw [tailMaxDelta_def, ← hdelta_tail_eq]; exact hmin_sig,
       by rw [tailMaxDelta_def, ← hdelta_tail_eq]; exact hΩg⟩
  · exact (isMglassoInitSolver_iff _ _ _ _ _ _ _).mpr fun ω hEq ↦ by rw [hEq]; exact hΩhat ω
  · exact (hcor_unif.2 Ωhat hΩhat).1
  · have hcor2 := (hcor_unif.2 Ωhat hΩhat).2
    simp only [isMglassoRecovery_iff] at hcor2
    rw [show ((10 ^ 20 : ℕ) : ℝ) = (10 ^ 20 : ℝ) by norm_num] at hcor2
    refine le_trans (le_of_eq (by dsimp only [gamma]; norm_num))
      (hcor2.trans (measureReal_mono fun ω hω l ↦ ⟨(hω l).1, (hω l).2.1⟩))
  · have hthm3_2 := hthm3.2
    simp only [isMglassoRecovery_iff] at hthm3_2
    rw [← hdelta_tail_eq] at hthm3_2
    refine le_trans (le_of_eq (by dsimp only [gamma]; norm_num))
      (hthm3_2.trans (measureReal_mono fun ω hω l ↦ ⟨(hω l).1, (hω l).2.1⟩))

end JointNonVacuity

end Papers.arxiv_2607_23577
