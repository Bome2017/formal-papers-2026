module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenio Clerico, "Sequential testing of
   conditionally constrained hypotheses", arXiv:2606.06769 (v2),
   https://arxiv.org/abs/2606.06769v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_06769.MinimalCompleteDefs
public import Papers.arxiv_2606_06769.SymmetricMatrixHelpers

import Papers.arxiv_2606_06769.MinimalCompleteClass

/-!
# Base Infrastructure for Axial Concentration on the Sphere (`sec:examples`, `app:axial`)

Foundational definitions, sorted `3 × 3` symmetric spectral decomposition, orthonormal frame
completion on `𝕊²`, hypothesis characterization, domain/affine-span properties, and trace shift
invariance for the Section 6 axial concentration example (`arXiv:2606.06769v2`).
-/

public section

open Filter MeasureTheory Matrix Set
open scoped ENNReal

namespace Papers.arxiv_2606_06769

/-! ### Sphere, Feature Map, Constraint Set, and Parameterized E-Variables -/

section Definitions

/-- The unit 2-sphere `𝕊² ⊂ ℝ³`. -/
abbrev Sphere2 : Type := {x : Fin 3 → ℝ // Real.sqrt (x ⬝ᵥ x) = 1}

private lemma dotProduct_self_nonneg3 (x : Fin 3 → ℝ) : 0 ≤ x ⬝ᵥ x := by
  rw [dotProduct]
  exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

theorem sphere2_iff_dotProduct_self (x : Fin 3 → ℝ) :
    Real.sqrt (x ⬝ᵥ x) = 1 ↔ x ⬝ᵥ x = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Real.sqrt_one]⟩
  calc x ⬝ᵥ x = (Real.sqrt (x ⬝ᵥ x)) ^ 2 := (Real.sq_sqrt (dotProduct_self_nonneg3 x)).symm
    _ = 1 ^ 2 := by rw [h]
    _ = 1 := one_pow 2

@[simp]
theorem dotProduct_self_sphere2 (x : Sphere2) : x.1 ⬝ᵥ x.1 = 1 :=
  (sphere2_iff_dotProduct_self x.1).mp x.2

theorem trace_vecMulVec_sphere2 (x : Sphere2) : (Matrix.vecMulVec x.1 x.1).trace = 1 := by
  rw [Matrix.trace_vecMulVec, dotProduct_self_sphere2]

theorem standardBorelSpace_sphere2 : StandardBorelSpace Sphere2 := by
  have hcont : Continuous fun x : Fin 3 → ℝ ↦ Real.sqrt (x ⬝ᵥ x) := by
    refine Continuous.sqrt ?_
    simp only [dotProduct, Fin.sum_univ_three]
    fun_prop
  exact (isClosed_eq hcont continuous_const).measurableSet.standardBorel

/-- Feature map `Φ(x) = x xᵀ` vectorized in `ℝ⁶` via `symPack`. -/
noncomputable def axialPhi (x : Sphere2) : Fin (symDim 3) → ℝ :=
  symPack (Matrix.vecMulVec x.1 x.1)

theorem axialPhi_def :
    axialPhi = fun x : Sphere2 ↦ symPack (Matrix.vecMulVec x.1 x.1) := by rfl

theorem axialPhi_apply (x : Sphere2) :
    axialPhi x = symPack (Matrix.vecMulVec x.1 x.1) := by rfl

@[simp]
theorem symUnpack_axialPhi (x : Sphere2) : symUnpack (axialPhi x) = Matrix.vecMulVec x.1 x.1 :=
  symUnpack_symPack (isSymm_vecMulVec_self x.1)

@[fun_prop]
theorem measurable_axialPhi : Measurable axialPhi :=
  (measurable_symPack_vecMulVec 3).comp measurable_subtype_coe

/-- Second-moment constraint set `S = {M ⪰ 0 : Tr(M) = 1, M ⪯ ρ I_3}` packed in `ℝ⁶`. -/
def axialConstraintSet (ρ : ℝ) : Set (Fin (symDim 3) → ℝ) :=
  {v | (symUnpack v).PosSemidef ∧ (symUnpack v).trace = 1 ∧
    (ρ • (1 : Matrix (Fin 3) (Fin 3) ℝ) - symUnpack v).PosSemidef}

theorem mem_axialConstraintSet_iff (ρ : ℝ) (v : Fin (symDim 3) → ℝ) :
    v ∈ axialConstraintSet ρ ↔
      (symUnpack v).PosSemidef ∧ (symUnpack v).trace = 1 ∧
        (ρ • (1 : Matrix (Fin 3) (Fin 3) ℝ) - symUnpack v).PosSemidef :=
  Iff.rfl

theorem symPack_mem_axialConstraintSet_iff (ρ : ℝ) {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M.IsSymm) :
    symPack M ∈ axialConstraintSet ρ ↔
      M.PosSemidef ∧ M.trace = 1 ∧ (ρ • (1 : Matrix (Fin 3) (Fin 3) ℝ) - M).PosSemidef := by
  simp only [axialConstraintSet, Set.mem_ofPred_eq, symUnpack_symPack hM]

/-- Rank-one axial e-variable `e_{β, u}(x) = 1 + β ((u · x)² - ρ)` (`main.tex:383, 446`). -/
noncomputable def axialRankOneEVar (ρ β : ℝ) (u : Sphere2) (x : Sphere2) : ℝ≥0∞ :=
  ENNReal.ofReal (1 + β * ((u.1 ⬝ᵥ x.1) ^ 2 - ρ))

theorem axialRankOneEVar_apply (ρ β : ℝ) (u x : Sphere2) :
    axialRankOneEVar ρ β u x = ENNReal.ofReal (1 + β * ((u.1 ⬝ᵥ x.1) ^ 2 - ρ)) := by rfl

@[fun_prop]
theorem measurable_axialRankOneEVar (ρ β : ℝ) (u : Sphere2) :
    Measurable (axialRankOneEVar ρ β u) := by
  refine ENNReal.measurable_ofReal.comp ?_
  have hdot : Measurable fun x : Sphere2 ↦ u.1 ⬝ᵥ x.1 := by
    simp only [dotProduct, Fin.sum_univ_three]
    refine Measurable.add (Measurable.add ?_ ?_) ?_ <;>
      exact measurable_const.mul ((measurable_pi_apply _).comp measurable_subtype_coe)
  exact measurable_const.add (measurable_const.mul ((hdot.pow_const 2).sub measurable_const))

/-- Rank-two axial e-variable
`e_{β, γ, u, v}(x) = 1 + β ((u · x)² - ρ) + γ ((v · x)² - ρ)` (`main.tex:390, 463`). -/
noncomputable def axialRankTwoEVar (ρ β γ : ℝ) (u v : Sphere2) (x : Sphere2) : ℝ≥0∞ :=
  ENNReal.ofReal (1 + β * ((u.1 ⬝ᵥ x.1) ^ 2 - ρ) + γ * ((v.1 ⬝ᵥ x.1) ^ 2 - ρ))

theorem axialRankTwoEVar_apply (ρ β γ : ℝ) (u v x : Sphere2) :
    axialRankTwoEVar ρ β γ u v x =
      ENNReal.ofReal (1 + β * ((u.1 ⬝ᵥ x.1) ^ 2 - ρ) + γ * ((v.1 ⬝ᵥ x.1) ^ 2 - ρ)) := by rfl

@[fun_prop]
theorem measurable_axialRankTwoEVar (ρ β γ : ℝ) (u v : Sphere2) :
    Measurable (axialRankTwoEVar ρ β γ u v) := by
  refine ENNReal.measurable_ofReal.comp ?_
  have hdot (w : Sphere2) : Measurable fun x : Sphere2 ↦ w.1 ⬝ᵥ x.1 := by
    simp only [dotProduct, Fin.sum_univ_three]
    refine Measurable.add (Measurable.add ?_ ?_) ?_ <;>
      exact measurable_const.mul ((measurable_pi_apply _).comp measurable_subtype_coe)
  exact (measurable_const.add
      (measurable_const.mul (((hdot u).pow_const 2).sub measurable_const))).add
    (measurable_const.mul (((hdot v).pow_const 2).sub measurable_const))

end Definitions

/-! ### Euclidean, Orthonormal Frame, and Trace-Product Helpers -/

section FrameHelpers

private lemma abs_dotProduct_le_sqrt3 (u v : Fin 3 → ℝ) :
    |u ⬝ᵥ v| ≤ Real.sqrt (u ⬝ᵥ u) * Real.sqrt (v ⬝ᵥ v) := by
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (dotProduct_self_nonneg3 u)]
  exact Real.sqrt_le_sqrt (by simpa only [dotProduct, sq] using
    Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3)) u v)

theorem dotProduct_sq_le_sphere2 (u x : Sphere2) : (u.1 ⬝ᵥ x.1) ^ 2 ≤ 1 := by
  have habs := abs_dotProduct_le_sqrt3 u.1 x.1
  rw [u.2, x.2, mul_one] at habs
  nlinarith [sq_abs (u.1 ⬝ᵥ x.1), abs_nonneg (u.1 ⬝ᵥ x.1)]

private lemma vecMulVec_mulVec (u x : Fin 3 → ℝ) :
    Matrix.vecMulVec u u *ᵥ x = (u ⬝ᵥ x) • u := by
  ext i
  simp [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Finset.mul_sum, mul_comm, mul_left_comm]

private lemma dotProduct_vecMulVec_mulVec (u x : Fin 3 → ℝ) :
    x ⬝ᵥ (Matrix.vecMulVec u u *ᵥ x) = (u ⬝ᵥ x) ^ 2 := by
  rw [vecMulVec_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_comm x u, sq]

private lemma trace_vecMulVec_mul3 (u : Fin 3 → ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    (Matrix.vecMulVec u u * M).trace = u ⬝ᵥ (M *ᵥ u) := by
  rw [Matrix.trace_mul_comm]
  have h : M * Matrix.vecMulVec u u = Matrix.vecMulVec (M *ᵥ u) u := by
    ext i k
    simp [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.sum_mul,
      mul_assoc]
  rw [h, Matrix.trace_vecMulVec, dotProduct_comm]

private def cross3 (x y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 1 * y 2 - x 2 * y 1, x 2 * y 0 - x 0 * y 2, x 0 * y 1 - x 1 * y 0]

private lemma dotProduct_cross3_left (x y : Fin 3 → ℝ) : x ⬝ᵥ cross3 x y = 0 := by
  simp only [cross3, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

private lemma dotProduct_cross3_right (x y : Fin 3 → ℝ) : y ⬝ᵥ cross3 x y = 0 := by
  simp only [cross3, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

private lemma dotProduct_cross3_self (x y : Fin 3 → ℝ) :
    cross3 x y ⬝ᵥ cross3 x y = (x ⬝ᵥ x) * (y ⬝ᵥ y) - (x ⬝ᵥ y) ^ 2 := by
  simp only [cross3, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem extend_orthonormal_pair {u v : Sphere2} (huv : u.1 ⬝ᵥ v.1 = 0) :
    ∃ w : Sphere2, u.1 ⬝ᵥ w.1 = 0 ∧ v.1 ⬝ᵥ w.1 = 0 := by
  let w0 : Fin 3 → ℝ := cross3 u.1 v.1
  have hw0 : w0 ⬝ᵥ w0 = 1 := by
    rw [dotProduct_cross3_self, dotProduct_self_sphere2 u, dotProduct_self_sphere2 v, huv]
    ring
  exact ⟨⟨w0, (sphere2_iff_dotProduct_self w0).mpr hw0⟩,
    dotProduct_cross3_left u.1 v.1, dotProduct_cross3_right u.1 v.1⟩

theorem extend_orthonormal_single (u : Sphere2) :
    ∃ v w : Sphere2, u.1 ⬝ᵥ v.1 = 0 ∧ u.1 ⬝ᵥ w.1 = 0 ∧ v.1 ⬝ᵥ w.1 = 0 := by
  have hsum : (u.1 0) ^ 2 + (u.1 1) ^ 2 + (u.1 2) ^ 2 = 1 := by
    have h := dotProduct_self_sphere2 u
    simp only [dotProduct, Fin.sum_univ_three, ← sq] at h
    exact h
  let y : Fin 3 → ℝ := if (u.1 0) ^ 2 < 1 / 2 then ![1, 0, 0] else ![0, 1, 0]
  have hy_norm : y ⬝ᵥ y = 1 := by
    dsimp [y]; split_ifs <;> simp [dotProduct, Fin.sum_univ_three]
  have huy_sq : (u.1 ⬝ᵥ y) ^ 2 ≤ 1 / 2 := by
    dsimp [y]; split_ifs with h
    · simpa [dotProduct, Fin.sum_univ_three] using h.le
    · have h0 : 1 / 2 ≤ (u.1 0) ^ 2 := not_lt.mp h
      have h1 : (u.1 1) ^ 2 ≤ 1 / 2 := by nlinarith [sq_nonneg (u.1 2)]
      simpa [dotProduct, Fin.sum_univ_three] using h1
  let v0 : Fin 3 → ℝ := cross3 u.1 y
  have hv0_pos : 0 < v0 ⬝ᵥ v0 := by
    rw [dotProduct_cross3_self, dotProduct_self_sphere2 u, hy_norm, one_mul]; linarith
  let r : ℝ := Real.sqrt (v0 ⬝ᵥ v0)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hv0_pos
  have hv_norm : (r⁻¹ • v0) ⬝ᵥ (r⁻¹ • v0) = 1 := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      show v0 ⬝ᵥ v0 = r ^ 2 from (Real.sq_sqrt hv0_pos.le).symm]
    field_simp [hr_pos.ne']
  let v : Sphere2 := ⟨r⁻¹ • v0, (sphere2_iff_dotProduct_self _).mpr hv_norm⟩
  have huv : u.1 ⬝ᵥ v.1 = 0 := by
    change u.1 ⬝ᵥ (r⁻¹ • cross3 u.1 y) = 0
    rw [dotProduct_smul, dotProduct_cross3_left, smul_zero]
  obtain ⟨w, huw, hvw⟩ := extend_orthonormal_pair huv
  exact ⟨v, w, huv, huw, hvw⟩

theorem orthonormal_triple_of_pairwise {u₀ u₁ u₂ : Sphere2}
    (h01 : u₀.1 ⬝ᵥ u₁.1 = 0) (h02 : u₀.1 ⬝ᵥ u₂.1 = 0) (h12 : u₁.1 ⬝ᵥ u₂.1 = 0) :
    ∀ i j : Fin 3, i ≠ j → (![u₀, u₁, u₂] i).1 ⬝ᵥ (![u₀, u₁, u₂] j).1 = 0 := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact h01
  · exact h02
  · rw [dotProduct_comm]; exact h01
  · exact absurd rfl hij
  · exact h12
  · rw [dotProduct_comm]; exact h02
  · rw [dotProduct_comm]; exact h12
  · exact absurd rfl hij

theorem sum_vecMulVec_eq_one_of_orthonormal {u : Fin 3 → Sphere2}
    (horth : ∀ i j : Fin 3, i ≠ j → (u i).1 ⬝ᵥ (u j).1 = 0) :
    ∑ i : Fin 3, Matrix.vecMulVec (u i).1 (u i).1 = 1 := by
  let U : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ (u j).1 i
  have hUtU : Uᵀ * U = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hdot : (∑ k : Fin 3, Uᵀ i k * U k j) = (u i).1 ⬝ᵥ (u j).1 := by simp [U, dotProduct]
    rw [hdot]
    split_ifs with hij
    · subst hij; exact dotProduct_self_sphere2 (u i)
    · exact horth i j hij
  have hUUt : U * Uᵀ = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin 3))).mp hUtU
  ext r s
  have hrs := congrFun (congrFun hUUt r) s
  simpa [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.sum_apply,
    Matrix.vecMulVec_apply] using hrs

theorem sum_sq_dotProduct_eq_one_of_orthonormal {u : Fin 3 → Sphere2}
    (horth : ∀ i j : Fin 3, i ≠ j → (u i).1 ⬝ᵥ (u j).1 = 0) (x : Sphere2) :
    ((u 0).1 ⬝ᵥ x.1) ^ 2 + ((u 1).1 ⬝ᵥ x.1) ^ 2 + ((u 2).1 ⬝ᵥ x.1) ^ 2 = 1 := by
  have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ x.1 ⬝ᵥ (M *ᵥ x.1))
    (sum_vecMulVec_eq_one_of_orthonormal horth)
  rw [Fin.sum_univ_three, Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add, dotProduct_add,
    dotProduct_vecMulVec_mulVec, dotProduct_vecMulVec_mulVec, dotProduct_vecMulVec_mulVec,
    Matrix.one_mulVec, dotProduct_self_sphere2] at h
  exact h

theorem vector_eq_sum_orthonormal {u : Fin 3 → Sphere2}
    (horth : ∀ i j : Fin 3, i ≠ j → (u i).1 ⬝ᵥ (u j).1 = 0) (x : Fin 3 → ℝ) :
    x = ((u 0).1 ⬝ᵥ x) • (u 0).1 + ((u 1).1 ⬝ᵥ x) • (u 1).1 + ((u 2).1 ⬝ᵥ x) • (u 2).1 := by
  have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M *ᵥ x)
    (sum_vecMulVec_eq_one_of_orthonormal horth)
  rw [Fin.sum_univ_three, Matrix.add_mulVec, Matrix.add_mulVec, vecMulVec_mulVec, vecMulVec_mulVec,
    vecMulVec_mulVec, Matrix.one_mulVec] at h
  exact h.symm

theorem sum_dotProduct_mulVec_orthonormal {u : Fin 3 → Sphere2}
    (horth : ∀ i j : Fin 3, i ≠ j → (u i).1 ⬝ᵥ (u j).1 = 0) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    (u 0).1 ⬝ᵥ (M *ᵥ (u 0).1) + (u 1).1 ⬝ᵥ (M *ᵥ (u 1).1) + (u 2).1 ⬝ᵥ (M *ᵥ (u 2).1) =
      M.trace := by
  have h := congrArg (fun X : Matrix (Fin 3) (Fin 3) ℝ ↦ (X * M).trace)
    (sum_vecMulVec_eq_one_of_orthonormal horth)
  rw [Fin.sum_univ_three, Matrix.add_mul, Matrix.add_mul, Matrix.trace_add, Matrix.trace_add,
    trace_vecMulVec_mul3, trace_vecMulVec_mul3, trace_vecMulVec_mul3, Matrix.one_mul] at h
  exact h

theorem symPack_dotProduct_axialPhi {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm)
    (x : Sphere2) : symPack A ⬝ᵥ axialPhi x = x.1 ⬝ᵥ (A *ᵥ x.1) :=
  symPack_vecMulVec_dotProduct_symPack hA x.1

private lemma symPack_one_dotProduct_of_trace_one {v : Fin (symDim 3) → ℝ}
    (hv : (symUnpack v).trace = 1) : symPack (1 : Matrix (Fin 3) (Fin 3) ℝ) ⬝ᵥ v = 1 := by
  calc symPack (1 : Matrix (Fin 3) (Fin 3) ℝ) ⬝ᵥ v
      = symPack (1 : Matrix (Fin 3) (Fin 3) ℝ) ⬝ᵥ symPack (symUnpack v) := by rw [symPack_symUnpack]
    _ = ((1 : Matrix (Fin 3) (Fin 3) ℝ) * symUnpack v).trace :=
        symPack_dotProduct_symPack Matrix.isSymm_one (isSymm_symUnpack v)
    _ = (symUnpack v).trace := by rw [Matrix.one_mul]
    _ = 1 := hv

private lemma integrable_axialPhi_of_prob (P : Measure Sphere2) [IsProbabilityMeasure P] :
    Integrable axialPhi P := by
  refine Integrable.of_bound measurable_axialPhi.aestronglyMeasurable (Real.sqrt 2) ?_
  refine Eventually.of_forall fun x ↦ ?_
  rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg 2)]
  intro k
  rw [axialPhi_apply, symPack_apply]
  set p := (symIdxEquiv 3).symm k
  have hcoord (i : Fin 3) : |x.1 i| ≤ 1 := by
    have hsq : (x.1 i) ^ 2 ≤ x.1 ⬝ᵥ x.1 := by
      rw [dotProduct, sq]
      exact Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (x.1 j)) (Finset.mem_univ i)
    rw [dotProduct_self_sphere2] at hsq
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hmul : |x.1 p.1.1| * |x.1 p.1.2| ≤ 1 := by
    nlinarith [abs_nonneg (x.1 p.1.1), abs_nonneg (x.1 p.1.2), hcoord p.1.1, hcoord p.1.2]
  dsimp only
  split_ifs
  · simp only [Real.norm_eq_abs, Matrix.vecMulVec_apply, abs_mul]
    have h1 : |x.1 p.1.1| * |x.1 p.1.1| ≤ 1 := by
      nlinarith [abs_nonneg (x.1 p.1.1), hcoord p.1.1]
    exact h1.trans (Real.le_sqrt_of_sq_le (by norm_num : (1 : ℝ) ^ 2 ≤ 2))
  · simp only [Real.norm_eq_abs, Matrix.vecMulVec_apply, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg 2)]
    calc Real.sqrt 2 * (|x.1 p.1.1| * |x.1 p.1.2|)
        ≤ Real.sqrt 2 * 1 := mul_le_mul_of_nonneg_left hmul (Real.sqrt_nonneg 2)
      _ = Real.sqrt 2 := mul_one _

private lemma integrable_dotProduct_sq_of_prob (P : Measure Sphere2) [IsProbabilityMeasure P]
    (u : Sphere2) : Integrable (fun x : Sphere2 ↦ (u.1 ⬝ᵥ x.1) ^ 2) P := by
  have hmeas : Measurable fun x : Sphere2 ↦ (u.1 ⬝ᵥ x.1) ^ 2 := by
    have hdot : Measurable fun x : Sphere2 ↦ u.1 ⬝ᵥ x.1 := by
      simp only [dotProduct, Fin.sum_univ_three]
      refine Measurable.add (Measurable.add ?_ ?_) ?_ <;>
        exact measurable_const.mul ((measurable_pi_apply _).comp measurable_subtype_coe)
    exact hdot.pow_const 2
  refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact dotProduct_sq_le_sphere2 u x

private noncomputable def frameUniformMeasure (u : Fin 3 → Sphere2) : Measure Sphere2 :=
  Measure.sum fun i : Fin 3 ↦ ENNReal.ofReal (1 / 3 : ℝ) • Measure.dirac (u i)

end FrameHelpers

/-! ### Sorted Spectral Decomposition for `3 × 3` Real Symmetric Matrices -/

section SortedSpectrum

private lemma exists_perm_desc (f : Fin 3 → ℝ) :
    ∃ σ : Equiv.Perm (Fin 3), f (σ 2) ≤ f (σ 1) ∧ f (σ 1) ≤ f (σ 0) := by
  let σ₁ : Equiv.Perm (Fin 3) := if f 0 < f 1 then Equiv.swap 0 1 else 1
  have h01 : f (σ₁ 1) ≤ f (σ₁ 0) := by
    dsimp [σ₁]; split_ifs with h
    · simp only [Equiv.swap_apply_right, Equiv.swap_apply_left]; exact h.le
    · simp only [Equiv.Perm.one_apply]; exact not_lt.mp h
  let g := f ∘ σ₁
  by_cases h21 : g 2 ≤ g 1
  · exact ⟨σ₁, h21, h01⟩
  · have h12_0 : Equiv.swap (1 : Fin 3) 2 0 = 0 :=
      Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
    have h01_2 : Equiv.swap (0 : Fin 3) 1 2 = 2 :=
      Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
    by_cases h20 : g 2 ≤ g 0
    · refine ⟨σ₁ * Equiv.swap 1 2, ?_, ?_⟩
      · change g (Equiv.swap 1 2 2) ≤ g (Equiv.swap 1 2 1)
        simpa only [Equiv.swap_apply_right, Equiv.swap_apply_left] using (not_le.mp h21).le
      · change g (Equiv.swap 1 2 1) ≤ g (Equiv.swap 1 2 0)
        rw [Equiv.swap_apply_left, h12_0]; exact h20
    · refine ⟨σ₁ * Equiv.swap 1 2 * Equiv.swap 0 1, ?_, ?_⟩
      · change g (Equiv.swap 1 2 (Equiv.swap 0 1 2)) ≤ g (Equiv.swap 1 2 (Equiv.swap 0 1 1))
        rw [h01_2, Equiv.swap_apply_right, Equiv.swap_apply_right, h12_0]; exact h01
      · change g (Equiv.swap 1 2 (Equiv.swap 0 1 1)) ≤ g (Equiv.swap 1 2 (Equiv.swap 0 1 0))
        rw [Equiv.swap_apply_right, Equiv.swap_apply_left, h12_0, Equiv.swap_apply_left]
        exact (not_le.mp h20).le

private noncomputable def sym3EigPerm {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm) :
    Equiv.Perm (Fin 3) :=
  Classical.choose (exists_perm_desc (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues)

/-- Descending eigenvalues `a₁ ≥ a₂ ≥ a₃` of a `3 × 3` real symmetric matrix `A`. -/
noncomputable def sym3EigDesc {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm) (i : Fin 3) : ℝ :=
  (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues (sym3EigPerm hA i)

/-- Corresponding orthonormal eigenvectors `u₁, u₂, u₃ ∈ 𝕊²` of `A`. -/
noncomputable def sym3EigVec {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm) (i : Fin 3) : Sphere2 :=
  ⟨⇑((Matrix.isHermitian_iff_isSymm.mpr hA).eigenvectorBasis (sym3EigPerm hA i)), by
    rw [dotProduct_eigenvectorBasis_self hA, Real.sqrt_one]⟩

theorem sym3EigDesc_two_le_one {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm) :
    sym3EigDesc hA 2 ≤ sym3EigDesc hA 1 :=
  (Classical.choose_spec
    (exists_perm_desc (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues)).1

theorem sym3EigDesc_one_le_zero {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm) :
    sym3EigDesc hA 1 ≤ sym3EigDesc hA 0 :=
  (Classical.choose_spec
    (exists_perm_desc (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues)).2

theorem sym3EigDesc_antitone {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm) :
    Antitone (sym3EigDesc hA) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all only [Fin.isValue, Fin.reduceFinMk, le_refl,
    sym3EigDesc_one_le_zero hA, sym3EigDesc_two_le_one hA,
    (sym3EigDesc_two_le_one hA).trans (sym3EigDesc_one_le_zero hA)] <;>
    omega

theorem sym3EigVec_dotProduct_self {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm) (i : Fin 3) :
    (sym3EigVec hA i).1 ⬝ᵥ (sym3EigVec hA i).1 = 1 :=
  dotProduct_self_sphere2 (sym3EigVec hA i)

theorem sym3EigVec_dotProduct_eq_zero_of_ne {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm)
    {i j : Fin 3} (hij : i ≠ j) :
    (sym3EigVec hA i).1 ⬝ᵥ (sym3EigVec hA j).1 = 0 :=
  dotProduct_eigenvectorBasis_eq_zero_of_ne hA ((sym3EigPerm hA).injective.ne hij)

theorem sum_sym3EigVec_vecMulVec {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm) :
    ∑ i : Fin 3, Matrix.vecMulVec (sym3EigVec hA i).1 (sym3EigVec hA i).1 = 1 := by
  rw [← sum_eigenvectorBasis_vecMulVec hA]
  exact Fintype.sum_equiv (sym3EigPerm hA)
    (fun i : Fin 3 ↦ Matrix.vecMulVec (sym3EigVec hA i).1 (sym3EigVec hA i).1)
    (fun i : Fin 3 ↦ Matrix.vecMulVec
      ⇑((Matrix.isHermitian_iff_isSymm.mpr hA).eigenvectorBasis i)
      ⇑((Matrix.isHermitian_iff_isSymm.mpr hA).eigenvectorBasis i))
    fun _ ↦ rfl

theorem eq_sum_sym3EigDesc_vecMulVec {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm) :
    A = sym3EigDesc hA 0 • Matrix.vecMulVec (sym3EigVec hA 0).1 (sym3EigVec hA 0).1 +
      sym3EigDesc hA 1 • Matrix.vecMulVec (sym3EigVec hA 1).1 (sym3EigVec hA 1).1 +
      sym3EigDesc hA 2 • Matrix.vecMulVec (sym3EigVec hA 2).1 (sym3EigVec hA 2).1 := by
  conv_lhs => rw [eq_sum_eigenvalues_vecMulVec hA]
  have hsum := Fintype.sum_equiv (sym3EigPerm hA)
    (fun i : Fin 3 ↦ sym3EigDesc hA i • Matrix.vecMulVec (sym3EigVec hA i).1 (sym3EigVec hA i).1)
    (fun i : Fin 3 ↦ (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i •
      Matrix.vecMulVec ⇑((Matrix.isHermitian_iff_isSymm.mpr hA).eigenvectorBasis i)
        ⇑((Matrix.isHermitian_iff_isSymm.mpr hA).eigenvectorBasis i))
    fun _ ↦ rfl
  rw [← hsum, Fin.sum_univ_three, add_assoc]

theorem eq_smul_one_add_sub_sym3EigDesc {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm) :
    A = sym3EigDesc hA 1 • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
      (sym3EigDesc hA 0 - sym3EigDesc hA 1) •
        Matrix.vecMulVec (sym3EigVec hA 0).1 (sym3EigVec hA 0).1 -
      (sym3EigDesc hA 1 - sym3EigDesc hA 2) •
        Matrix.vecMulVec (sym3EigVec hA 2).1 (sym3EigVec hA 2).1 := by
  have hone : (1 : Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.vecMulVec (sym3EigVec hA 0).1 (sym3EigVec hA 0).1 +
        Matrix.vecMulVec (sym3EigVec hA 1).1 (sym3EigVec hA 1).1 +
        Matrix.vecMulVec (sym3EigVec hA 2).1 (sym3EigVec hA 2).1 := by
    rw [← sum_sym3EigVec_vecMulVec hA, Fin.sum_univ_three, add_assoc]
  conv_lhs => rw [eq_sum_sym3EigDesc_vecMulVec hA]
  rw [hone]; ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring

theorem trace_mul_eq_sum_sym3EigDesc {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm)
    (M : Matrix (Fin 3) (Fin 3) ℝ) :
    (A * M).trace =
      sym3EigDesc hA 0 * ((sym3EigVec hA 0).1 ⬝ᵥ M *ᵥ (sym3EigVec hA 0).1) +
      sym3EigDesc hA 1 * ((sym3EigVec hA 1).1 ⬝ᵥ M *ᵥ (sym3EigVec hA 1).1) +
      sym3EigDesc hA 2 * ((sym3EigVec hA 2).1 ⬝ᵥ M *ᵥ (sym3EigVec hA 2).1) := by
  have hsum := Fintype.sum_equiv (sym3EigPerm hA)
    (fun i : Fin 3 ↦ sym3EigDesc hA i * ((sym3EigVec hA i).1 ⬝ᵥ M *ᵥ (sym3EigVec hA i).1))
    (fun i : Fin 3 ↦ (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i *
      (⇑((Matrix.isHermitian_iff_isSymm.mpr hA).eigenvectorBasis i) ⬝ᵥ
        M *ᵥ ⇑((Matrix.isHermitian_iff_isSymm.mpr hA).eigenvectorBasis i)))
    fun _ ↦ rfl
  rw [trace_mul_eq_sum_eigenvalues hA, ← hsum, Fin.sum_univ_three, add_assoc]

theorem trace_eq_sum_sym3EigDesc {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm) :
    A.trace = sym3EigDesc hA 0 + sym3EigDesc hA 1 + sym3EigDesc hA 2 := by
  have h := trace_mul_eq_sum_sym3EigDesc hA 1
  simp only [Matrix.one_mulVec, sym3EigVec_dotProduct_self, mul_one] at h
  exact h

end SortedSpectrum

/-! ### Convexity, Hypothesis Equivalence, Domain, Affine Span, and Shift Invariance -/

section DomainAndShift

/-- The constraint set `S = {M ⪰ 0 : Tr(M) = 1, M ⪯ ρ I_3}` is convex (`main.tex:374`). -/
theorem axialConstraintSet_convex (ρ : ℝ) : Convex ℝ (axialConstraintSet ρ) := by
  intro u hu v hv a b ha hb hab
  refine ⟨?_, ?_, ?_⟩
  · rw [symUnpack_add, symUnpack_smul, symUnpack_smul]
    exact (hu.1.smul ha).add (hv.1.smul hb)
  · rw [symUnpack_add, symUnpack_smul, symUnpack_smul, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_smul, smul_eq_mul, smul_eq_mul, hu.2.1, hv.2.1]
    linarith
  · rw [symUnpack_add, symUnpack_smul, symUnpack_smul]
    have hdecomp : ρ • (1 : Matrix (Fin 3) (Fin 3) ℝ) - (a • symUnpack u + b • symUnpack v) =
        a • (ρ • (1 : Matrix (Fin 3) (Fin 3) ℝ) - symUnpack u) +
          b • (ρ • (1 : Matrix (Fin 3) (Fin 3) ℝ) - symUnpack v) := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      calc ρ * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j - (a * symUnpack u i j + b * symUnpack v i j)
          = (a + b) * (ρ * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) -
              (a * symUnpack u i j + b * symUnpack v i j) := by rw [hab, one_mul]
        _ = a * (ρ * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j - symUnpack u i j) +
              b * (ρ * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j - symUnpack v i j) := by ring
    rw [hdecomp]
    exact (hu.2.2.smul ha).add (hv.2.2.smul hb)

/-- Equivalence between `P ∈ ℋ_{Φ, S}` and `∀ u ∈ 𝕊², E_P[(u · X)²] ≤ ρ`
(`main.tex:415-416`). -/
theorem axial_mem_singleHyp_iff (ρ : ℝ) (P : Measure Sphere2) :
    P ∈ singleHyp axialPhi (axialConstraintSet ρ) ↔
      IsProbabilityMeasure P ∧ ∀ u : Sphere2, ∫ x : Sphere2, (u.1 ⬝ᵥ x.1) ^ 2 ∂P ≤ ρ := by
  constructor
  · intro hP
    obtain ⟨hP_prob, hP_int, hP_S⟩ := mem_singleHyp_iff.mp hP
    refine ⟨hP_prob, fun u ↦ ?_⟩
    let L : (Fin (symDim 3) → ℝ) →L[ℝ] ℝ :=
      { toFun := fun v ↦ v ⬝ᵥ axialPhi u
        map_add' := fun a b ↦ add_dotProduct a b (axialPhi u)
        map_smul' := fun c a ↦ by simp only [smul_dotProduct, smul_eq_mul, RingHom.id_apply]
        cont := by simp only [dotProduct]; fun_prop }
    have heval (x : Sphere2) : (u.1 ⬝ᵥ x.1) ^ 2 = L (axialPhi x) := by
      change _ = axialPhi x ⬝ᵥ axialPhi u
      rw [axialPhi_apply, axialPhi_apply, symPack_vecMulVec_dotProduct_symPack
        (isSymm_vecMulVec_self x.1) u.1, dotProduct_vecMulVec_mulVec, dotProduct_comm x.1 u.1]
    have hint_eq : ∫ x : Sphere2, (u.1 ⬝ᵥ x.1) ^ 2 ∂P =
        u.1 ⬝ᵥ (symUnpack (∫ x, axialPhi x ∂P) *ᵥ u.1) := by
      rw [← dotProduct_symPack_vecMulVec, ← axialPhi_apply u]
      change ∫ x : Sphere2, (u.1 ⬝ᵥ x.1) ^ 2 ∂P = L (∫ x, axialPhi x ∂P)
      rw [← L.integral_comp_comm hP_int]
      exact integral_congr_ae (Eventually.of_forall heval)
    rw [hint_eq]
    have hle := (posSemidef_le_smul_one_iff (isSymm_symUnpack _)).mp hP_S.2.2 u.1
    simpa only [dotProduct_self_sphere2, mul_one] using hle
  · rintro ⟨hP_prob, hbound⟩
    have hP_int : Integrable axialPhi P := integrable_axialPhi_of_prob P
    refine mem_singleHyp_iff.mpr ⟨hP_prob, hP_int, ?_⟩
    let M : Matrix (Fin 3) (Fin 3) ℝ := symUnpack (∫ x, axialPhi x ∂P)
    have hM_symm : M.IsSymm := isSymm_symUnpack _
    have hquad (w : Fin 3 → ℝ) : w ⬝ᵥ (M *ᵥ w) = ∫ x : Sphere2, (w ⬝ᵥ x.1) ^ 2 ∂P := by
      let Lw : (Fin (symDim 3) → ℝ) →L[ℝ] ℝ :=
        { toFun := fun v ↦ v ⬝ᵥ symPack (Matrix.vecMulVec w w)
          map_add' := fun a b ↦ add_dotProduct a b _
          map_smul' := fun c a ↦ by simp only [smul_dotProduct, smul_eq_mul, RingHom.id_apply]
          cont := by simp only [dotProduct]; fun_prop }
      have heval (x : Sphere2) : Lw (axialPhi x) = (w ⬝ᵥ x.1) ^ 2 := by
        change axialPhi x ⬝ᵥ symPack (Matrix.vecMulVec w w) = _
        rw [axialPhi_apply, symPack_vecMulVec_dotProduct_symPack (isSymm_vecMulVec_self x.1) w,
          dotProduct_vecMulVec_mulVec, dotProduct_comm x.1 w]
      change w ⬝ᵥ (symUnpack (∫ x, axialPhi x ∂P) *ᵥ w) = _
      rw [← dotProduct_symPack_vecMulVec]
      change Lw (∫ x, axialPhi x ∂P) = _
      rw [← Lw.integral_comp_comm hP_int]
      exact integral_congr_ae (Eventually.of_forall heval)
    have hM_psd : M.PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨Matrix.isHermitian_iff_isSymm.mpr hM_symm, fun w ↦ ?_⟩
      simpa only [star_trivial, hquad w] using
        integral_nonneg (fun x : Sphere2 ↦ sq_nonneg (w ⬝ᵥ x.1))
    have hM_tr : M.trace = 1 := by
      let Ltr : (Fin (symDim 3) → ℝ) →L[ℝ] ℝ :=
        { toFun := fun v ↦ v ⬝ᵥ symPack (1 : Matrix (Fin 3) (Fin 3) ℝ)
          map_add' := fun a b ↦ add_dotProduct a b _
          map_smul' := fun c a ↦ by simp only [smul_dotProduct, smul_eq_mul, RingHom.id_apply]
          cont := by simp only [dotProduct]; fun_prop }
      have heval (x : Sphere2) : Ltr (axialPhi x) = 1 := by
        change axialPhi x ⬝ᵥ symPack (1 : Matrix (Fin 3) (Fin 3) ℝ) = 1
        rw [axialPhi_apply, symPack_dotProduct_symPack (isSymm_vecMulVec_self x.1)
          Matrix.isSymm_one, Matrix.mul_one, trace_vecMulVec_sphere2]
      calc M.trace = (M * (1 : Matrix (Fin 3) (Fin 3) ℝ)).trace := by rw [Matrix.mul_one]
        _ = (symPack M) ⬝ᵥ symPack (1 : Matrix (Fin 3) (Fin 3) ℝ) :=
            (symPack_dotProduct_symPack hM_symm Matrix.isSymm_one).symm
        _ = Ltr (∫ x, axialPhi x ∂P) := by
            change symPack (symUnpack (∫ x, axialPhi x ∂P)) ⬝ᵥ symPack 1 = _
            rw [symPack_symUnpack]; rfl
        _ = ∫ x : Sphere2, Ltr (axialPhi x) ∂P := (Ltr.integral_comp_comm hP_int).symm
        _ = ∫ _ : Sphere2, (1 : ℝ) ∂P := integral_congr_ae (Eventually.of_forall heval)
        _ = 1 := by simp [integral_const, measureReal_def]
    have hM_le : (ρ • (1 : Matrix (Fin 3) (Fin 3) ℝ) - M).PosSemidef := by
      rw [posSemidef_le_smul_one_iff hM_symm]
      intro w
      by_cases hw : w = 0
      · simp [hw]
      · have hpos : 0 < w ⬝ᵥ w := by
          refine lt_of_le_of_ne (dotProduct_self_nonneg3 w) (Ne.symm fun h0 ↦ hw ?_)
          ext i; rw [dotProduct] at h0
          exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
            mul_self_nonneg (w j)).mp h0 i (Finset.mem_univ i))
        let r : ℝ := Real.sqrt (w ⬝ᵥ w)
        have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
        have hu_norm : (r⁻¹ • w) ⬝ᵥ (r⁻¹ • w) = 1 := by
          rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
            show w ⬝ᵥ w = r ^ 2 from (Real.sq_sqrt hpos.le).symm]
          field_simp [hr_pos.ne']
        let u : Sphere2 := ⟨r⁻¹ • w, (sphere2_iff_dotProduct_self _).mpr hu_norm⟩
        have hw_eq : w = r • u.1 := by simp [u, smul_smul, mul_inv_cancel₀ hr_pos.ne']
        have hu_bound := hbound u
        rw [← hquad u.1] at hu_bound
        calc w ⬝ᵥ (M *ᵥ w) = r ^ 2 * (u.1 ⬝ᵥ (M *ᵥ u.1)) := by
              rw [hw_eq, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
                smul_eq_mul, ← mul_assoc, ← sq]
          _ ≤ r ^ 2 * ρ := mul_le_mul_of_nonneg_left hu_bound (sq_nonneg r)
          _ = ρ * (w ⬝ᵥ w) := by
              rw [mul_comm (r ^ 2) ρ, show r ^ 2 = w ⬝ᵥ w from Real.sq_sqrt hpos.le]
    exact ⟨hM_psd, hM_tr, hM_le⟩

/-- For `ρ < 1 / 3`, the single-step hypothesis `ℋ_{Φ, S}` is empty (`main.tex:415`). -/
theorem axial_singleHyp_eq_empty_of_lt {ρ : ℝ} (hρ : ρ < 1 / 3) :
    singleHyp axialPhi (axialConstraintSet ρ) = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun P hP ↦ ?_
  have hS := (mem_singleHyp_iff.mp hP).2.2
  have hnonneg : 0 ≤ (ρ • (1 : Matrix (Fin 3) (Fin 3) ℝ) -
      symUnpack (∫ x, axialPhi x ∂P)).trace := hS.2.2.trace_nonneg
  rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
    Nat.cast_ofNat, hS.2.1] at hnonneg
  linarith

/-- For `ρ ≥ 1`, every probability measure on `𝕊²` belongs to `ℋ_{Φ, S}` (`main.tex:415`). -/
theorem axial_singleHyp_eq_univ_of_ge {ρ : ℝ} (hρ : 1 ≤ ρ) {P : Measure Sphere2}
    [IsProbabilityMeasure P] :
    P ∈ singleHyp axialPhi (axialConstraintSet ρ) := by
  refine (axial_mem_singleHyp_iff ρ P).mpr ⟨inferInstance, fun u ↦ ?_⟩
  have hle : ∫ x : Sphere2, (u.1 ⬝ᵥ x.1) ^ 2 ∂P ≤ ∫ _ : Sphere2, (1 : ℝ) ∂P :=
    integral_mono (integrable_dotProduct_sq_of_prob P u) (integrable_const 1)
      fun x ↦ dotProduct_sq_le_sphere2 u x
  have h1 : ∫ _ : Sphere2, (1 : ℝ) ∂P = 1 := by simp [integral_const, measureReal_def]
  exact hle.trans (h1.le.trans hρ)

private lemma uniformFrame_mem_singleHyp {ρ : ℝ} (hρ : 1 / 3 ≤ ρ) {u : Fin 3 → Sphere2}
    (horth : ∀ i j : Fin 3, i ≠ j → (u i).1 ⬝ᵥ (u j).1 = 0) :
    frameUniformMeasure u ∈ singleHyp axialPhi (axialConstraintSet ρ) := by
  have hprob : IsProbabilityMeasure (frameUniformMeasure u) := by
    refine ⟨?_⟩
    rw [frameUniformMeasure, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    simp only [smul_apply, measure_univ, smul_eq_mul, mul_one, Fin.sum_univ_three]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  refine (axial_mem_singleHyp_iff ρ _).mpr ⟨hprob, fun z ↦ ?_⟩
  have hmeas : StronglyMeasurable fun x : Sphere2 ↦ (z.1 ⬝ᵥ x.1) ^ 2 := by
    have hdot : Measurable fun x : Sphere2 ↦ z.1 ⬝ᵥ x.1 := by
      simp only [dotProduct, Fin.sum_univ_three]
      refine Measurable.add (Measurable.add ?_ ?_) ?_ <;>
        exact measurable_const.mul ((measurable_pi_apply _).comp measurable_subtype_coe)
    exact (hdot.pow_const 2).stronglyMeasurable
  have hint : Integrable (fun x : Sphere2 ↦ (z.1 ⬝ᵥ x.1) ^ 2) (frameUniformMeasure u) :=
    integrable_sum_measure
      (fun i ↦ (integrable_dirac' hmeas (by simp)).smul_measure ENNReal.ofReal_ne_top)
      Summable.of_finite
  rw [frameUniformMeasure, integral_sum_measure hint, tsum_fintype]
  have hterm (i : Fin 3) :
      ∫ x, (z.1 ⬝ᵥ x.1) ^ 2 ∂(ENNReal.ofReal (1 / 3 : ℝ) • Measure.dirac (u i)) =
        (1 / 3 : ℝ) * (z.1 ⬝ᵥ (u i).1) ^ 2 := by
    rw [integral_smul_measure, integral_dirac' _ (u i) hmeas,
      ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
  simp_rw [hterm, Fin.sum_univ_three]
  have hsum_z := sum_sq_dotProduct_eq_one_of_orthonormal horth z
  rw [dotProduct_comm z.1 (u 0).1, dotProduct_comm z.1 (u 1).1, dotProduct_comm z.1 (u 2).1]
  linarith

/-- For `ρ ≥ 1 / 3`, the single-step hypothesis `ℋ_{Φ, S}` is nonempty (`main.tex:415`). -/
theorem axial_singleHyp_nonempty {ρ : ℝ} (hρ : 1 / 3 ≤ ρ) :
    (singleHyp axialPhi (axialConstraintSet ρ)).Nonempty := by
  let e0 : Sphere2 := ⟨![1, 0, 0], by simp [dotProduct, Fin.sum_univ_three]⟩
  let e1 : Sphere2 := ⟨![0, 1, 0], by simp [dotProduct, Fin.sum_univ_three]⟩
  let e2 : Sphere2 := ⟨![0, 0, 1], by simp [dotProduct, Fin.sum_univ_three]⟩
  let u : Fin 3 → Sphere2 := ![e0, e1, e2]
  have horth : ∀ i j : Fin 3, i ≠ j → (u i).1 ⬝ᵥ (u j).1 = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | simp [u, e0, e1, e2, dotProduct, Fin.sum_univ_three]
  exact ⟨_, uniformFrame_mem_singleHyp hρ horth⟩

/-- For `ρ ≥ 1 / 3`, the conditional sequential hypothesis `ℋ_{Φ, S}^∞` is nonempty. -/
theorem axial_condHyp_nonempty {ρ : ℝ} (hρ : 1 / 3 ≤ ρ) :
    (condHyp axialPhi (axialConstraintSet ρ)).Nonempty :=
  condHyp_nonempty_of_singleHyp measurable_axialPhi (axial_singleHyp_nonempty hρ)

/-- For `ρ ≥ 1 / 3`, every point of `𝕊²` lies in the effective domain `𝒳_{Φ, S}` (`main.tex:416`).
-/
theorem axial_effDomain_eq_univ {ρ : ℝ} (hρ : 1 / 3 ≤ ρ) :
    effDomain axialPhi (axialConstraintSet ρ) = Set.univ := by
  refine Set.eq_univ_of_forall fun x ↦ mem_effDomain_iff.mpr ?_
  obtain ⟨v, w, hxv, hxw, hvw⟩ := extend_orthonormal_single x
  let u : Fin 3 → Sphere2 := ![x, v, w]
  have hge : ENNReal.ofReal (1 / 3 : ℝ) ≤ frameUniformMeasure u {x} := by
    rw [frameUniformMeasure]
    have hle := Measure.le_sum (fun i : Fin 3 ↦ ENNReal.ofReal (1 / 3 : ℝ) • Measure.dirac (u i))
      0 {x}
    have h0 : u 0 = x := rfl
    rwa [smul_apply, h0, Measure.dirac_apply_of_mem (Set.mem_singleton x), smul_eq_mul, mul_one]
      at hle
  exact ⟨frameUniformMeasure u,
    uniformFrame_mem_singleHyp hρ (orthonormal_triple_of_pairwise hxv hxw hvw),
    lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by norm_num)) hge⟩

/-- Every symmetric `3 × 3` matrix of trace `1` belongs to `aff Φ(𝒳_{Φ, S})` when `ρ ≥ 1 / 3`. -/
theorem axial_mem_affineSpan_of_trace_eq_one {ρ : ℝ} (hρ : 1 / 3 ≤ ρ)
    {v : Fin (symDim 3) → ℝ} (hv : (symUnpack v).trace = 1) :
    v ∈ (affineSpan ℝ (axialPhi '' effDomain axialPhi (axialConstraintSet ρ)) :
      Set (Fin (symDim 3) → ℝ)) := by
  rw [axial_effDomain_eq_univ hρ, Set.image_univ]
  let M := symUnpack v
  have hM : M.IsSymm := isSymm_symUnpack v
  have hsum : sym3EigDesc hM 0 + sym3EigDesc hM 1 + sym3EigDesc hM 2 = 1 :=
    (trace_eq_sum_sym3EigDesc hM).symm.trans hv
  have hv_eq : v = sym3EigDesc hM 0 • axialPhi (sym3EigVec hM 0) +
      sym3EigDesc hM 1 • axialPhi (sym3EigVec hM 1) +
      sym3EigDesc hM 2 • axialPhi (sym3EigVec hM 2) := by
    rw [← symPack_symUnpack v]
    change symPack M = _
    conv_lhs => rw [eq_sum_sym3EigDesc_vecMulVec hM]
    simp only [symPack_add, symPack_smul, axialPhi_apply]
  have hp (i : Fin 3) : axialPhi (sym3EigVec hM i) ∈ affineSpan ℝ (Set.range axialPhi) :=
    subset_affineSpan ℝ _ ⟨sym3EigVec hM i, rfl⟩
  have hv_aff : v = sym3EigDesc hM 0 • (axialPhi (sym3EigVec hM 0) -ᵥ axialPhi (sym3EigVec hM 2)) +ᵥ
      (sym3EigDesc hM 1 • (axialPhi (sym3EigVec hM 1) -ᵥ axialPhi (sym3EigVec hM 2)) +ᵥ
        axialPhi (sym3EigVec hM 2)) := by
    rw [hv_eq, show sym3EigDesc hM 2 = 1 - sym3EigDesc hM 0 - sym3EigDesc hM 1 by linarith]
    ext k
    simp only [vsub_eq_sub, vadd_eq_add, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hv_aff]
  exact AffineSubspace.smul_vsub_vadd_mem _ (sym3EigDesc hM 0) (hp 0) (hp 2)
    (AffineSubspace.smul_vsub_vadd_mem _ (sym3EigDesc hM 1) (hp 1) (hp 2) (hp 2))

/-- Characterization `aff Φ(𝒳_{Φ, S}) = {v | Tr(symUnpack v) = 1}` for `ρ ≥ 1 / 3`. -/
theorem axial_affineSpan_eq {ρ : ℝ} (hρ : 1 / 3 ≤ ρ) :
    (affineSpan ℝ (axialPhi '' effDomain axialPhi (axialConstraintSet ρ)) :
      Set (Fin (symDim 3) → ℝ)) = {v | (symUnpack v).trace = 1} := by
  refine Set.Subset.antisymm ?_ fun v hv ↦ axial_mem_affineSpan_of_trace_eq_one hρ hv
  let p₀ : Fin (symDim 3) → ℝ := (1 / 3 : ℝ) • symPack (1 : Matrix (Fin 3) (Fin 3) ℝ)
  let Ltr : (Fin (symDim 3) → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ (symUnpack v).trace
      map_add' := fun u v ↦ by rw [symUnpack_add, Matrix.trace_add]
      map_smul' := fun c v ↦ by simp only [symUnpack_smul, Matrix.trace_smul, smul_eq_mul,
        RingHom.id_apply] }
  have hp₀_tr : Ltr p₀ = 1 := by
    change (symUnpack ((1 / 3 : ℝ) • symPack (1 : Matrix (Fin 3) (Fin 3) ℝ))).trace = 1
    rw [symUnpack_smul, symUnpack_symPack Matrix.isSymm_one, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin, smul_eq_mul, Nat.cast_ofNat]
    norm_num
  have haff : affineSpan ℝ (axialPhi '' effDomain axialPhi (axialConstraintSet ρ)) ≤
      AffineSubspace.mk' p₀ (LinearMap.ker Ltr) := by
    rw [affineSpan_le]
    rintro _ ⟨x, -, rfl⟩
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', LinearMap.mem_ker, vsub_eq_sub, Ltr.map_sub,
      sub_eq_zero, hp₀_tr]
    change (symUnpack (axialPhi x)).trace = 1
    rw [symUnpack_axialPhi, trace_vecMulVec_sphere2]
  intro v hv
  have hv' := haff hv
  rw [AffineSubspace.mem_mk', LinearMap.mem_ker, vsub_eq_sub, Ltr.map_sub,
    sub_eq_zero, hp₀_tr] at hv'
  exact hv'

/-- `S ⊆ aff Φ(𝒳_{Φ, S})` (`main.tex:418`). -/
theorem axialConstraintSet_subset_affineSpan {ρ : ℝ} (hρ : 1 / 3 ≤ ρ) :
    axialConstraintSet ρ ⊆
      (affineSpan ℝ (axialPhi '' effDomain axialPhi (axialConstraintSet ρ)) :
        Set (Fin (symDim 3) → ℝ)) :=
  fun _ hv ↦ axial_mem_affineSpan_of_trace_eq_one hρ hv.2.1

/-- `S ∩ aff Φ(𝒳_{Φ, S}) = S` (`main.tex:418`). -/
theorem axialConstraintSet_inter_affineSpan {ρ : ℝ} (hρ : 1 / 3 ≤ ρ) :
    axialConstraintSet ρ ∩
      (affineSpan ℝ (axialPhi '' effDomain axialPhi (axialConstraintSet ρ)) :
        Set (Fin (symDim 3) → ℝ)) = axialConstraintSet ρ :=
  Set.inter_eq_left.mpr (axialConstraintSet_subset_affineSpan hρ)

private lemma axial_supportFun_ne_bot_ne_top {ρ : ℝ} (hρ : 1 / 3 ≤ ρ)
    (lam : Fin (symDim 3) → ℝ) :
    supportFun axialPhi (axialConstraintSet ρ) lam ≠ ⊥ ∧
      supportFun axialPhi (axialConstraintSet ρ) lam ≠ ⊤ := by
  have hbot : supportFun axialPhi (axialConstraintSet ρ) lam ≠ ⊥ := by
    let v₀ : Fin (symDim 3) → ℝ := (1 / 3 : ℝ) • symPack (1 : Matrix (Fin 3) (Fin 3) ℝ)
    have hv₀_eq : symUnpack v₀ = (1 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      rw [show v₀ = (1 / 3 : ℝ) • symPack (1 : Matrix (Fin 3) (Fin 3) ℝ) from rfl,
        symUnpack_smul, symUnpack_symPack Matrix.isSymm_one]
    have hv₀_mem : v₀ ∈ axialConstraintSet ρ := by
      refine ⟨?_, ?_, ?_⟩
      · rw [hv₀_eq]; exact Matrix.PosSemidef.one.smul (by norm_num)
      · rw [hv₀_eq, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
          Nat.cast_ofNat]; norm_num
      · rw [hv₀_eq, ← sub_smul]; exact Matrix.PosSemidef.one.smul (by linarith)
    have hle : ((lam ⬝ᵥ v₀ : ℝ) : EReal) ≤ supportFun axialPhi (axialConstraintSet ρ) lam := by
      rw [supportFun_apply, axialConstraintSet_inter_affineSpan hρ]
      exact le_biSup (fun y ↦ ((lam ⬝ᵥ y : ℝ) : EReal)) hv₀_mem
    intro hb; rw [hb] at hle; exact EReal.coe_ne_bot _ (le_bot_iff.mp hle)
  have htop : supportFun axialPhi (axialConstraintSet ρ) lam ≠ ⊤ := by
    let A := symUnpack lam
    have hA : A.IsSymm := isSymm_symUnpack lam
    have horth : ∀ i j : Fin 3, i ≠ j → (sym3EigVec hA i).1 ⬝ᵥ (sym3EigVec hA j).1 = 0 :=
      fun _ _ hij ↦ sym3EigVec_dotProduct_eq_zero_of_ne hA hij
    have hle : supportFun axialPhi (axialConstraintSet ρ) lam ≤
      ((sym3EigDesc hA 0 : ℝ) : EReal) := by
      rw [supportFun_apply, axialConstraintSet_inter_affineSpan hρ]
      refine iSup₂_le fun y hy ↦ EReal.coe_le_coe_iff.mpr ?_
      let M := symUnpack y
      have hM : M.IsSymm := isSymm_symUnpack y
      have hdot : lam ⬝ᵥ y = (A * M).trace := by
        rw [← symPack_symUnpack lam, ← symPack_symUnpack y]
        exact symPack_dotProduct_symPack hA hM
      rw [hdot, trace_mul_eq_sum_sym3EigDesc hA M]
      have hq (i : Fin 3) : 0 ≤ (sym3EigVec hA i).1 ⬝ᵥ M *ᵥ (sym3EigVec hA i).1 := by
        simpa only [star_trivial] using hy.1.dotProduct_mulVec_nonneg (sym3EigVec hA i).1
      have hsum_q : (sym3EigVec hA 0).1 ⬝ᵥ M *ᵥ (sym3EigVec hA 0).1 +
          (sym3EigVec hA 1).1 ⬝ᵥ M *ᵥ (sym3EigVec hA 1).1 +
          (sym3EigVec hA 2).1 ⬝ᵥ M *ᵥ (sym3EigVec hA 2).1 = 1 :=
        (sum_dotProduct_mulVec_orthonormal horth M).trans hy.2.1
      have h10 := sym3EigDesc_one_le_zero hA
      have h20 := (sym3EigDesc_two_le_one hA).trans h10
      have hm1 := mul_le_mul_of_nonneg_right h10 (hq 1)
      have hm2 := mul_le_mul_of_nonneg_right h20 (hq 2)
      linarith [show sym3EigDesc hA 0 * ((sym3EigVec hA 0).1 ⬝ᵥ M *ᵥ (sym3EigVec hA 0).1) +
          sym3EigDesc hA 0 * ((sym3EigVec hA 1).1 ⬝ᵥ M *ᵥ (sym3EigVec hA 1).1) +
          sym3EigDesc hA 0 * ((sym3EigVec hA 2).1 ⬝ᵥ M *ᵥ (sym3EigVec hA 2).1) =
          sym3EigDesc hA 0 from by linear_combination sym3EigDesc hA 0 * hsum_q]
    intro ht; rw [ht] at hle; exact EReal.coe_ne_top _ (top_le_iff.mp hle)
  exact ⟨hbot, htop⟩

/-- Shift invariance of the support function: `σ_{Φ, S}(A + ξ I_3) = σ_{Φ, S}(A) + ξ`
(`main.tex:381, 444`). -/
theorem axial_supportFun_add_smul_one {ρ : ℝ} (hρ : 1 / 3 ≤ ρ)
    (A : Matrix (Fin 3) (Fin 3) ℝ) (ξ : ℝ) :
    supportFun axialPhi (axialConstraintSet ρ)
        (symPack (A + ξ • (1 : Matrix (Fin 3) (Fin 3) ℝ))) =
      supportFun axialPhi (axialConstraintSet ρ) (symPack A) + (ξ : EReal) := by
  rw [symPack_add, symPack_smul, supportFun_apply, supportFun_apply,
    axialConstraintSet_inter_affineSpan hρ]
  have hshift (y : Fin (symDim 3) → ℝ) (hy : y ∈ axialConstraintSet ρ) :
      (((symPack A + ξ • symPack (1 : Matrix (Fin 3) (Fin 3) ℝ)) ⬝ᵥ y : ℝ) : EReal) =
        ((symPack A ⬝ᵥ y : ℝ) : EReal) + (ξ : EReal) := by
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul, symPack_one_dotProduct_of_trace_one hy.2.1,
      mul_one, EReal.coe_add]
  have hcancel (z : EReal) : (z + (ξ : EReal)) + ((-ξ : ℝ) : EReal) = z := by
    cases z using EReal.rec with
    | bot => simp
    | top => simp
    | coe r => rw [← EReal.coe_add, ← EReal.coe_add]; congr 1; ring
  have hcancel' (z : EReal) : (z + ((-ξ : ℝ) : EReal)) + (ξ : EReal) = z := by
    cases z using EReal.rec with
    | bot => simp
    | top => simp
    | coe r => rw [← EReal.coe_add, ← EReal.coe_add]; congr 1; ring
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun y hy ↦ ?_
    rw [hshift y hy]
    exact add_le_add (le_biSup (fun z ↦ ((symPack A ⬝ᵥ z : ℝ) : EReal)) hy) le_rfl
  · have hback : ⨆ y ∈ axialConstraintSet ρ, ((symPack A ⬝ᵥ y : ℝ) : EReal) ≤
        (⨆ y ∈ axialConstraintSet ρ,
          (((symPack A + ξ • symPack (1 : Matrix (Fin 3) (Fin 3) ℝ)) ⬝ᵥ y : ℝ) : EReal)) +
          ((-ξ : ℝ) : EReal) := by
      refine iSup₂_le fun y hy ↦ ?_
      have h1 := le_biSup
        (fun z ↦ (((symPack A + ξ • symPack (1 : Matrix (Fin 3) (Fin 3) ℝ)) ⬝ᵥ z : ℝ) : EReal)) hy
      have h2 := add_le_add h1 (le_refl ((-ξ : ℝ) : EReal))
      rwa [hshift y hy, hcancel] at h2
    have h3 := add_le_add hback (le_refl (ξ : EReal))
    rwa [hcancel'] at h3

/-- Shift invariance of affine e-variables: `e_{A + ξ I_3} = e_A` (`main.tex:381, 444`). -/
theorem axial_singleAffineEVar_add_smul_one {ρ : ℝ} (hρ : 1 / 3 ≤ ρ)
    (A : Matrix (Fin 3) (Fin 3) ℝ) (ξ : ℝ) :
    singleAffineEVar axialPhi (axialConstraintSet ρ)
        (symPack (A + ξ • (1 : Matrix (Fin 3) (Fin 3) ℝ))) =
      singleAffineEVar axialPhi (axialConstraintSet ρ) (symPack A) := by
  ext x
  have hx : x ∈ effDomain axialPhi (axialConstraintSet ρ) := by
    rw [axial_effDomain_eq_univ hρ]; exact Set.mem_univ x
  obtain ⟨hbot1, htop1⟩ := axial_supportFun_ne_bot_ne_top hρ
    (symPack (A + ξ • (1 : Matrix (Fin 3) (Fin 3) ℝ)))
  obtain ⟨hbot2, htop2⟩ := axial_supportFun_ne_bot_ne_top hρ (symPack A)
  rw [singleAffineEVar_of_mem_of_ne hx hbot1 htop1, singleAffineEVar_of_mem_of_ne hx hbot2 htop2]
  have hsup : (supportFun axialPhi (axialConstraintSet ρ)
      (symPack (A + ξ • (1 : Matrix (Fin 3) (Fin 3) ℝ)))).toReal =
      (supportFun axialPhi (axialConstraintSet ρ) (symPack A)).toReal + ξ := by
    rw [axial_supportFun_add_smul_one hρ A ξ, EReal.toReal_add htop2 hbot2
      (EReal.coe_ne_top ξ) (EReal.coe_ne_bot ξ), EReal.toReal_coe]
  have hdot : symPack (A + ξ • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ⬝ᵥ axialPhi x =
      symPack A ⬝ᵥ axialPhi x + ξ := by
    rw [symPack_add, symPack_smul, add_dotProduct, smul_dotProduct, smul_eq_mul,
      symPack_one_dotProduct_of_trace_one (by rw [symUnpack_axialPhi, trace_vecMulVec_sphere2]),
      mul_one]
  rw [hsup, hdot]
  congr 1
  ring

end DomainAndShift

end Papers.arxiv_2606_06769
