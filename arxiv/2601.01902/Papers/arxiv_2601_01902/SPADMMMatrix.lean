module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victory C. Obieke, Ameh Emmanuel Sunday,
   "An Energy Stable Approach for Learning Derivative Operators from Noisy Data for Maxwells
   Equations", arXiv:2601.01902 (v7), https://arxiv.org/abs/2601.01902. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_01902.DiscreteOperators

/-!
# Skew Parameterization Matrix for Structure-Preserving Stencil Learning

Formalization of the skew parameterization matrix `S` (`w = S a`, `\eqref{eq:skew-param}`) and
its column-orthogonality and bijection properties onto `IsSkewStencil` in Section 3.3 of Victory
C. Obieke and Ameh Emmanuel Sunday, *An Energy-Stable Approach for Learning Derivative Operators
from Noisy Data for Maxwell's Equations* (`arXiv:2601.01902v7`), under standard Lean axioms. The
reduced box-constrained QP (`\eqref{eq:sp-problem}`) is formalized in
`Papers.arxiv_2601_01902.SPADMMParam`, and Algorithm 1 in
`Papers.arxiv_2601_01902.SPADMM`.

## Main definitions

* `skewParamMat`: skew parameterization matrix $S \in \mathbb{R}^{(2R+1)\times R}$
  (`\eqref{eq:skew-param}`).

## Main results

* Skew parameterization bijection and column orthogonality (`Sᵀ S = 2 I`):
  `isSkewStencil_skewParamMat_mulVec`, `constraintMatrix_mulVec_skewParamMat_mulVec`,
  `isSkewAdjointWrt_convOp_skewParamMat_mulVec`, `transpose_convMatrix_skewParamMat_mulVec`,
  `skewParamMat_transpose_mul_self`, `skewParamMat_mulVec_dotProduct_self`,
  `skewParamMat_mulVec_injective`, and `exists_skewParamMat_mulVec_eq_of_isSkewStencil`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2601_01902

open scoped BigOperators Matrix

/-! ### Private Euclidean Helpers -/

section PrivateHelpers

private lemma dotProduct_transpose_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (u : m → ℝ) (v : n → ℝ) : (Aᵀ *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (A *ᵥ v) := by
  rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]

end PrivateHelpers

/-! ### Skew Parameterization Matrix (`\eqref{eq:skew-param}`) -/

section SkewParameterization

/-- Skew parameterization matrix `S ∈ ℝ^{(2R+1) × R}` (`\eqref{eq:skew-param}`), mapping
`a = (a_1, ..., a_R)^T` to `w = S a = (-a_R, ..., -a_1, 0, a_1, ..., a_R)^T`. -/
def skewParamMat (R : ℕ) : Matrix (StencilIdx R) (Fin R) ℝ :=
  Matrix.of fun (ℓ : StencilIdx R) (j : Fin R) ↦
    (if ℓ.1 = (((j : ℕ) + 1 : ℕ) : ℤ) then (1 : ℝ) else 0) -
      (if ℓ.1 = -(((j : ℕ) + 1 : ℕ) : ℤ) then (1 : ℝ) else 0)

/-- Definitional formula for `skewParamMat`. -/
theorem skewParamMat_def (R : ℕ) :
    skewParamMat R = Matrix.of fun (ℓ : StencilIdx R) (j : Fin R) ↦
      (if ℓ.1 = (((j : ℕ) + 1 : ℕ) : ℤ) then (1 : ℝ) else 0) -
        (if ℓ.1 = -(((j : ℕ) + 1 : ℕ) : ℤ) then (1 : ℝ) else 0) := by rfl

/-- Entrywise evaluation of `skewParamMat`. -/
@[simp, grind =] theorem skewParamMat_apply (R : ℕ) (ℓ : StencilIdx R) (j : Fin R) :
    skewParamMat R ℓ j =
      (if ℓ.1 = (((j : ℕ) + 1 : ℕ) : ℤ) then (1 : ℝ) else 0) -
        (if ℓ.1 = -(((j : ℕ) + 1 : ℕ) : ℤ) then (1 : ℝ) else 0) := by rfl

/-- The central entry `(S *ᵥ a) stencilZero` vanishes identically. -/
@[simp, grind =] theorem skewParamMat_mulVec_stencilZero (R : ℕ) (a : Fin R → ℝ) :
    (skewParamMat R *ᵥ a) stencilZero = 0 := by
  rw [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hpos : (0 : ℤ) ≠ (((j : ℕ) + 1 : ℕ) : ℤ) := by omega
  have hneg : (0 : ℤ) ≠ -(((j : ℕ) + 1 : ℕ) : ℤ) := by omega
  simp only [skewParamMat_apply, coe_stencilZero, hpos, hneg, ↓reduceIte, sub_self, zero_mul]

/-- Positive-side evaluation `(S *ᵥ a) (stencilOfNat (j + 1) _) = a j`. -/
@[simp, grind =] theorem skewParamMat_mulVec_stencilOfNat (R : ℕ) (a : Fin R → ℝ) (j : Fin R) :
    (skewParamMat R *ᵥ a) (stencilOfNat ((j : ℕ) + 1) j.isLt) = a j := by
  rw [Matrix.mulVec, dotProduct]
  have hterm : ∀ i : Fin R,
      skewParamMat R (stencilOfNat ((j : ℕ) + 1) j.isLt) i * a i = if i = j then a i else 0 := by
    intro i
    have hpos : (((j : ℕ) + 1 : ℕ) : ℤ) = (((i : ℕ) + 1 : ℕ) : ℤ) ↔ i = j :=
      ⟨fun h ↦ Fin.ext (by omega), fun h ↦ h ▸ rfl⟩
    have hneg : (((j : ℕ) + 1 : ℕ) : ℤ) ≠ -(((i : ℕ) + 1 : ℕ) : ℤ) := by omega
    simp only [skewParamMat_apply, coe_stencilOfNat, hpos, hneg, ↓reduceIte, sub_zero]
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte, one_mul]
    · simp only [hij, ↓reduceIte, zero_mul]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]

/-- Negative-side evaluation `(S *ᵥ a) (stencilNegNat (j + 1) _) = -a j`. -/
@[simp, grind =] theorem skewParamMat_mulVec_stencilNegNat (R : ℕ) (a : Fin R → ℝ) (j : Fin R) :
    (skewParamMat R *ᵥ a) (stencilNegNat ((j : ℕ) + 1) j.isLt) = -a j := by
  rw [Matrix.mulVec, dotProduct]
  have hterm : ∀ i : Fin R,
      skewParamMat R (stencilNegNat ((j : ℕ) + 1) j.isLt) i * a i = if i = j then -a i else 0 := by
    intro i
    have hpos : -(((j : ℕ) + 1 : ℕ) : ℤ) ≠ (((i : ℕ) + 1 : ℕ) : ℤ) := by omega
    have hneg : (-(((j : ℕ) + 1 : ℕ) : ℤ) = -(((i : ℕ) + 1 : ℕ) : ℤ)) ↔ i = j :=
      ⟨fun h ↦ Fin.ext (by omega), fun h ↦ h ▸ rfl⟩
    simp only [skewParamMat_apply, coe_stencilNegNat, hpos, hneg, ↓reduceIte, zero_sub]
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte, neg_mul, one_mul]
    · simp only [hij, ↓reduceIte, neg_zero, zero_mul]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]

/-- Every skew-parameterized stencil `S *ᵥ a` lies in `ker (constraintMatrix R)`. -/
theorem constraintMatrix_mulVec_skewParamMat_mulVec (R : ℕ) (a : Fin R → ℝ) :
    constraintMatrix R *ᵥ (skewParamMat R *ᵥ a) = 0 := by
  ext k
  refine Fin.cases ?_ ?_ k
  · simp only [Pi.zero_apply, constraintMatrix_mulVec_zero, skewParamMat_mulVec_stencilZero]
  · intro j
    simp only [Pi.zero_apply, constraintMatrix_mulVec_succ, skewParamMat_mulVec_stencilNegNat,
      skewParamMat_mulVec_stencilOfNat, neg_add_cancel]

/-- Every skew-parameterized stencil `S *ᵥ a` satisfies `IsSkewStencil`. -/
theorem isSkewStencil_skewParamMat_mulVec (R : ℕ) (a : Fin R → ℝ) :
    IsSkewStencil (skewParamMat R *ᵥ a) :=
  (constraintMatrix_mulVec_eq_zero_iff _).mp (constraintMatrix_mulVec_skewParamMat_mulVec R a)

/-- Every skew-parameterized stencil `S *ᵥ a` induces a skew-adjoint convolution operator. -/
theorem isSkewAdjointWrt_convOp_skewParamMat_mulVec {N R : ℕ} [NeZero N] (dx : ℝ) (a : Fin R → ℝ) :
    IsSkewAdjointWrt dx (convOp (skewParamMat R *ᵥ a) : (ZMod N → ℝ) →ₗ[ℝ] (ZMod N → ℝ)) :=
  isSkewAdjointWrt_convOp_of_isSkewStencil dx (isSkewStencil_skewParamMat_mulVec R a)

/-- Every skew-parameterized stencil `S *ᵥ a` yields a skew-symmetric matrix `D_{Sa}^T = -D_{Sa}`.
-/
theorem transpose_convMatrix_skewParamMat_mulVec {N R : ℕ} (a : Fin R → ℝ) :
    (convMatrix (N := N) (skewParamMat R *ᵥ a))ᵀ = -convMatrix (N := N) (skewParamMat R *ᵥ a) :=
  transpose_convMatrix_eq_neg_of_isSkewStencil (isSkewStencil_skewParamMat_mulVec R a)

/-- Column orthogonality and norm identity `Sᵀ S = 2 I`. -/
@[simp, grind =] theorem skewParamMat_transpose_mul_self (R : ℕ) :
    (skewParamMat R)ᵀ * skewParamMat R = (2 : ℝ) • (1 : Matrix (Fin R) (Fin R) ℝ) := by
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  simp_rw [Matrix.transpose_apply]
  by_cases hij : i = j
  · subst hij
    have hterm : ∀ ℓ : StencilIdx R,
        skewParamMat R ℓ i * skewParamMat R ℓ i =
          (if ℓ = stencilOfNat ((i : ℕ) + 1) i.isLt then (1 : ℝ) else 0) +
            (if ℓ = stencilNegNat ((i : ℕ) + 1) i.isLt then 1 else 0) := by
      intro ℓ
      have hpos : (ℓ.1 = (((i : ℕ) + 1 : ℕ) : ℤ)) ↔ ℓ = stencilOfNat ((i : ℕ) + 1) i.isLt := by
        simp [Subtype.ext_iff]
      have hneg : (ℓ.1 = -(((i : ℕ) + 1 : ℕ) : ℤ)) ↔ ℓ = stencilNegNat ((i : ℕ) + 1) i.isLt := by
        simp [Subtype.ext_iff]
      have hne : stencilOfNat ((i : ℕ) + 1) i.isLt ≠ stencilNegNat ((i : ℕ) + 1) i.isLt := by
        intro h; have hv := congrArg (fun x : StencilIdx R ↦ (x : ℤ)) h
        simp only [coe_stencilOfNat, coe_stencilNegNat] at hv; omega
      simp only [skewParamMat_apply, hpos, hneg]
      by_cases hlp : ℓ = stencilOfNat ((i : ℕ) + 1) i.isLt
      · simp only [hlp, ↓reduceIte, hne, sub_zero, mul_one, add_zero]
      · by_cases hln : ℓ = stencilNegNat ((i : ℕ) + 1) i.isLt
        · simp only [hln, ↓reduceIte, hne.symm, zero_sub, mul_neg, neg_neg, mul_one, zero_add]
        · simp only [hlp, hln, ↓reduceIte, sub_self, mul_zero, add_zero]
    rw [Finset.sum_congr rfl fun ℓ _ ↦ hterm ℓ, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    norm_num
  · simp only [hij, ↓reduceIte, mul_zero]
    refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
    have hval : (i : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hij
    by_cases hp : ℓ.1 = (((i : ℕ) + 1 : ℕ) : ℤ)
    · have hjp : ℓ.1 ≠ (((j : ℕ) + 1 : ℕ) : ℤ) := by omega
      have hjn : ℓ.1 ≠ -(((j : ℕ) + 1 : ℕ) : ℤ) := by omega
      simp only [skewParamMat_apply, hjp, hjn, ↓reduceIte, sub_self, mul_zero]
    · by_cases hn : ℓ.1 = -(((i : ℕ) + 1 : ℕ) : ℤ)
      · have hjp : ℓ.1 ≠ (((j : ℕ) + 1 : ℕ) : ℤ) := by omega
        have hjn : ℓ.1 ≠ -(((j : ℕ) + 1 : ℕ) : ℤ) := by omega
        simp only [skewParamMat_apply, hjp, hjn, ↓reduceIte, sub_self, mul_zero]
      · simp only [skewParamMat_apply, hp, hn, ↓reduceIte, sub_self, zero_mul]

/-- Squared norm identity `(S *ᵥ a) ⬝ᵥ (S *ᵥ a) = 2 * (a ⬝ᵥ a)`. -/
theorem skewParamMat_mulVec_dotProduct_self (R : ℕ) (a : Fin R → ℝ) :
    (skewParamMat R *ᵥ a) ⬝ᵥ (skewParamMat R *ᵥ a) = 2 * (a ⬝ᵥ a) := by
  rw [← dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, skewParamMat_transpose_mul_self,
    Matrix.smul_mulVec, Matrix.one_mulVec, smul_dotProduct, smul_eq_mul]

/-- Injectivity of the skew parameterization map `a ↦ S *ᵥ a`. -/
theorem skewParamMat_mulVec_injective (R : ℕ) :
    Function.Injective (fun a : Fin R → ℝ ↦ skewParamMat R *ᵥ a) := fun _ _ h ↦
  funext fun j ↦ by
    simpa only [skewParamMat_mulVec_stencilOfNat] using
      congrFun h (stencilOfNat ((j : ℕ) + 1) j.isLt)

/-- Surjectivity of `a ↦ S *ᵥ a` onto skew-symmetric stencils `{w | IsSkewStencil w}`. -/
theorem exists_skewParamMat_mulVec_eq_of_isSkewStencil {R : ℕ} {w : StencilIdx R → ℝ}
    (hw : IsSkewStencil w) : ∃ a : Fin R → ℝ, skewParamMat R *ᵥ a = w := by
  refine ⟨fun j ↦ w (stencilOfNat ((j : ℕ) + 1) j.isLt), funext fun ℓ ↦ ?_⟩
  rcases Int.lt_trichotomy ℓ.1 0 with hneg | hzero | hpos
  · have hnat := stencilIdx_natAbs_le ℓ; let j : Fin R := ⟨ℓ.1.natAbs - 1, by omega⟩
    have hℓ : ℓ = stencilNegNat ((j : ℕ) + 1) j.isLt := by
      ext; simp only [coe_stencilNegNat]; dsimp only [j]; omega
    rw [hℓ, skewParamMat_mulVec_stencilNegNat, ← stencilNeg_stencilOfNat ((j : ℕ) + 1) j.isLt,
      hw.neg_apply]
  · have hℓ : ℓ = stencilZero := by ext; exact hzero.trans (coe_stencilZero R).symm
    rw [hℓ, skewParamMat_mulVec_stencilZero, hw.zero_apply]
  · have hnat := stencilIdx_natAbs_le ℓ; let j : Fin R := ⟨ℓ.1.natAbs - 1, by omega⟩
    have hℓ : ℓ = stencilOfNat ((j : ℕ) + 1) j.isLt := by
      ext; simp only [coe_stencilOfNat]; dsimp only [j]; omega
    rw [hℓ, skewParamMat_mulVec_stencilOfNat]

end SkewParameterization

end Papers.arxiv_2601_01902
