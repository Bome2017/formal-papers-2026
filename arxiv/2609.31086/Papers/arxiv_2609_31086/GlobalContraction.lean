module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Veronica Centorrino, Rawan Hoteit, Efe C.
   Balta, John Lygeros, "SPPID: Saddle-Point PID for Constrained Optimization", arXiv:2609.31086
   (v1), https://arxiv.org/abs/2609.31086. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_31086.ConvexConvergence
public import Papers.arxiv_2609_31086.SaddleMatrices

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Data.Real.Basic

/-!
# Global Weak Contraction in `P_glob` and KKT Uniqueness under SOSC & LICQ

Global weak-contraction machinery for the unified SPPID dynamics (Theorem 3.3),
KKT uniqueness under SOSC + LICQ, and shared block-LMI / weighted log-norm lemmas for local
linear-exponential stability, proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- **Reindexing and global metric**: `equivSPPIDIdx`, `sppidStateFinEquiv`,
  `sppidGlobalMetricMatrix`, `sppidGlobalMetricMatrix_posDef`,
  `sppidGlobalMetricMatrix_toEuclideanLin_sppidPack`, `weightedNorm_sppidGlobalMetricMatrix_sq`.
- **Global weak contraction & KKT uniqueness**: `sppidField_global_inner_le`,
  `sppid_global_weak_contraction`, `unique_kkt_of_convex_sosc_licq`.
- **Shared matrix/calculus utilities**: `posSemidef_fromBlocks_diag`, `posDef_fromBlocks_diag`,
  `posDef_of_symm_inner_pos`, `posDef_eigenvalue_loewner_bounds`, `contDiffAt_gradient`,
  `hasFDerivAt_gradient`, `inner_sub_le_of_logNorm_ball`,
  `lmi_fromBlocks_diag`, `lmi_reindex`.

## Source correspondence

- `sections/eq_ineq_constraints.tex`, Theorem 3.3 (lines 293–318):
  `unique_kkt_of_convex_sosc_licq`, `sppidGlobalMetricMatrix`, `sppidField_global_inner_le`,
  `sppid_global_weak_contraction`.
-/

public section

namespace Papers.arxiv_2609_31086

open Filter Matrix Metric Set Topology
open scoped ContDiff MatrixOrder NNReal RealInnerProductSpace

noncomputable section

/-! ### 1. State Reindexing, Global Metric Matrix, and Global Weak Contraction -/

section GlobalMetricAndContraction

/-- Reindexing equivalence identifying `Fin n ⊕ (Fin p ⊕ Fin m)` with `Fin (n + (p + m))`. -/
def equivSPPIDIdx (n p m : ℕ) : Fin n ⊕ (Fin p ⊕ Fin m) ≃ Fin (n + (p + m)) :=
  (Equiv.sumCongr (Equiv.refl (Fin n)) finSumFinEquiv).trans finSumFinEquiv

/-- Linear isometry identifying `SPPIDState n p m` with `EuclideanSpace ℝ (Fin (n + (p + m)))`. -/
def sppidStateFinEquiv (n p m : ℕ) :
    SPPIDState n p m ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + (p + m))) where
  toFun z := WithLp.toLp 2 (z.ofLp ∘ (equivSPPIDIdx n p m).symm)
  invFun w := WithLp.toLp 2 (w.ofLp ∘ equivSPPIDIdx n p m)
  left_inv z := by ext i; simp
  right_inv w := by ext i; simp
  map_add' _ _ := by ext i; rfl
  map_smul' _ _ := by ext i; rfl
  norm_map' z := by
    simp only [EuclideanSpace.norm_eq]
    exact congrArg Real.sqrt (Equiv.sum_comp (equivSPPIDIdx n p m).symm fun i ↦ ‖z.ofLp i‖ ^ 2)

theorem sppidStateFinEquiv_def {n p m : ℕ} (z : SPPIDState n p m) :
    sppidStateFinEquiv n p m z = WithLp.toLp 2 (z.ofLp ∘ (equivSPPIDIdx n p m).symm) := by rfl

@[simp, grind =] theorem sppidStateFinEquiv_apply {n p m : ℕ} (z : SPPIDState n p m)
    (k : Fin (n + (p + m))) :
    sppidStateFinEquiv n p m z k = z ((equivSPPIDIdx n p m).symm k) := by rfl

@[simp, grind =] theorem sppidStateFinEquiv_symm_apply {n p m : ℕ}
    (w : EuclideanSpace ℝ (Fin (n + (p + m)))) (i : Fin n ⊕ (Fin p ⊕ Fin m)) :
    (sppidStateFinEquiv n p m).symm w i = w (equivSPPIDIdx n p m i) := by rfl

/-- Global block-diagonal metric matrix
`P_glob = diag(I_n + k_d^eq Aᵀ A, (k_i^eq)⁻¹ I_p, (k_i^in k_p^in)⁻¹ I_m)` on `SPPIDState n p m`
(`eq_ineq_constraints.tex:296`). -/
def sppidGlobalMetricMatrix {n p m : ℕ} (A : Matrix (Fin p) (Fin n) ℝ)
    (kDeq kIeq kPin kIin : ℝ) :
    Matrix (Fin n ⊕ (Fin p ⊕ Fin m)) (Fin n ⊕ (Fin p ⊕ Fin m)) ℝ :=
  Matrix.fromBlocks (1 + kDeq • (Aᵀ * A)) 0 0
    (Matrix.fromBlocks (kIeq⁻¹ • 1) 0 0 ((kIin * kPin)⁻¹ • 1))

theorem sppidGlobalMetricMatrix_def {n p m : ℕ} (A : Matrix (Fin p) (Fin n) ℝ)
    (kDeq kIeq kPin kIin : ℝ) : sppidGlobalMetricMatrix (m := m) A kDeq kIeq kPin kIin =
      Matrix.fromBlocks (1 + kDeq • (Aᵀ * A)) 0 0
        (Matrix.fromBlocks (kIeq⁻¹ • 1) 0 0 ((kIin * kPin)⁻¹ • 1)) := by rfl

theorem posSemidef_fromBlocks_diag {α β : Type*} [Finite α] [Finite β]
    {A : Matrix α α ℝ} {D : Matrix β β ℝ}
    (hA : A.PosSemidef) (hD : D.PosSemidef) : (Matrix.fromBlocks A 0 0 D).PosSemidef := by
  classical
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr ?_, fun v ↦ ?_⟩
  · simp only [Matrix.IsSymm, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
      (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian).eq,
      (Matrix.isHermitian_iff_isSymm.mp hD.isHermitian).eq]
  · have hsum : star v ⬝ᵥ (Matrix.fromBlocks A 0 0 D) *ᵥ v =
        star (v ∘ Sum.inl) ⬝ᵥ A *ᵥ (v ∘ Sum.inl) + star (v ∘ Sum.inr) ⬝ᵥ D *ᵥ (v ∘ Sum.inr) := by
      simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type]
    rw [hsum]
    exact add_nonneg (hA.dotProduct_mulVec_nonneg _) (hD.dotProduct_mulVec_nonneg _)

theorem posDef_fromBlocks_diag {α β : Type*} [Finite α] [Finite β]
    {A : Matrix α α ℝ} {D : Matrix β β ℝ}
    (hA : A.PosDef) (hD : D.PosDef) : (Matrix.fromBlocks A 0 0 D).PosDef := by
  classical
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨(posSemidef_fromBlocks_diag hA.posSemidef hD.posSemidef).isHermitian, fun v hv ↦ ?_⟩
  have hsum : star v ⬝ᵥ (Matrix.fromBlocks A 0 0 D) *ᵥ v =
      star (v ∘ Sum.inl) ⬝ᵥ A *ᵥ (v ∘ Sum.inl) + star (v ∘ Sum.inr) ⬝ᵥ D *ᵥ (v ∘ Sum.inr) := by
    simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type]
  rw [hsum]
  by_cases h1 : v ∘ Sum.inl = 0
  · have h2 : v ∘ Sum.inr ≠ 0 := fun h2 ↦ hv (funext fun i ↦ by
      rcases i with i | j; exacts [congrFun h1 i, congrFun h2 j])
    have hA0 : star (v ∘ Sum.inl) ⬝ᵥ A *ᵥ (v ∘ Sum.inl) = 0 := by simp [h1]
    linarith [hD.dotProduct_mulVec_pos h2]
  · exact add_pos_of_pos_of_nonneg (hA.dotProduct_mulVec_pos h1)
      (hD.posSemidef.dotProduct_mulVec_nonneg _)

theorem sppidGlobalMetricMatrix_posDef {n p m : ℕ} (A : Matrix (Fin p) (Fin n) ℝ)
    {kDeq kIeq kPin kIin : ℝ} (hkDeq : 0 ≤ kDeq) (hkIeq : 0 < kIeq)
    (hkPin : 0 < kPin) (hkIin : 0 < kIin) :
    (sppidGlobalMetricMatrix (m := m) A kDeq kIeq kPin kIin).PosDef := by
  have hM : (1 + kDeq • (Aᵀ * A)).PosDef := by
    have hm := sppidMetricMatrix_posDef (affineEqMap A 0) hkDeq 0
    rwa [sppidMetricMatrix_affineEqMap] at hm
  exact posDef_fromBlocks_diag hM (posDef_fromBlocks_diag
    (Matrix.PosDef.one.smul (inv_pos.mpr hkIeq))
    (Matrix.PosDef.one.smul (inv_pos.mpr (mul_pos hkIin hkPin))))

theorem sppidGlobalMetricMatrix_toEuclideanLin_sppidPack {n p m : ℕ}
    (A : Matrix (Fin p) (Fin n) ℝ) (kDeq kIeq kPin kIin : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (ν : EuclideanSpace ℝ (Fin p))
    (ξ : EuclideanSpace ℝ (Fin m)) :
    (sppidGlobalMetricMatrix (m := m) A kDeq kIeq kPin kIin).toEuclideanLin (sppidPack x ν ξ) =
      sppidPack ((1 + kDeq • (Aᵀ * A)).toEuclideanLin x) (kIeq⁻¹ • ν) ((kIin * kPin)⁻¹ • ξ) := by
  ext (i | (i | j)) <;>
    simp [sppidGlobalMetricMatrix_def, sppidPack_def, Matrix.toEuclideanLin,
      Matrix.fromBlocks_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]

theorem weightedNorm_sppidGlobalMetricMatrix_sq {n p m : ℕ} (A : Matrix (Fin p) (Fin n) ℝ)
    {kDeq kIeq kPin kIin : ℝ} (hkDeq : 0 ≤ kDeq) (hkIeq : 0 < kIeq)
    (hkPin : 0 < kPin) (hkIin : 0 < kIin) (zStar z : SPPIDState n p m) :
    (sppidGlobalMetricMatrix (m := m) A kDeq kIeq kPin kIin).weightedNorm (z - zStar) ^ 2 =
      2 * sppidLyapunov A kDeq kIeq kPin kIin zStar z := by
  have hP := sppidGlobalMetricMatrix_posDef (m := m) A hkDeq hkIeq hkPin hkIin
  rw [Matrix.weightedNorm_sq_of_posSemidef hP.posSemidef,
    show z - zStar = sppidPack (sppidPrimal z - sppidPrimal zStar) (sppidNu z - sppidNu zStar)
      (sppidXi z - sppidXi zStar) from by ext (i | (i | j)) <;> rfl,
    sppidGlobalMetricMatrix_toEuclideanLin_sppidPack, inner_sppidPack, real_inner_smul_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    sppidLyapunov_def]
  ring

private lemma inner_jac_tr_diff_le {n m : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hg_conv : ∀ j, ConvexOn ℝ Set.univ (fun x ↦ g x j))
    (hg_diff : ∀ j, Differentiable ℝ (fun x ↦ g x j))
    (x y : EuclideanSpace ℝ (Fin n)) {μ₁ μ₂ : EuclideanSpace ℝ (Fin m)}
    (hμ₁ : ∀ j, 0 ≤ μ₁ j) (hμ₂ : ∀ j, 0 ≤ μ₂ j) :
    -⟪x - y, (jacobianMatrix g x)ᵀ.toEuclideanLin μ₁ - (jacobianMatrix g y)ᵀ.toEuclideanLin μ₂⟫ ≤
      ⟪g x - g y, μ₂ - μ₁⟫ := by
  have hbound : ∀ (u v : EuclideanSpace ℝ (Fin n)) {μ : EuclideanSpace ℝ (Fin m)},
      (∀ j, 0 ≤ μ j) → ⟪u - v, (jacobianMatrix g v)ᵀ.toEuclideanLin μ⟫ ≤ ⟪g u - g v, μ⟫ :=
    fun u v μ hμ ↦ by
      rw [jacobianMatrix_transpose_toEuclideanLin_eq_sum, inner_sum, PiLp.inner_apply]
      refine Finset.sum_le_sum fun j _ ↦ ?_; rw [real_inner_smul_right, real_inner_comm]
      have hgj := (hg_conv j).add_inner_le_of_hasFDerivAt (hg_diff j v).hasGradientAt.hasFDerivAt u
      simpa only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial, mul_comm (μ j)] using
        mul_le_mul_of_nonneg_left (by linarith :
          ⟪gradient (fun w ↦ g w j) v, u - v⟫ ≤ g u j - g v j) (hμ j)
  have h1 := hbound x y hμ₂
  have h2 := hbound y x hμ₁
  rw [show y - x = -(x - y) by abel, inner_neg_left,
    show g y - g x = -(g x - g y) by abel, inner_neg_left] at h2
  rw [inner_sub_right, inner_sub_right]; linarith

/-- **Global monotonicity / weak-contraction pairing** for convex `sppidField` in `P_glob`:
for any `z₁ z₂ : SPPIDState n p m`, `⟪z₁ - z₂, P_glob (F z₁ - F z₂)⟫ ≤ 0`. -/
theorem sppidField_global_inner_le {n p m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {A : Matrix (Fin p) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin p)}
    (hass : Assumption1 f g A b) {kPeq kIeq kDeq kPin kIin : ℝ}
    (hkPeq : 0 ≤ kPeq) (hkIeq : 0 < kIeq) (hkDeq : 0 ≤ kDeq) (hkPin : 0 < kPin) (hkIin : 0 < kIin)
    (z₁ z₂ : SPPIDState n p m) :
    let F := sppidField f (affineEqMap A b) g kPeq kIeq kDeq kPin kIin
    let P := sppidGlobalMetricMatrix (m := m) A kDeq kIeq kPin kIin
    ⟪z₁ - z₂, P.toEuclideanLin (F z₁ - F z₂)⟫ ≤ 0 := by
  intro F P
  let h := affineEqMap A b; let M := 1 + kDeq • (Aᵀ * A)
  let x₁ := sppidPrimal z₁; let ν₁ := sppidNu z₁; let ξ₁ := sppidXi z₁
  let x₂ := sppidPrimal z₂; let ν₂ := sppidNu z₂; let ξ₂ := sppidXi z₂
  let r₁ := reluVec (ξ₁ + kPin • g x₁); let r₂ := reluVec (ξ₂ + kPin • g x₂)
  have hass' := assumption1_iff.mp hass
  have hf_diff : Differentiable ℝ f := hass'.2.1.differentiable one_ne_zero
  have hg_diff : ∀ j, Differentiable ℝ (fun y ↦ g y j) := fun j ↦
    (EuclideanSpace.proj (𝕜 := ℝ) j).differentiable.comp (hass'.2.2.2.1.differentiable one_ne_zero)
  have hMM : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp
    (by have hu := sppidMetricMatrix_isUnit h hkDeq 0; rwa [sppidMetricMatrix_affineEqMap] at hu))
  have hMp : ∀ z, M.toEuclideanLin (sppidPrimal (F z)) = -(gradient f (sppidPrimal z) +
      Aᵀ.toEuclideanLin (sppidNu z + kPeq • h (sppidPrimal z)) +
      (jacobianMatrix g (sppidPrimal z))ᵀ.toEuclideanLin
        (reluVec (sppidXi z + kPin • g (sppidPrimal z)))) := fun z ↦ by
    rw [sppidPrimal_sppidField, sppidPrimalField_def, sppidMetricMatrix_affineEqMap,
      jacobianMatrix_affineEqMap, map_neg, ← Matrix.mul_toEuclideanLin_apply, hMM]
    simp [h, affineEqMap_def, Matrix.toEuclideanLin, Matrix.toLpLin_one]
  rw [show z₁ - z₂ = sppidPack (x₁ - x₂) (ν₁ - ν₂) (ξ₁ - ξ₂) from by
      ext (i | (i | j)) <;> rfl,
    show F z₁ - F z₂ = sppidPack (sppidPrimal (F z₁) - sppidPrimal (F z₂))
      (sppidNu (F z₁) - sppidNu (F z₂)) (sppidXi (F z₁) - sppidXi (F z₂)) from by
      ext (i | (i | j)) <;> rfl,
    sppidGlobalMetricMatrix_toEuclideanLin_sppidPack, inner_sppidPack, map_sub M.toEuclideanLin]
  have hmono_f : 0 ≤ ⟪x₁ - x₂, gradient f x₁ - gradient f x₂⟫ := by
    have hm := TauCeti.mul_norm_sq_le_inner_grad_sub_of_strongConvexOn
      (strongConvexOn_zero.mpr hass'.1) (fun w ↦ (hf_diff w).hasGradientAt.hasFDerivAt) x₁ x₂
    rwa [zero_mul, real_inner_comm] at hm
  have hnu : ⟪ν₁ - ν₂, kIeq⁻¹ • (sppidNu (F z₁) - sppidNu (F z₂))⟫ =
      ⟪ν₁ - ν₂, A.toEuclideanLin (x₁ - x₂)⟫ := by
    rw [sppidNu_sppidField, sppidNu_sppidField, sppidEqDualField_def, sppidEqDualField_def,
      ← smul_sub, smul_smul, inv_mul_cancel₀ hkIeq.ne', one_smul]
    simp only [affineEqMap_apply, map_sub]
    exact congrArg (inner ℝ (ν₁ - ν₂)) (by change A.toEuclideanLin (sppidPrimal z₁) - b -
      (A.toEuclideanLin (sppidPrimal z₂) - b) = A.toEuclideanLin x₁ - A.toEuclideanLin x₂; abel)
  have hxi : ⟪ξ₁ - ξ₂, (kIin * kPin)⁻¹ • (sppidXi (F z₁) - sppidXi (F z₂))⟫ =
      -(kPin⁻¹) * ⟪ξ₁ - ξ₂, (ξ₁ - ξ₂) - (r₁ - r₂)⟫ := by
    rw [sppidXi_sppidField, sppidXi_sppidField, antiWindupIneqField_def, antiWindupIneqField_def,
      ← smul_sub, smul_smul, real_inner_smul_right]
    have heq : (r₁ - ξ₁) - (r₂ - ξ₂) = -((ξ₁ - ξ₂) - (r₁ - r₂)) := by abel
    rw [heq, inner_neg_right]; field_simp [hkIin.ne', hkPin.ne']
  have heq_cancel : -⟪x₁ - x₂, Aᵀ.toEuclideanLin (ν₁ + kPeq • h x₁) -
      Aᵀ.toEuclideanLin (ν₂ + kPeq • h x₂)⟫ + ⟪ν₁ - ν₂, A.toEuclideanLin (x₁ - x₂)⟫ =
      -kPeq * ‖A.toEuclideanLin (x₁ - x₂)‖ ^ 2 := by
    rw [← map_sub Aᵀ.toEuclideanLin, show (ν₁ + kPeq • h x₁) - (ν₂ + kPeq • h x₂) =
        (ν₁ - ν₂) + kPeq • A.toEuclideanLin (x₁ - x₂) by
      simp only [h, affineEqMap_apply, map_sub, smul_sub]; abel,
      ← Matrix.conjTranspose_eq_transpose_of_trivial A,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
      inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_comm (A.toEuclideanLin (x₁ - x₂)) (ν₁ - ν₂)]
    ring
  have hg_bd := inner_jac_tr_diff_le hass'.2.2.1 hg_diff x₁ x₂
    (reluVec_nonneg (ξ₁ + kPin • g x₁)) (reluVec_nonneg (ξ₂ + kPin • g x₂))
  have hrel := reluVec_constraint_bound_general hkPin ξ₁ ξ₂ (g x₁) (g x₂)
  have hcomb := reluVec_lyapunov_combine kPin (ξ₁ - ξ₂) 0 (r₁ - r₂)
  simp only [sub_zero] at hcomb
  have hcomb' : -(kPin⁻¹) * ‖r₁ - r₂‖ ^ 2 + kPin⁻¹ * ⟪ξ₁ - ξ₂, r₁ - r₂⟫ -
      kPin⁻¹ * ⟪ξ₁ - ξ₂, (ξ₁ - ξ₂) - (r₁ - r₂)⟫ = -(kPin⁻¹) * ‖(r₁ - r₂) - (ξ₁ - ξ₂)‖ ^ 2 := by
    simpa only [sub_zero] using hcomb
  have hsplit : -(gradient f x₁ + Aᵀ.toEuclideanLin (ν₁ + kPeq • h x₁) +
        (jacobianMatrix g x₁)ᵀ.toEuclideanLin r₁) -
      -(gradient f x₂ + Aᵀ.toEuclideanLin (ν₂ + kPeq • h x₂) +
        (jacobianMatrix g x₂)ᵀ.toEuclideanLin r₂) =
      -(gradient f x₁ - gradient f x₂) -
      (Aᵀ.toEuclideanLin (ν₁ + kPeq • h x₁) - Aᵀ.toEuclideanLin (ν₂ + kPeq • h x₂)) -
      ((jacobianMatrix g x₁)ᵀ.toEuclideanLin r₁ - (jacobianMatrix g x₂)ᵀ.toEuclideanLin r₂) := by
    abel
  have h_prim : ⟪x₁ - x₂, M.toEuclideanLin (sppidPrimal (F z₁)) -
        M.toEuclideanLin (sppidPrimal (F z₂))⟫ =
      -⟪x₁ - x₂, gradient f x₁ - gradient f x₂⟫ -
      ⟪x₁ - x₂, Aᵀ.toEuclideanLin (ν₁ + kPeq • h x₁) - Aᵀ.toEuclideanLin (ν₂ + kPeq • h x₂)⟫ -
      ⟪x₁ - x₂, (jacobianMatrix g x₁)ᵀ.toEuclideanLin r₁ -
        (jacobianMatrix g x₂)ᵀ.toEuclideanLin r₂⟫ := by
    rw [hMp z₁, hMp z₂]
    dsimp only [x₁, x₂, ν₁, ν₂, r₁, r₂]
    rw [hsplit, inner_sub_right, inner_sub_right, inner_neg_right]
  rw [h_prim, hnu, hxi]
  linarith [mul_nonneg hkPeq (sq_nonneg ‖A.toEuclideanLin (x₁ - x₂)‖),
    mul_nonneg (inv_nonneg.mpr hkPin.le) (sq_nonneg ‖(r₁ - r₂) - (ξ₁ - ξ₂)‖)]

/-- **Global weak contraction (non-expansiveness) in `P_glob`**: along any two trajectories
`z₁, z₂` of convex SPPID on `[0, ∞)`, `P_glob.weightedNorm (z₁ t - z₂ t)` is antitone on
`[0, ∞)`. -/
theorem sppid_global_weak_contraction {n p m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {A : Matrix (Fin p) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin p)}
    (hass : Assumption1 f g A b) {kPeq kIeq kDeq kPin kIin : ℝ}
    (hkPeq : 0 ≤ kPeq) (hkIeq : 0 < kIeq) (hkDeq : 0 ≤ kDeq) (hkPin : 0 < kPin) (hkIin : 0 < kIin)
    {z₁ z₂ : ℝ → SPPIDState n p m}
    (hz₁ : ∀ t ≥ 0, HasDerivWithinAt z₁
      (sppidField f (affineEqMap A b) g kPeq kIeq kDeq kPin kIin (z₁ t)) (Set.Ici 0) t)
    (hz₂ : ∀ t ≥ 0, HasDerivWithinAt z₂
      (sppidField f (affineEqMap A b) g kPeq kIeq kDeq kPin kIin (z₂ t)) (Set.Ici 0) t) :
    AntitoneOn (fun t ↦ (sppidGlobalMetricMatrix (m := m) A kDeq kIeq kPin kIin).weightedNorm
      (z₁ t - z₂ t)) (Set.Ici 0) := by
  let P := sppidGlobalMetricMatrix (m := m) A kDeq kIeq kPin kIin
  let P_clm := Matrix.toEuclideanCLM (𝕜 := ℝ) P
  let F := sppidField f (affineEqMap A b) g kPeq kIeq kDeq kPin kIin
  have hP := sppidGlobalMetricMatrix_posDef (m := m) A hkDeq hkIeq hkPin hkIin
  intro s hs t _ hst
  let V : ℝ → ℝ := fun u ↦ P.weightedNorm (z₁ u - z₂ u) ^ 2
  have hV_eq : V = fun u ↦ ⟪z₁ u - z₂ u, P_clm (z₁ u - z₂ u)⟫ := funext fun u ↦ by
    dsimp only [V, P_clm]
    rw [Matrix.weightedNorm_sq_of_posSemidef hP.posSemidef, Matrix.toEuclideanCLM_apply]
  have hdiff : ∀ r ∈ Set.Ici s, HasDerivWithinAt (fun u ↦ z₁ u - z₂ u)
      (F (z₁ r) - F (z₂ r)) (Set.Ici s) r := fun r hr ↦
    ((hz₁ r (hs.trans hr)).sub (hz₂ r (hs.trans hr))).mono (Set.Ici_subset_Ici.mpr hs)
  have hV_cont : ContinuousOn V (Set.Ici s) := fun r hr ↦ by
    rw [hV_eq]
    exact (Continuous.inner continuous_id P_clm.continuous).continuousAt.comp_continuousWithinAt
      (hdiff r hr).continuousWithinAt
  have hV_deriv : ∀ r ∈ Set.Ici s,
      HasDerivWithinAt V (2 * ⟪z₁ r - z₂ r, P.toEuclideanLin (F (z₁ r) - F (z₂ r))⟫)
        (Set.Ici r) r := fun r hr ↦ by
    rw [hV_eq]
    have hd := (hdiff r hr).mono (Set.Ici_subset_Ici.mpr hr)
    refine (hd.inner ℝ (P_clm.hasFDerivAt.comp_hasDerivWithinAt r hd)).congr_deriv ?_
    simp only [Function.comp_def, P_clm, Matrix.toEuclideanCLM_apply]
    rw [Matrix.inner_toEuclideanLin_comm hP.isHermitian, real_inner_comm (P.toEuclideanLin _),
      ← two_mul]
  have hgron := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (lam := 0) hV_cont hV_deriv
    (fun r _ ↦ by
      rw [neg_zero, zero_mul]
      exact mul_nonpos_of_nonneg_of_nonpos zero_le_two
        (sppidField_global_inner_le hass hkPeq hkIeq hkDeq hkPin hkIin (z₁ r) (z₂ r)))
    hst
  simp only [neg_zero, zero_mul, Real.exp_zero, mul_one, V] at hgron
  exact (abs_le_of_sq_le_sq' hgron (Matrix.weightedNorm_nonneg P (z₁ s - z₂ s))).2

end GlobalMetricAndContraction

/-! ### 2. KKT Uniqueness and Matrix / Calculus Helpers -/

section SharedLocalHelpers

private lemma isStrictGlobalMin_of_isStrictLocalMinOn_convex {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {S : Set E} {xStar : E}
    (hS : Convex ℝ S) (hf : ConvexOn ℝ Set.univ f)
    (hloc : Optimization.IsStrictLocalMinOn f S xStar) :
    ∀ y ∈ S, y ≠ xStar → f xStar < f y := by
  obtain ⟨hxStar_S, hev⟩ := (Optimization.isStrictLocalMinOn_iff f S xStar).mp hloc
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp hev
  intro y hyS hy_ne
  have hyn : 0 < ‖y - xStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy_ne)
  let t : ℝ := min (1 / 2 : ℝ) (r / (2 * ‖y - xStar‖))
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_le_one : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
  let z := (1 - t) • xStar + t • y
  have hz_S : z ∈ S := hS hxStar_S hyS (sub_nonneg.mpr ht_le_one) ht_pos.le (sub_add_cancel 1 t)
  have hz_sub : z - xStar = t • (y - xStar) := by dsimp only [z]; module
  have hz_ne : z ≠ xStar := fun h0 ↦ by
    rw [h0, sub_self, eq_comm, smul_eq_zero] at hz_sub
    exact hz_sub.elim (ne_of_gt ht_pos) (sub_ne_zero.mpr hy_ne)
  have hz_ball : z ∈ Metric.ball xStar r := by
    rw [Metric.mem_ball, dist_eq_norm, hz_sub, norm_smul, Real.norm_of_nonneg ht_pos.le]
    have h1 : t * ‖y - xStar‖ ≤ (r / (2 * ‖y - xStar‖)) * ‖y - xStar‖ :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
    have h2 : (r / (2 * ‖y - xStar‖)) * ‖y - xStar‖ = r / 2 := by field_simp [hyn.ne']
    linarith
  have hlt : f xStar < f z := hball hz_ball hz_S hz_ne
  have hconv := hf.2 (mem_univ xStar) (mem_univ y) (sub_nonneg.mpr ht_le_one) ht_pos.le
    (sub_add_cancel 1 t)
  change f z ≤ (1 - t) * f xStar + t * f y at hconv
  exact lt_of_mul_lt_mul_left (by linarith : t * f xStar < t * f y) ht_pos.le

/-- **Uniqueness of the KKT point** (`eq_ineq_constraints.tex:293`): under convexity,
`ContDiffAt ℝ 2` at `x⋆`, strict complementarity, LICQ, and SOSC at a KKT point `z⋆`,
`kktStateSet = {z⋆}`. -/
theorem unique_kkt_of_convex_sosc_licq {n p m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {A : Matrix (Fin p) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin p)}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : ∀ y, DifferentiableAt ℝ f y)
    (hg_conv : ∀ j, ConvexOn ℝ Set.univ (fun y ↦ g y j))
    (hg_diff : ∀ j y, DifferentiableAt ℝ (fun w ↦ g w j) y)
    {xStar : EuclideanSpace ℝ (Fin n)} {νStar : EuclideanSpace ℝ (Fin p)}
    {ξStar : EuclideanSpace ℝ (Fin m)}
    (hf₂ : ContDiffAt ℝ 2 f xStar) (hg₂ : ∀ j, ContDiffAt ℝ 2 (fun y ↦ g y j) xStar)
    (hkkt : IsKKT f (affineEqMap A b) g xStar νStar ξStar)
    (hlicq : HasLICQ (affineEqMap A b) g xStar)
    (hsosc : HasSOSC f (affineEqMap A b) g xStar νStar ξStar) :
    ∀ z : SPPIDState n p m,
      z ∈ kktStateSet f (affineEqMap A b) g ↔ z = sppidPack xStar νStar ξStar := by
  let h := affineEqMap A b
  have hh₂ : ∀ i, ContDiffAt ℝ 2 (fun y ↦ h y i) xStar := fun i ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp xStar
      (contDiff_affineEqMap A b).contDiffAt)
  have hloc := HasSOSC.isStrictLocalMinOn hf₂ hh₂ hg₂ hkkt hsosc
  have hglob := isStrictGlobalMin_of_isStrictLocalMinOn_convex
    (convex_feasibleSet_of_convex_affine A b (affineEqMap_apply A b) hg_conv) hf_conv hloc
  intro z; refine ⟨fun hz ↦ ?_, fun heq ↦ heq ▸ (sppidPack_mem_kktStateSet_iff _ _ _).mpr hkkt⟩
  rw [mem_kktStateSet_iff] at hz
  obtain ⟨hx_mem, hx_min⟩ := kkt_sufficient_of_convex A b (affineEqMap_apply A b) hf_conv hg_conv
    (hf_diff (sppidPrimal z)) (fun j ↦ hg_diff j (sppidPrimal z)) hz
  have hx_eq : sppidPrimal z = xStar := by
    by_contra hne
    exact absurd (hglob (sppidPrimal z) hx_mem hne)
      (not_lt.mpr (hx_min (Optimization.IsStrictLocalMinOn.mem hloc)))
  have hkkt' : IsKKT f h g xStar (sppidNu z) (sppidXi z) := hx_eq ▸ hz
  obtain ⟨hν, hξ⟩ := hkkt'.unique_multipliers_of_hasLICQ hkkt hlicq
  rw [← sppidPack_eta z, hx_eq, hν, hξ]

theorem posDef_of_symm_inner_pos {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsSymm)
    (hpos : ∀ v : EuclideanSpace ℝ (Fin d), v ≠ 0 → 0 < ⟪v, M.toEuclideanLin v⟫) : M.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr hM, fun x hx ↦ ?_⟩
  rw [show star x ⬝ᵥ M *ᵥ x = ⟪WithLp.toLp 2 x, M.toEuclideanLin (WithLp.toLp 2 x)⟫ from by
    rw [star_trivial, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; rfl]
  exact hpos (WithLp.toLp 2 x) fun h0 ↦ hx (congrArg WithLp.ofLp h0)

theorem posDef_eigenvalue_loewner_bounds {d : ℕ} [NeZero d] {M : Matrix (Fin d) (Fin d) ℝ}
    (hM_pd : M.PosDef) : 0 < hM_pd.isHermitian.minEigenvalue ∧
      0 < hM_pd.isHermitian.maxEigenvalue ∧
      hM_pd.isHermitian.minEigenvalue • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ M ∧
      M ≤ hM_pd.isHermitian.maxEigenvalue • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have hM := hM_pd.isHermitian
  refine ⟨hM_pd.minEigenvalue_pos, hM_pd.minEigenvalue_pos.trans_le
    hM.minEigenvalue_le_maxEigenvalue, ?_, ?_⟩
  · rw [Matrix.le_iff_forall_inner_toEuclideanLin_le
      (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_one.smul _)) hM]; intro u
    rw [show (hM.minEigenvalue • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin u =
        hM.minEigenvalue • u from by ext i; simp [Matrix.toEuclideanLin],
      real_inner_smul_right, real_inner_self_eq_norm_sq]
    simpa only [RCLike.re_to_real] using hM.minEigenvalue_mul_norm_sq_le_re_inner u
  · rw [Matrix.le_iff_forall_inner_toEuclideanLin_le hM
      (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_one.smul _))]; intro u
    rw [show (hM.maxEigenvalue • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin u =
        hM.maxEigenvalue • u from by ext i; simp [Matrix.toEuclideanLin],
      real_inner_smul_right, real_inner_self_eq_norm_sq]
    simpa only [RCLike.re_to_real] using hM.re_inner_le_maxEigenvalue_mul_norm_sq u

theorem contDiffAt_gradient {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hφ : ContDiffAt ℝ 2 φ x) : ContDiffAt ℝ 1 (gradient φ) x :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.contDiffAt.comp x
    (hφ.fderiv_right (m := 1) (by norm_num))

theorem hasFDerivAt_gradient {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hφ : ContDiffAt ℝ 2 φ x) :
    HasFDerivAt (gradient φ)
      (Optimization.hessianMatrix φ x).toEuclideanLin.toContinuousLinearMap x :=
  ((contDiffAt_gradient hφ).differentiableAt one_ne_zero).hasFDerivAt.congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ (hessianMatrix_toEuclideanLin_apply hφ v).symm)

theorem inner_sub_le_of_logNorm_ball {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.PosDef)
    (γ_rate : ℝ) {w₀ : EuclideanSpace ℝ (Fin d)} {r₀ : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF_cd : ContDiffOn ℝ 1 F (Metric.ball w₀ r₀))
    (hmu : ∀ x ∈ Metric.ball w₀ r₀, weightedLogNorm P (jacobianMatrix F x) ≤ -γ_rate)
    {u : EuclideanSpace ℝ (Fin d)} (hw₀ : w₀ ∈ Metric.ball w₀ r₀) (hu : u ∈ Metric.ball w₀ r₀) :
    ⟪u - w₀, P.toEuclideanLin (F u - F w₀)⟫ ≤ -γ_rate * Matrix.weightedNorm P (u - w₀) ^ 2 := by
  let seg : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ w₀ + s • (u - w₀)
  let K : ℝ := -γ_rate * Matrix.weightedNorm P (u - w₀) ^ 2
  let ψ : ℝ → ℝ := fun s ↦ ⟪u - w₀, (Matrix.toEuclideanCLM (𝕜 := ℝ) P) (F (seg s))⟫ - K * s
  have hseg_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1, seg s ∈ Metric.ball w₀ r₀ := fun s hs ↦
    (convex_ball w₀ r₀).add_smul_sub_mem hw₀ hu hs
  have hψ_der : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ψ
      (⟪u - w₀, (P * jacobianMatrix F (seg s)).toEuclideanLin (u - w₀)⟫ - K) s := fun s hs ↦ by
    have hseg_d : HasDerivAt seg (u - w₀) s :=
      (((hasDerivAt_id s).smul_const (u - w₀)).const_add w₀).congr_deriv (by simp)
    have hF_diff := (hF_cd.contDiffAt (Metric.isOpen_ball.mem_nhds
      (hseg_mem s hs))).differentiableAt one_ne_zero
    refine (((hasDerivAt_const s (u - w₀)).inner ℝ ((Matrix.toEuclideanCLM (𝕜 := ℝ)
      P).hasFDerivAt.comp_hasDerivAt s (hF_diff.hasFDerivAt.comp_hasDerivAt s hseg_d))).sub
      ((hasDerivAt_id s).const_mul K)).congr_deriv ?_
    simp only [inner_zero_left, add_zero, Matrix.toEuclideanCLM_apply, mul_one,
      ← jacobianMatrix_toEuclideanLin_apply hF_diff, ← Matrix.mul_toEuclideanLin_apply]
  have hle := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
    (fun s hs ↦ (hψ_der s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hψ_der s (interior_subset hs)).hasDerivWithinAt)
    (fun s hs ↦ by
      have h1 := (inner_toEuclideanLin_le_weightedLogNorm hP (jacobianMatrix F (seg s))
        (u - w₀)).trans (mul_le_mul_of_nonneg_right (hmu (seg s) (hseg_mem s (interior_subset hs)))
        (sq_nonneg _))
      dsimp only [K]; linarith)
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  dsimp only [ψ, seg] at hle
  rw [zero_smul, add_zero, one_smul, add_sub_cancel, mul_zero, sub_zero, mul_one,
    Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply] at hle
  rw [map_sub, inner_sub_right]; linarith

theorem lmi_fromBlocks_diag {α β : Type*} [Fintype α] [Fintype β]
    {A : Matrix α α ℝ} {D : Matrix β β ℝ} {P₁ : Matrix α α ℝ} {P₂ : Matrix β β ℝ}
    {b : ℝ} (h1 : Aᵀ * P₁ + P₁ * A ≤ (2 * b) • P₁)
    (h2 : Dᵀ * P₂ + P₂ * D ≤ (2 * b) • P₂) :
    (Matrix.fromBlocks A 0 0 D)ᵀ * (Matrix.fromBlocks P₁ 0 0 P₂) +
      (Matrix.fromBlocks P₁ 0 0 P₂) * (Matrix.fromBlocks A 0 0 D) ≤
        (2 * b) • (Matrix.fromBlocks P₁ 0 0 P₂) := by
  classical
  have hmul₁ : (Matrix.fromBlocks A 0 0 D)ᵀ * Matrix.fromBlocks P₁ 0 0 P₂ =
      Matrix.fromBlocks (Aᵀ * P₁) 0 0 (Dᵀ * P₂) := by
    simp only [Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.fromBlocks_multiply,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  have hmul₂ : Matrix.fromBlocks P₁ 0 0 P₂ * Matrix.fromBlocks A 0 0 D =
      Matrix.fromBlocks (P₁ * A) 0 0 (P₂ * D) := by
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  have hdiff : (2 * b) • Matrix.fromBlocks P₁ 0 0 P₂ -
      ((Matrix.fromBlocks A 0 0 D)ᵀ * Matrix.fromBlocks P₁ 0 0 P₂ +
        Matrix.fromBlocks P₁ 0 0 P₂ * Matrix.fromBlocks A 0 0 D) =
      Matrix.fromBlocks ((2 * b) • P₁ - (Aᵀ * P₁ + P₁ * A)) 0 0
        ((2 * b) • P₂ - (Dᵀ * P₂ + P₂ * D)) := by
    rw [hmul₁, hmul₂]; ext (i | j) (k | l) <;> simp
  rw [Matrix.le_iff, hdiff]
  exact posSemidef_fromBlocks_diag (Matrix.le_iff.mp h1) (Matrix.le_iff.mp h2)

theorem lmi_reindex {α β : Type*} [Fintype α] [Fintype β]
    {P S : Matrix α α ℝ} {b : ℝ} (hLMI : Sᵀ * P + P * S ≤ (2 * b) • P) (e : β ≃ α) :
    (S.reindex e.symm e.symm)ᵀ * (P.reindex e.symm e.symm) +
      (P.reindex e.symm e.symm) * (S.reindex e.symm e.symm) ≤
        (2 * b) • (P.reindex e.symm e.symm) := by
  classical
  rw [Matrix.le_iff] at hLMI ⊢
  convert hLMI.submatrix (e : β → α) using 1
  ext k l
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply, Equiv.symm_symm, smul_eq_mul]
  congr 1; congr 1
  · exact Equiv.sum_comp e fun j ↦ S j (e k) * P j (e l)
  · exact Equiv.sum_comp e fun j ↦ P (e k) j * S j (e l)

end SharedLocalHelpers

end

end Papers.arxiv_2609_31086
