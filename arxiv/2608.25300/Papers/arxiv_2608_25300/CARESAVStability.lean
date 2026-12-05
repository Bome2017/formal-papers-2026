module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bingcheng Hu, Zhaoxiang Li,
   "CARE-SAV: A Conditioning-Aware Random-Feature Framework for Energy-Stable Simulation of
   Gradient Flows", arXiv:2608.25300 (v1), https://arxiv.org/abs/2608.25300v1. Original paper
   Copyright © 2026 Bingcheng Hu, Zhaoxiang Li, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_25300.CARESAVScheme

/-!
# CARE-SAV Unconditional Unique Solvability, Energy Stability, and Mass Conservation

Formalization of the coupled block-matrix formulation and unconditional unique solvability of the
fully discrete CARE-SAV scheme, combined two-solve well-posedness, unconditional discrete
modified-energy dissipation, conditional discrete mass conservation, and a two-mode dissipative
mass-conserving witness.

## Main declarations

- **Block-system equivalence and unconditional unique solvability**:
  `careSAVBlockMatrix`, `careSAVBlockUnknown`, `careSAVBlockRhs`,
  `careSAVBlockMatrix_mulVec_eq_iff_isCARESAVStep`, `isUnit_careSAVBlockMatrix`,
  `eq_careSAVStep_of_isCARESAVStep`, `existsUnique_isCARESAVStep`,
  `isUnit_careSAVSystemMatrix_and_denom_ge_one`.
- **Discrete modified-energy stability and conditional mass conservation**:
  `careSAVDiscreteEnergy_sub_eq`, `careSAVDiscreteEnergy_dissipation_law`,
  `careSAVDiscreteEnergy_sub_nonpos`, `careSAVDiscreteEnergy_le`,
  `antitone_careSAVDiscreteEnergy_rollout`, `careSAVDiscreteMass`,
  `careSAVDiscreteMass_eq_of_isCARESAVStep`, `careSAVDiscreteMass_eq_of_vecMul_eq_zero`,
  `careSAVDiscreteMass_rollout`, `transpose_neg_careSAVWeakGramMatrix_mulVec_eq_zero`,
  `exists_careSAVRollout_dissipative_mass_conserving_fin2`.

## Source correspondence

- `CARE-SAV0824.tex` (`arXiv:2608.25300v1`):
  - Section 5.1 (`\label{thm:uus}`, and Appendix A `\label{pf:prop:well-posedness}`, lines
    595--663 and
    1305--1329): `careSAVBlockMatrix`, `careSAVBlockMatrix_mulVec_eq_iff_isCARESAVStep`,
    `isUnit_careSAVBlockMatrix`, `eq_careSAVStep_of_isCARESAVStep`, `existsUnique_isCARESAVStep`,
    `isUnit_careSAVSystemMatrix_and_denom_ge_one`.
  - Section 5.2 (`\label{thm:energy stability}`, lines 670--703):
    `careSAVDiscreteEnergy_sub_eq`, `careSAVDiscreteEnergy_dissipation_law`,
    `careSAVDiscreteEnergy_le`, `antitone_careSAVDiscreteEnergy_rollout`.
  - Section 5.2 (`\label{eq:main_cor1}`, lines 707--724):
    `careSAVDiscreteMass`, `careSAVDiscreteMass_eq_of_isCARESAVStep`,
    `careSAVDiscreteMass_eq_of_vecMul_eq_zero`, `careSAVDiscreteMass_rollout`,
    `transpose_neg_careSAVWeakGramMatrix_mulVec_eq_zero`,
    `exists_careSAVRollout_dissipative_mass_conserving_fin2`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace
open Matrix

namespace Papers.arxiv_2608_25300

/-! ### Private Euclidean and Matrix Inner-Product Helpers -/

private lemma euclidean_inner_eq_dotProduct {K : ℕ} (x y : EuclideanSpace ℝ (Fin K)) :
    ⟪x, y⟫_ℝ = dotProduct x.ofLp y.ofLp := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma euclidean_inner_toEuclideanLin_right {K : ℕ} (M : Matrix (Fin K) (Fin K) ℝ)
    (x y : EuclideanSpace ℝ (Fin K)) :
    ⟪x, M.toEuclideanLin y⟫_ℝ = dotProduct x.ofLp (M *ᵥ y.ofLp) := by
  rw [euclidean_inner_eq_dotProduct]
  rfl

private lemma isSymm_of_posSemidef_real {K : ℕ} {M : Matrix (Fin K) (Fin K) ℝ}
    (hM : M.PosSemidef) : M.IsSymm := by
  simpa [Matrix.IsHermitian, Matrix.IsSymm] using hM.isHermitian

private lemma dotProduct_mulVec_comm_of_isSymm {K : ℕ} {M : Matrix (Fin K) (Fin K) ℝ}
    (hM : M.IsSymm) (x y : Fin K → ℝ) :
    dotProduct x (M *ᵥ y) = dotProduct y (M *ᵥ x) := by
  calc
    dotProduct x (M *ᵥ y) = dotProduct (vecMul x M) y := dotProduct_mulVec x M y
    _ = dotProduct (Mᵀ *ᵥ x) y := by rw [← mulVec_transpose]
    _ = dotProduct (M *ᵥ x) y := by rw [hM.eq]
    _ = dotProduct y (M *ᵥ x) := dotProduct_comm _ _

private lemma euclidean_inner_toEuclideanLin_left_of_isSymm {K : ℕ}
    {M : Matrix (Fin K) (Fin K) ℝ} (hM : M.IsSymm) (x y : EuclideanSpace ℝ (Fin K)) :
    ⟪M.toEuclideanLin x, y⟫_ℝ = ⟪x, M.toEuclideanLin y⟫_ℝ := by
  rw [real_inner_comm, euclidean_inner_toEuclideanLin_right,
    euclidean_inner_toEuclideanLin_right, dotProduct_mulVec_comm_of_isSymm hM]

/-- Square coupled block matrix on `Fin K ⊕ Fin K ⊕ Unit` representing the linear CARE-SAV
system for `(c^{n+1}, d^{n+1/2}, r^{n+1})`. -/
noncomputable def careSAVBlockMatrix {K : ℕ} (L_K G_K : Matrix (Fin K) (Fin K) ℝ) (dt : ℝ)
    (b : EuclideanSpace ℝ (Fin K)) :
    Matrix (Fin K ⊕ Fin K ⊕ Unit) (Fin K ⊕ Fin K ⊕ Unit) ℝ :=
  Matrix.of fun row col ↦ match row, col with
    | Sum.inl i, Sum.inl j => if i = j then (dt)⁻¹ else 0
    | Sum.inl i, Sum.inr (Sum.inl j) => -G_K i j
    | Sum.inl _, Sum.inr (Sum.inr _) => 0
    | Sum.inr (Sum.inl i), Sum.inl j => -(1 / 2 : ℝ) * L_K i j
    | Sum.inr (Sum.inl i), Sum.inr (Sum.inl j) => if i = j then 1 else 0
    | Sum.inr (Sum.inl i), Sum.inr (Sum.inr _) => -(1 / 2 : ℝ) * b.ofLp i
    | Sum.inr (Sum.inr _), Sum.inl j => -(1 / 2 : ℝ) * b.ofLp j
    | Sum.inr (Sum.inr _), Sum.inr (Sum.inl _) => 0
    | Sum.inr (Sum.inr _), Sum.inr (Sum.inr _) => 1

theorem careSAVBlockMatrix_def {K : ℕ} (L_K G_K : Matrix (Fin K) (Fin K) ℝ) (dt : ℝ)
    (b : EuclideanSpace ℝ (Fin K)) :
    careSAVBlockMatrix L_K G_K dt b = Matrix.of fun row col ↦ match row, col with
      | Sum.inl i, Sum.inl j => if i = j then (dt)⁻¹ else 0
      | Sum.inl i, Sum.inr (Sum.inl j) => -G_K i j
      | Sum.inl _, Sum.inr (Sum.inr _) => 0
      | Sum.inr (Sum.inl i), Sum.inl j => -(1 / 2 : ℝ) * L_K i j
      | Sum.inr (Sum.inl i), Sum.inr (Sum.inl j) => if i = j then 1 else 0
      | Sum.inr (Sum.inl i), Sum.inr (Sum.inr _) => -(1 / 2 : ℝ) * b.ofLp i
      | Sum.inr (Sum.inr _), Sum.inl j => -(1 / 2 : ℝ) * b.ofLp j
      | Sum.inr (Sum.inr _), Sum.inr (Sum.inl _) => 0
      | Sum.inr (Sum.inr _), Sum.inr (Sum.inr _) => 1 := rfl

/-- Packing of a step unknown triple `(c, d, r)` into a block vector on
`Fin K ⊕ Fin K ⊕ Unit → ℝ`. -/
def careSAVBlockUnknown {K : ℕ} (c d : EuclideanSpace ℝ (Fin K)) (r : ℝ) :
    Fin K ⊕ Fin K ⊕ Unit → ℝ
  | Sum.inl i => c.ofLp i
  | Sum.inr (Sum.inl i) => d.ofLp i
  | Sum.inr (Sum.inr _) => r

theorem careSAVBlockUnknown_def {K : ℕ} (c d : EuclideanSpace ℝ (Fin K)) (r : ℝ) :
    careSAVBlockUnknown c d r = fun idx ↦ match idx with
      | Sum.inl i => c.ofLp i
      | Sum.inr (Sum.inl i) => d.ofLp i
      | Sum.inr (Sum.inr _) => r := rfl

@[simp, grind =] theorem careSAVBlockUnknown_inl {K : ℕ} (c d : EuclideanSpace ℝ (Fin K)) (r : ℝ)
    (i : Fin K) : careSAVBlockUnknown c d r (Sum.inl i) = c.ofLp i := rfl

@[simp, grind =] theorem careSAVBlockUnknown_inr_inl {K : ℕ} (c d : EuclideanSpace ℝ (Fin K))
    (r : ℝ) (i : Fin K) : careSAVBlockUnknown c d r (Sum.inr (Sum.inl i)) = d.ofLp i := rfl

@[simp, grind =] theorem careSAVBlockUnknown_inr_inr {K : ℕ} (c d : EuclideanSpace ℝ (Fin K))
    (r : ℝ) (u : Unit) : careSAVBlockUnknown c d r (Sum.inr (Sum.inr u)) = r := rfl

private lemma careSAVBlockUnknown_injective {K : ℕ} :
    Function.Injective (fun sol : EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K) × ℝ ↦
      careSAVBlockUnknown sol.1 sol.2.1 sol.2.2) := by
  rintro ⟨c₁, d₁, r₁⟩ ⟨c₂, d₂, r₂⟩ h
  have hc : c₁ = c₂ := by ext i; exact congrFun h (Sum.inl i)
  have hd : d₁ = d₂ := by ext i; exact congrFun h (Sum.inr (Sum.inl i))
  have hr : r₁ = r₂ := congrFun h (Sum.inr (Sum.inr ()))
  rw [hc, hd, hr]

/-- Right-hand side block vector on `Fin K ⊕ Fin K ⊕ Unit → ℝ` of the coupled CARE-SAV block
system. -/
noncomputable def careSAVBlockRhs {K : ℕ} (L_K : Matrix (Fin K) (Fin K) ℝ) (dt : ℝ)
    (b c_n : EuclideanSpace ℝ (Fin K)) (r_n : ℝ) : Fin K ⊕ Fin K ⊕ Unit → ℝ
  | Sum.inl i => (dt)⁻¹ * c_n.ofLp i
  | Sum.inr (Sum.inl i) => (1 / 2 : ℝ) * (L_K *ᵥ c_n.ofLp) i + (1 / 2 : ℝ) * r_n * b.ofLp i
  | Sum.inr (Sum.inr _) => r_n - (1 / 2 : ℝ) * dotProduct b.ofLp c_n.ofLp

theorem careSAVBlockRhs_def {K : ℕ} (L_K : Matrix (Fin K) (Fin K) ℝ) (dt : ℝ)
    (b c_n : EuclideanSpace ℝ (Fin K)) (r_n : ℝ) :
    careSAVBlockRhs L_K dt b c_n r_n = fun idx ↦ match idx with
      | Sum.inl i => (dt)⁻¹ * c_n.ofLp i
      | Sum.inr (Sum.inl i) => (1 / 2 : ℝ) * (L_K *ᵥ c_n.ofLp) i + (1 / 2 : ℝ) * r_n * b.ofLp i
      | Sum.inr (Sum.inr _) => r_n - (1 / 2 : ℝ) * dotProduct b.ofLp c_n.ofLp := rfl

private lemma careSAVBlockMatrix_mulVec_inl {K : ℕ} (L_K G_K : Matrix (Fin K) (Fin K) ℝ)
    (dt : ℝ) (b : EuclideanSpace ℝ (Fin K)) (v : Fin K ⊕ Fin K ⊕ Unit → ℝ) (i : Fin K) :
    (careSAVBlockMatrix L_K G_K dt b *ᵥ v) (Sum.inl i) =
      (dt)⁻¹ * v (Sum.inl i) - (G_K *ᵥ fun j ↦ v (Sum.inr (Sum.inl j))) i := by
  conv_lhs =>
    simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, careSAVBlockMatrix_def,
      of_apply, zero_mul, add_zero]
  have h1 : (∑ x, (if i = x then dt⁻¹ else 0) * v (Sum.inl x)) = dt⁻¹ * v (Sum.inl i) := by
    simp [ite_mul]
  have h2 : (∑ x, -G_K i x * v (Sum.inr (Sum.inl x))) =
      -(G_K *ᵥ fun j ↦ v (Sum.inr (Sum.inl j))) i := by
    simp [mulVec, dotProduct, neg_mul, Finset.sum_neg_distrib]
  rw [h1, h2, sub_eq_add_neg]

private lemma careSAVBlockMatrix_mulVec_inr_inl {K : ℕ} (L_K G_K : Matrix (Fin K) (Fin K) ℝ)
    (dt : ℝ) (b : EuclideanSpace ℝ (Fin K)) (v : Fin K ⊕ Fin K ⊕ Unit → ℝ) (i : Fin K) :
    (careSAVBlockMatrix L_K G_K dt b *ᵥ v) (Sum.inr (Sum.inl i)) =
      -(1 / 2 : ℝ) * (L_K *ᵥ fun j ↦ v (Sum.inl j)) i + v (Sum.inr (Sum.inl i)) -
        (1 / 2 : ℝ) * v (Sum.inr (Sum.inr ())) * b.ofLp i := by
  conv_lhs =>
    simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, careSAVBlockMatrix_def,
      of_apply]
  have h1 : (∑ x, -(1 / 2 : ℝ) * L_K i x * v (Sum.inl x)) =
      -(1 / 2 : ℝ) * (L_K *ᵥ fun j ↦ v (Sum.inl j)) i := by
    simp only [mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    ring
  have h2 : (∑ x, (if i = x then (1 : ℝ) else 0) * v (Sum.inr (Sum.inl x))) =
      v (Sum.inr (Sum.inl i)) := by
    simp [ite_mul]
  have hu : v (Sum.inr (Sum.inr default)) = v (Sum.inr (Sum.inr ())) := rfl
  rw [h1, h2, hu]
  ring

private lemma careSAVBlockMatrix_mulVec_inr_inr {K : ℕ} (L_K G_K : Matrix (Fin K) (Fin K) ℝ)
    (dt : ℝ) (b : EuclideanSpace ℝ (Fin K)) (v : Fin K ⊕ Fin K ⊕ Unit → ℝ) (u : Unit) :
    (careSAVBlockMatrix L_K G_K dt b *ᵥ v) (Sum.inr (Sum.inr u)) =
      -(1 / 2 : ℝ) * dotProduct b.ofLp (fun j ↦ v (Sum.inl j)) + v (Sum.inr (Sum.inr ())) := by
  cases u
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, careSAVBlockMatrix_def,
    of_apply, zero_mul, Finset.sum_const_zero, one_mul]
  have h1 : (∑ x, -(1 / 2 : ℝ) * b.ofLp x * v (Sum.inl x)) =
      -(1 / 2 : ℝ) * ∑ x, b.ofLp x * v (Sum.inl x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    ring
  have hu : v (Sum.inr (Sum.inr default)) = v (Sum.inr (Sum.inr ())) := rfl
  rw [h1, hu]
  ring

/-- Equivalence between the coupled block matrix equation
`careSAVBlockMatrix L_K G_K dt b *ᵥ careSAVBlockUnknown c_next d_half r_next = careSAVBlockRhs ...`
and `IsCARESAVStep` for any `dt ≠ 0`. -/
theorem careSAVBlockMatrix_mulVec_eq_iff_isCARESAVStep {K : ℕ}
    (L_K G_K : Matrix (Fin K) (Fin K) ℝ) {dt : ℝ} (hdt : dt ≠ 0)
    (b c_n : EuclideanSpace ℝ (Fin K)) (r_n : ℝ)
    (c_next d_half : EuclideanSpace ℝ (Fin K)) (r_next : ℝ) :
    careSAVBlockMatrix L_K G_K dt b *ᵥ careSAVBlockUnknown c_next d_half r_next =
        careSAVBlockRhs L_K dt b c_n r_n ↔
      IsCARESAVStep L_K G_K dt b c_n r_n c_next d_half r_next := by
  rw [isCARESAVStep_iff]
  have hdt_inv : dt⁻¹ ≠ 0 := inv_ne_zero hdt
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · ext i
      have hi := congrFun h (Sum.inl i)
      rw [careSAVBlockMatrix_mulVec_inl, careSAVBlockRhs_def] at hi
      simp only [careSAVBlockUnknown_inl, careSAVBlockUnknown_inr_inl, PiLp.smul_apply,
        PiLp.sub_apply, smul_eq_mul] at hi ⊢
      change dt⁻¹ * (c_next.ofLp i - c_n.ofLp i) = (G_K *ᵥ d_half.ofLp) i
      linarith
    · ext i
      have hi := congrFun h (Sum.inr (Sum.inl i))
      rw [careSAVBlockMatrix_mulVec_inr_inl, careSAVBlockRhs_def] at hi
      simp only [careSAVBlockUnknown_inl, careSAVBlockUnknown_inr_inl,
        careSAVBlockUnknown_inr_inr, map_smul, map_add, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul] at hi ⊢
      change d_half.ofLp i =
        (1 / 2 : ℝ) * ((L_K *ᵥ c_next.ofLp) i + (L_K *ᵥ c_n.ofLp) i) +
          (1 / 2 : ℝ) * (r_next + r_n) * b.ofLp i
      linarith
    · have hu := congrFun h (Sum.inr (Sum.inr ()))
      rw [careSAVBlockMatrix_mulVec_inr_inr, careSAVBlockRhs_def] at hu
      simp only [careSAVBlockUnknown_inl, careSAVBlockUnknown_inr_inr] at hu
      have hhu : -(1 / 2 : ℝ) * dotProduct b.ofLp c_next.ofLp + r_next =
          r_n - (1 / 2 : ℝ) * dotProduct b.ofLp c_n.ofLp := hu
      rw [real_inner_smul_right, euclidean_inner_eq_dotProduct, WithLp.ofLp_sub, dotProduct_sub]
      linear_combination dt⁻¹ * hhu
  · rintro ⟨hc, hd, hr⟩
    funext idx
    rcases idx with i | (i | u)
    · rw [careSAVBlockMatrix_mulVec_inl, careSAVBlockRhs_def]
      have hi := congrArg (fun v : EuclideanSpace ℝ (Fin K) ↦ v.ofLp i) hc
      simp only [careSAVBlockUnknown_inl, careSAVBlockUnknown_inr_inl, PiLp.smul_apply,
        PiLp.sub_apply, smul_eq_mul] at hi ⊢
      change dt⁻¹ * (c_next.ofLp i - c_n.ofLp i) = (G_K *ᵥ d_half.ofLp) i at hi
      linarith
    · rw [careSAVBlockMatrix_mulVec_inr_inl, careSAVBlockRhs_def]
      have hi := congrArg (fun v : EuclideanSpace ℝ (Fin K) ↦ v.ofLp i) hd
      simp only [careSAVBlockUnknown_inl, careSAVBlockUnknown_inr_inl,
        careSAVBlockUnknown_inr_inr, map_smul, map_add, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul] at hi ⊢
      change d_half.ofLp i =
        (1 / 2 : ℝ) * ((L_K *ᵥ c_next.ofLp) i + (L_K *ᵥ c_n.ofLp) i) +
          (1 / 2 : ℝ) * (r_next + r_n) * b.ofLp i at hi
      linarith
    · cases u
      rw [careSAVBlockMatrix_mulVec_inr_inr, careSAVBlockRhs_def]
      simp only [careSAVBlockUnknown_inl, careSAVBlockUnknown_inr_inr]
      rw [real_inner_smul_right, euclidean_inner_eq_dotProduct, WithLp.ofLp_sub,
        dotProduct_sub] at hr
      have hr_cleared : r_next - r_n =
          (1 / 2 : ℝ) * (dotProduct b.ofLp c_next.ofLp - dotProduct b.ofLp c_n.ofLp) := by
        apply mul_left_cancel₀ hdt_inv
        linarith
      change -(1 / 2 : ℝ) * dotProduct b.ofLp c_next.ofLp + r_next =
        r_n - (1 / 2 : ℝ) * dotProduct b.ofLp c_n.ofLp
      linarith

/-- Nonsingularity (`IsUnit`) of the coupled `(Fin K ⊕ Fin K ⊕ Unit)` block matrix
`careSAVBlockMatrix L_K G_K dt b` for every `0 < dt` under `IsAdmissibleCARESAVOperators`. -/
theorem isUnit_careSAVBlockMatrix {K : ℕ} {L_K G_K : Matrix (Fin K) (Fin K) ℝ}
    (hAdm : IsAdmissibleCARESAVOperators L_K G_K) {dt : ℝ} (hdt : 0 < dt)
    (b : EuclideanSpace ℝ (Fin K)) :
    IsUnit (careSAVBlockMatrix L_K G_K dt b) := by
  rw [← mulVec_injective_iff_isUnit]
  intro v₁ v₂ hv
  set v : Fin K ⊕ Fin K ⊕ Unit → ℝ := v₁ - v₂
  have hv0 : careSAVBlockMatrix L_K G_K dt b *ᵥ v = 0 := by
    simp only [v, mulVec_sub, hv, sub_self]
  set δc : Fin K → ℝ := fun i ↦ v (Sum.inl i)
  set d : Fin K → ℝ := fun i ↦ v (Sum.inr (Sum.inl i))
  set δr : ℝ := v (Sum.inr (Sum.inr ()))
  have hδc : δc = dt • (G_K *ᵥ d) := by
    ext i
    have hi := congrFun hv0 (Sum.inl i)
    rw [careSAVBlockMatrix_mulVec_inl, Pi.zero_apply] at hi
    have hmul : dt * (dt⁻¹ * δc i - (G_K *ᵥ d) i) = 0 := by
      change dt * (dt⁻¹ * v (Sum.inl i) - (G_K *ᵥ fun j ↦ v (Sum.inr (Sum.inl j))) i) = 0
      rw [hi, mul_zero]
    rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hdt.ne', one_mul] at hmul
    simp only [Pi.smul_apply, smul_eq_mul]
    linarith
  have hd : d = (1 / 2 : ℝ) • (L_K *ᵥ δc) + ((1 / 2 : ℝ) * δr) • b.ofLp := by
    ext i
    have hi := congrFun hv0 (Sum.inr (Sum.inl i))
    rw [careSAVBlockMatrix_mulVec_inr_inl, Pi.zero_apply] at hi
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    change d i = (1 / 2 : ℝ) * (L_K *ᵥ δc) i + (1 / 2 : ℝ) * δr * b.ofLp i
    linarith
  have hδr : δr = (1 / 2 : ℝ) * dotProduct b.ofLp δc := by
    have hu := congrFun hv0 (Sum.inr (Sum.inr ()))
    rw [careSAVBlockMatrix_mulVec_inr_inr, Pi.zero_apply] at hu
    change -(1 / 2 : ℝ) * dotProduct b.ofLp δc + δr = 0 at hu
    linarith
  have hpos_identity :
      dotProduct δc d = (1 / 2 : ℝ) * dotProduct δc (L_K *ᵥ δc) + δr ^ 2 := by
    calc
      dotProduct δc d
          = dotProduct δc ((1 / 2 : ℝ) • (L_K *ᵥ δc) + ((1 / 2 : ℝ) * δr) • b.ofLp) := by
            rw [hd]
      _ = (1 / 2 : ℝ) * dotProduct δc (L_K *ᵥ δc) +
            ((1 / 2 : ℝ) * δr) * dotProduct b.ofLp δc := by
            rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
              dotProduct_comm δc b.ofLp]
      _ = (1 / 2 : ℝ) * dotProduct δc (L_K *ᵥ δc) + δr ^ 2 := by
            have hbd : dotProduct b.ofLp δc = 2 * δr := by linarith [hδr]
            rw [hbd]
            ring
  have hneg_bound : dotProduct δc d ≤ 0 := by
    calc
      dotProduct δc d = dotProduct (dt • (G_K *ᵥ d)) d := by nth_rw 1 [hδc]
      _ = dt * dotProduct d (G_K *ᵥ d) := by rw [smul_dotProduct, smul_eq_mul, dotProduct_comm]
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hdt.le (hAdm.dotProduct_mulVec_nonpos d)
  have hLδc_nonneg : 0 ≤ dotProduct δc (L_K *ᵥ δc) := hAdm.dotProduct_mulVec_nonneg δc
  have hLδc_zero : dotProduct δc (L_K *ᵥ δc) = 0 := by
    nlinarith [sq_nonneg δr]
  have hδr_zero : δr = 0 := by
    have hsq : δr ^ 2 ≤ 0 := by nlinarith
    exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg δr))
  have hL_mul_zero : L_K *ᵥ δc = 0 :=
    mulVec_eq_zero_of_posSemidef_of_dotProduct_eq_zero hAdm.posSemidef hLδc_zero
  have hd_zero : d = 0 := by
    rw [hd, hL_mul_zero, hδr_zero]
    simp
  have hδc_zero : δc = 0 := by
    rw [hδc, hd_zero, mulVec_zero, smul_zero]
  have hv_zero : v = 0 := by
    funext idx
    rcases idx with i | (i | u)
    · exact congrFun hδc_zero i
    · exact congrFun hd_zero i
    · cases u
      exact hδr_zero
  exact sub_eq_zero.mp hv_zero

/-- Any solution `(c_next, d_half, r_next)` of `IsCARESAVStep` for `0 < dt` under
`IsAdmissibleCARESAVOperators` coincides with the decoupled two-solve output `careSAVStep`. -/
theorem eq_careSAVStep_of_isCARESAVStep {K : ℕ} {L_K G_K : Matrix (Fin K) (Fin K) ℝ}
    (hAdm : IsAdmissibleCARESAVOperators L_K G_K) {dt : ℝ} (hdt : 0 < dt)
    {b c_n : EuclideanSpace ℝ (Fin K)} {r_n : ℝ}
    {c_next d_half : EuclideanSpace ℝ (Fin K)} {r_next : ℝ}
    (hStep : IsCARESAVStep L_K G_K dt b c_n r_n c_next d_half r_next) :
    (c_next, d_half, r_next) = careSAVStep L_K G_K dt b c_n r_n := by
  have hStepSol := isCARESAVStep_careSAVStep hAdm hdt b c_n r_n
  have hEq1 := (careSAVBlockMatrix_mulVec_eq_iff_isCARESAVStep L_K G_K hdt.ne' b c_n r_n
    c_next d_half r_next).mpr hStep
  have hEq2 := (careSAVBlockMatrix_mulVec_eq_iff_isCARESAVStep L_K G_K hdt.ne' b c_n r_n
    (careSAVStep L_K G_K dt b c_n r_n).1 (careSAVStep L_K G_K dt b c_n r_n).2.1
    (careSAVStep L_K G_K dt b c_n r_n).2.2).mpr hStepSol
  have hInj := mulVec_injective_iff_isUnit.mpr (isUnit_careSAVBlockMatrix hAdm hdt b)
  exact careSAVBlockUnknown_injective (hInj (hEq1.trans hEq2.symm))

/-- Unconditional unique solvability of the fully discrete CARE-SAV scheme: for every `0 < dt`
and every explicit SAV vector `b` and state `(c_n, r_n)`, there exists a unique triple
`(c^{n+1}, d^{n+1/2}, r^{n+1})` satisfying `IsCARESAVStep` under
`IsAdmissibleCARESAVOperators`. -/
theorem existsUnique_isCARESAVStep {K : ℕ} {L_K G_K : Matrix (Fin K) (Fin K) ℝ}
    (hAdm : IsAdmissibleCARESAVOperators L_K G_K) {dt : ℝ} (hdt : 0 < dt)
    (b c_n : EuclideanSpace ℝ (Fin K)) (r_n : ℝ) :
    ∃! sol : EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K) × ℝ,
      IsCARESAVStep L_K G_K dt b c_n r_n sol.1 sol.2.1 sol.2.2 :=
  ⟨careSAVStep L_K G_K dt b c_n r_n, isCARESAVStep_careSAVStep hAdm hdt b c_n r_n,
    fun _ hSol ↦ eq_careSAVStep_of_isCARESAVStep hAdm hdt hSol⟩

/-! ### Discrete Energy Stability and Conditional Mass Conservation -/

/-- Exact discrete modified-energy identity: for any nonzero time step `dt ≠ 0` and symmetric
`L_K`, every solution of `IsCARESAVStep` satisfies
`careSAVDiscreteEnergy L_K C₀ c_next r_next - careSAVDiscreteEnergy L_K C₀ c_n r_n =
dt * dotProduct d_half.ofLp (G_K *ᵥ d_half.ofLp)`. -/
theorem careSAVDiscreteEnergy_sub_eq {K : ℕ} {L_K G_K : Matrix (Fin K) (Fin K) ℝ}
    (hSymm : L_K.IsSymm) (C₀ : ℝ) {dt : ℝ} (hdt : dt ≠ 0)
    {b c_n : EuclideanSpace ℝ (Fin K)} {r_n : ℝ}
    {c_next d_half : EuclideanSpace ℝ (Fin K)} {r_next : ℝ}
    (hStep : IsCARESAVStep L_K G_K dt b c_n r_n c_next d_half r_next) :
    careSAVDiscreteEnergy L_K C₀ c_next r_next - careSAVDiscreteEnergy L_K C₀ c_n r_n =
      dt * dotProduct d_half.ofLp (G_K *ᵥ d_half.ofLp) := by
  rcases (isCARESAVStep_iff_of_ne_zero hdt b c_n r_n c_next d_half r_next).mp hStep with
    ⟨hc, hd, hr⟩
  have hpf1 : ⟪c_next - c_n, d_half⟫_ℝ = dt * dotProduct d_half.ofLp (G_K *ᵥ d_half.ofLp) := by
    rw [hc, real_inner_smul_left, real_inner_comm, euclidean_inner_toEuclideanLin_right]
  have hQuadDiff :
      dotProduct c_next.ofLp (L_K *ᵥ c_next.ofLp) - dotProduct c_n.ofLp (L_K *ᵥ c_n.ofLp) =
        ⟪c_next - c_n, L_K.toEuclideanLin (c_next + c_n)⟫_ℝ := by
    rw [map_add, inner_sub_left, inner_add_right, inner_add_right,
      euclidean_inner_toEuclideanLin_right, euclidean_inner_toEuclideanLin_right,
      euclidean_inner_toEuclideanLin_right, euclidean_inner_toEuclideanLin_right,
      dotProduct_mulVec_comm_of_isSymm hSymm c_n.ofLp c_next.ofLp]
    ring
  have hpf2 :
      ⟪c_next - c_n, d_half⟫_ℝ =
        (1 / 2 : ℝ) *
            (dotProduct c_next.ofLp (L_K *ᵥ c_next.ofLp) -
              dotProduct c_n.ofLp (L_K *ᵥ c_n.ofLp)) +
          ((1 / 2 : ℝ) * (r_next + r_n)) * ⟪b, c_next - c_n⟫_ℝ := by
    rw [hd, map_smul, inner_add_right, real_inner_smul_right, real_inner_smul_right, hQuadDiff,
      real_inner_comm (c_next - c_n) b]
  have hpf3 :
      r_next ^ 2 - r_n ^ 2 = ((1 / 2 : ℝ) * (r_next + r_n)) * ⟪b, c_next - c_n⟫_ℝ := by
    have hsq : r_next ^ 2 - r_n ^ 2 = (r_next + r_n) * (r_next - r_n) := by ring
    rw [hsq, hr]
    ring
  rw [careSAVDiscreteEnergy_def, careSAVDiscreteEnergy_def]
  linarith

/-- Nonpositive single-step discrete modified-energy increment for any `0 < dt` under
`IsAdmissibleCARESAVOperators`. -/
theorem careSAVDiscreteEnergy_sub_nonpos {K : ℕ} {L_K G_K : Matrix (Fin K) (Fin K) ℝ}
    (hAdm : IsAdmissibleCARESAVOperators L_K G_K) (C₀ : ℝ) {dt : ℝ} (hdt : 0 < dt)
    {b c_n : EuclideanSpace ℝ (Fin K)} {r_n : ℝ}
    {c_next d_half : EuclideanSpace ℝ (Fin K)} {r_next : ℝ}
    (hStep : IsCARESAVStep L_K G_K dt b c_n r_n c_next d_half r_next) :
    careSAVDiscreteEnergy L_K C₀ c_next r_next - careSAVDiscreteEnergy L_K C₀ c_n r_n ≤ 0 := by
  rw [careSAVDiscreteEnergy_sub_eq hAdm.isSymm C₀ hdt.ne' hStep]
  exact mul_nonpos_of_nonneg_of_nonpos hdt.le (hAdm.dotProduct_mulVec_nonpos d_half.ofLp)

/-- Unconditional single-step discrete modified-energy stability
`careSAVDiscreteEnergy L_K C₀ c_next r_next ≤ careSAVDiscreteEnergy L_K C₀ c_n r_n` for every
`0 < dt` under `IsAdmissibleCARESAVOperators`. -/
theorem careSAVDiscreteEnergy_le {K : ℕ} {L_K G_K : Matrix (Fin K) (Fin K) ℝ}
    (hAdm : IsAdmissibleCARESAVOperators L_K G_K) (C₀ : ℝ) {dt : ℝ} (hdt : 0 < dt)
    {b c_n : EuclideanSpace ℝ (Fin K)} {r_n : ℝ}
    {c_next d_half : EuclideanSpace ℝ (Fin K)} {r_next : ℝ}
    (hStep : IsCARESAVStep L_K G_K dt b c_n r_n c_next d_half r_next) :
    careSAVDiscreteEnergy L_K C₀ c_next r_next ≤ careSAVDiscreteEnergy L_K C₀ c_n r_n :=
  sub_nonpos.mp (careSAVDiscreteEnergy_sub_nonpos hAdm C₀ hdt hStep)

/-- Monotone energy dissipation along the multi-step time-integration trajectory
`careSAVRollout` for every `0 < dt` under `IsAdmissibleCARESAVOperators`: whenever `m ≤ n`, the
discrete modified energy at step `n` is at most that at step `m`. -/
theorem antitone_careSAVDiscreteEnergy_rollout {K : ℕ} {L_K G_K : Matrix (Fin K) (Fin K) ℝ}
    (hAdm : IsAdmissibleCARESAVOperators L_K G_K) (C₀ : ℝ) {dt : ℝ} (hdt : 0 < dt)
    (b_K : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K))
    (c₀ : EuclideanSpace ℝ (Fin K)) (r₀ : ℝ) :
    Antitone (fun n ↦
      careSAVDiscreteEnergy L_K C₀
        (careSAVRollout L_K G_K dt b_K c₀ r₀ n).1
        (careSAVRollout L_K G_K dt b_K c₀ r₀ n).2) :=
  antitone_nat_of_succ_le fun n ↦
    careSAVDiscreteEnergy_le hAdm C₀ hdt (isCARESAVStep_careSAVRollout hAdm hdt b_K c₀ r₀ n)

/-- Quadrature-based discrete mass functional `⟪m, c⟫_ℝ` associated with constant-function
projection vector `m` and CARE coefficient vector `c`. -/
noncomputable def careSAVDiscreteMass {K : ℕ} (m c : EuclideanSpace ℝ (Fin K)) : ℝ := ⟪m, c⟫_ℝ

theorem careSAVDiscreteMass_def {K : ℕ} (m c : EuclideanSpace ℝ (Fin K)) :
    careSAVDiscreteMass m c = ⟪m, c⟫_ℝ := rfl

@[simp, grind =] theorem careSAVDiscreteMass_zero_left {K : ℕ} (c : EuclideanSpace ℝ (Fin K)) :
    careSAVDiscreteMass 0 c = 0 := by simp [careSAVDiscreteMass_def]

@[simp, grind =] theorem careSAVDiscreteMass_zero_right {K : ℕ} (m : EuclideanSpace ℝ (Fin K)) :
    careSAVDiscreteMass m 0 = 0 := by simp [careSAVDiscreteMass_def]

/-- Discrete mass difference quotient identity
`(careSAVDiscreteMass m c_next - careSAVDiscreteMass m c_n) / dt =
dotProduct (G_Kᵀ *ᵥ m.ofLp) d_half.ofLp` for any `IsCARESAVStep` with `dt ≠ 0`. -/
theorem careSAVDiscreteMass_sub_div_dt_eq {K : ℕ} {L_K G_K : Matrix (Fin K) (Fin K) ℝ}
    {dt : ℝ} (hdt : dt ≠ 0) (m : EuclideanSpace ℝ (Fin K))
    {b c_n : EuclideanSpace ℝ (Fin K)} {r_n : ℝ}
    {c_next d_half : EuclideanSpace ℝ (Fin K)} {r_next : ℝ}
    (hStep : IsCARESAVStep L_K G_K dt b c_n r_n c_next d_half r_next) :
    (careSAVDiscreteMass m c_next - careSAVDiscreteMass m c_n) / dt =
      dotProduct (G_Kᵀ *ᵥ m.ofLp) d_half.ofLp := by
  have hc : c_next - c_n = dt • G_K.toEuclideanLin d_half :=
    ((isCARESAVStep_iff_of_ne_zero hdt b c_n r_n c_next d_half r_next).mp hStep).1
  rw [careSAVDiscreteMass_def, careSAVDiscreteMass_def, ← inner_sub_right, hc,
    real_inner_smul_right, mul_div_cancel_left₀ _ hdt, euclidean_inner_toEuclideanLin_right,
    dotProduct_mulVec, ← mulVec_transpose]

/-- Conditional single-step discrete mass conservation: if `G_Kᵀ *ᵥ m.ofLp = 0` and `0 < dt`,
then every solution of `IsCARESAVStep` satisfies
`careSAVDiscreteMass m c_next = careSAVDiscreteMass m c_n`. -/
theorem careSAVDiscreteMass_eq_of_isCARESAVStep {K : ℕ} {L_K G_K : Matrix (Fin K) (Fin K) ℝ}
    {m : EuclideanSpace ℝ (Fin K)} (hm : G_Kᵀ *ᵥ m.ofLp = 0) {dt : ℝ} (hdt : 0 < dt)
    {b c_n : EuclideanSpace ℝ (Fin K)} {r_n : ℝ}
    {c_next d_half : EuclideanSpace ℝ (Fin K)} {r_next : ℝ}
    (hStep : IsCARESAVStep L_K G_K dt b c_n r_n c_next d_half r_next) :
    careSAVDiscreteMass m c_next = careSAVDiscreteMass m c_n := by
  have hquot := careSAVDiscreteMass_sub_div_dt_eq hdt.ne' m hStep
  rw [hm, zero_dotProduct, div_eq_zero_iff] at hquot
  exact hquot.elim sub_eq_zero.mp fun hdt0 ↦ False.elim (hdt.ne' hdt0)

/-- Equivalent row-vector form of conditional discrete mass conservation under
`vecMul m.ofLp G_K = 0` and `0 < dt`. -/
theorem careSAVDiscreteMass_eq_of_vecMul_eq_zero {K : ℕ} {L_K G_K : Matrix (Fin K) (Fin K) ℝ}
    {m : EuclideanSpace ℝ (Fin K)} (hm : vecMul m.ofLp G_K = 0) {dt : ℝ} (hdt : 0 < dt)
    {b c_n : EuclideanSpace ℝ (Fin K)} {r_n : ℝ}
    {c_next d_half : EuclideanSpace ℝ (Fin K)} {r_next : ℝ}
    (hStep : IsCARESAVStep L_K G_K dt b c_n r_n c_next d_half r_next) :
    careSAVDiscreteMass m c_next = careSAVDiscreteMass m c_n :=
  careSAVDiscreteMass_eq_of_isCARESAVStep (by simpa [mulVec_transpose] using hm) hdt hStep

/-- Multi-step discrete mass conservation across all steps `n : ℕ` of `careSAVRollout` when
`IsAdmissibleCARESAVOperators L_K G_K`, `G_Kᵀ *ᵥ m.ofLp = 0`, and `0 < dt`. -/
theorem careSAVDiscreteMass_rollout {K : ℕ} {L_K G_K : Matrix (Fin K) (Fin K) ℝ}
    (hAdm : IsAdmissibleCARESAVOperators L_K G_K) {m : EuclideanSpace ℝ (Fin K)}
    (hm : G_Kᵀ *ᵥ m.ofLp = 0) {dt : ℝ} (hdt : 0 < dt)
    (b_K : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K))
    (c₀ : EuclideanSpace ℝ (Fin K)) (r₀ : ℝ) (n : ℕ) :
    careSAVDiscreteMass m (careSAVRollout L_K G_K dt b_K c₀ r₀ n).1 =
      careSAVDiscreteMass m c₀ := by
  induction n with
  | zero => rfl
  | succ k ih =>
    exact (careSAVDiscreteMass_eq_of_isCARESAVStep hm hdt
      (isCARESAVStep_careSAVRollout hAdm hdt b_K c₀ r₀ k)).trans ih

/-- Sufficient structural condition for `(-careSAVWeakGramMatrix w BG)ᵀ *ᵥ m.ofLp = 0`: if the
constant-function coefficient combination `∑ i, m.ofLp i • BG q i` vanishes at every quadrature
node `q` (as holds when constants lie in the CARE space and `BG` evaluates spatial gradients),
then `G_Kᵀ *ᵥ m.ofLp = 0`. -/
theorem transpose_neg_careSAVWeakGramMatrix_mulVec_eq_zero {N K d : ℕ}
    (w : Fin N → ℝ) (BG : Fin N → Fin K → EuclideanSpace ℝ (Fin d))
    {m : EuclideanSpace ℝ (Fin K)} (hm : ∀ q, ∑ i, m.ofLp i • BG q i = 0) :
    (-careSAVWeakGramMatrix w BG)ᵀ *ᵥ m.ofLp = 0 := by
  rw [transpose_neg, neg_mulVec, neg_eq_zero]; ext j
  simp only [Pi.zero_apply, mulVec, dotProduct, transpose_apply, careSAVWeakGramMatrix_apply]
  calc (∑ i, (∑ q, w q * ⟪BG q j, BG q i⟫_ℝ) * m.ofLp i)
      = ∑ q, w q * ∑ i, m.ofLp i * ⟪BG q i, BG q j⟫_ℝ := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          rw [real_inner_comm]; ring
    _ = ∑ q, w q * ⟪∑ i, m.ofLp i • BG q i, BG q j⟫_ℝ := by
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [sum_inner]; simp only [real_inner_smul_left]
    _ = 0 := by simp [hm]

/-- Concrete two-mode non-vacuity witness on `Fin 2` modeling a constant mass-carrying mode
coupled with a dissipative oscillatory mode and cubic SAV nonlinearity: all standing assumptions
(`IsAdmissibleCARESAVOperators`, `G_Kᵀ *ᵥ m.ofLp = 0`, `m ≠ 0`, `0 < dt`) hold simultaneously,
the rollout strictly dissipates modified energy on the first step, and discrete mass is
conserved for every `n : ℕ`. -/
theorem exists_careSAVRollout_dissipative_mass_conserving_fin2 :
    ∃ (L_K G_K : Matrix (Fin 2) (Fin 2) ℝ) (m c₀ : EuclideanSpace ℝ (Fin 2))
      (b_K : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      IsAdmissibleCARESAVOperators L_K G_K ∧ m ≠ 0 ∧ G_Kᵀ *ᵥ m.ofLp = 0 ∧
      careSAVDiscreteEnergy L_K 0 (careSAVRollout L_K G_K 1 b_K c₀ 1 1).1
        (careSAVRollout L_K G_K 1 b_K c₀ 1 1).2 < careSAVDiscreteEnergy L_K 0 c₀ 1 ∧
      ∀ n : ℕ, careSAVDiscreteMass m (careSAVRollout L_K G_K 1 b_K c₀ 1 n).1 =
        careSAVDiscreteMass m c₀ := by
  let L_K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, (1 : ℝ)]
  let G_K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, (-1 : ℝ)]
  let m : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, (0 : ℝ)]
  let c₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, (1 : ℝ)]
  let b_K : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun c ↦ WithLp.toLp 2 ![0, c.ofLp 1 ^ 3]
  have hAdm : IsAdmissibleCARESAVOperators L_K G_K := by
    refine ⟨PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun z ↦ ?_, fun z ↦ ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [L_K]
    · simp only [star_trivial, L_K, mulVec_diagonal, dotProduct, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      nlinarith [sq_nonneg (z 1)]
    · simp only [G_K, mulVec_diagonal, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      nlinarith [sq_nonneg (z 1)]
  have hm_ne : m ≠ 0 := by
    intro h0; have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h0
    norm_num [m] at h00
  have hm_ker : G_Kᵀ *ᵥ m.ofLp = 0 := by
    ext j; fin_cases j <;> simp [G_K, m, mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨L_K, G_K, m, c₀, b_K, hAdm, hm_ne, hm_ker, ?_,
    careSAVDiscreteMass_rollout hAdm hm_ker zero_lt_one b_K c₀ 1⟩
  set step1 := careSAVStep L_K G_K 1 (b_K c₀) c₀ 1
  have hStep1 := isCARESAVStep_careSAVStep hAdm zero_lt_one (b_K c₀) c₀ 1
  have hEdiff := careSAVDiscreteEnergy_sub_eq hAdm.isSymm 0 one_ne_zero hStep1
  rw [careSAVRollout_one]
  change careSAVDiscreteEnergy L_K 0 step1.1 step1.2.2 < careSAVDiscreteEnergy L_K 0 c₀ 1
  have hd1_ne : step1.2.1.ofLp 1 ≠ 0 := by
    intro hd0
    rcases (isCARESAVStep_iff_of_ne_zero one_ne_zero (b_K c₀) c₀ 1
      step1.1 step1.2.1 step1.2.2).mp hStep1 with ⟨hc, hd, hr⟩
    have hc1 : step1.1.ofLp 1 = 1 := by
      have hc_1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) hc
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, one_mul, G_K] at hc_1
      change step1.1.ofLp 1 - c₀.ofLp 1 = (diagonal ![0, (-1 : ℝ)] *ᵥ step1.2.1.ofLp) 1 at hc_1
      simp only [c₀, mulVec_diagonal, Matrix.cons_val_one, Matrix.cons_val_fin_one, hd0,
        mul_zero] at hc_1
      linarith
    have hbc : ⟪b_K c₀, step1.1 - c₀⟫_ℝ = 0 := by
      rw [euclidean_inner_eq_dotProduct]; simp [b_K, c₀, dotProduct, Fin.sum_univ_two, hc1]
    have hr1 : step1.2.2 = 1 := by linarith [hr, hbc]
    have hd_1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) hd
    rw [hd0] at hd_1
    simp only [map_smul, map_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, L_K] at hd_1
    change (0 : ℝ) = (1 / 2 : ℝ) * ((diagonal ![0, (1 : ℝ)] *ᵥ step1.1.ofLp) 1 +
        (diagonal ![0, (1 : ℝ)] *ᵥ c₀.ofLp) 1) +
        (1 / 2 : ℝ) * (step1.2.2 + 1) * (b_K c₀).ofLp 1 at hd_1
    simp only [mulVec_diagonal, Matrix.cons_val_one, Matrix.cons_val_fin_one, hc1, c₀, hr1,
      b_K] at hd_1
    norm_num at hd_1
  have hDiss : dotProduct step1.2.1.ofLp (G_K *ᵥ step1.2.1.ofLp) < 0 := by
    simp only [G_K, mulVec_diagonal, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith [sq_pos_of_ne_zero hd1_ne]
  linarith

/-- Combined well-posedness of the efficient two-solve CARE-SAV formulation: under
`IsAdmissibleCARESAVOperators L_K G_K` and `0 < dt`, `careSAVSystemMatrix L_K G_K dt` is
nonsingular (`IsUnit`) and every solution `q` of `A_K q = G_K b` satisfies
`1 ≤ 1 - (dt / 4) * ⟪b, q⟫_ℝ`. -/
theorem isUnit_careSAVSystemMatrix_and_denom_ge_one {K : ℕ} {L_K G_K : Matrix (Fin K) (Fin K) ℝ}
    (hAdm : IsAdmissibleCARESAVOperators L_K G_K) {dt : ℝ} (hdt : 0 < dt)
    (b : EuclideanSpace ℝ (Fin K)) :
    IsUnit (careSAVSystemMatrix L_K G_K dt) ∧
      (1 ≤ careSAVScalarDenom L_K G_K dt b ∧
        ∀ q : EuclideanSpace ℝ (Fin K),
          (careSAVSystemMatrix L_K G_K dt).toEuclideanLin q = G_K.toEuclideanLin b →
            1 ≤ 1 - (dt / 4) * ⟪b, q⟫_ℝ) := by
  have hUnit := isUnit_careSAVSystemMatrix hAdm hdt
  refine ⟨hUnit, one_le_careSAVScalarDenom hAdm hdt b, fun q hq ↦ ?_⟩
  have hInj := mulVec_injective_iff_isUnit.mpr hUnit
  have hq_eq : q = careSAVSolveQ L_K G_K dt b := by
    have hAq := careSAVSystemMatrix_careSAVSolveQ hAdm hdt.le b
    have hmul : careSAVSystemMatrix L_K G_K dt *ᵥ q.ofLp =
        careSAVSystemMatrix L_K G_K dt *ᵥ (careSAVSolveQ L_K G_K dt b).ofLp :=
      congrArg WithLp.ofLp (hq.trans hAq.symm)
    ext i; exact congrFun (hInj hmul) i
  rw [hq_eq, ← careSAVScalarDenom_def]
  exact one_le_careSAVScalarDenom hAdm hdt b

/-- Combined discrete modified-energy dissipation law: under `IsAdmissibleCARESAVOperators L_K G_K`
and `0 < dt`, every solution `(c_next, d_half, r_next)` of `IsCARESAVStep` satisfies both the
exact dissipation identity `E^{n+1} - E^n = dt * dotProduct d_half (G_K *ᵥ d_half)` and the
nonpositivity bound `dt * dotProduct d_half (G_K *ᵥ d_half) ≤ 0`. -/
theorem careSAVDiscreteEnergy_dissipation_law {K : ℕ} {L_K G_K : Matrix (Fin K) (Fin K) ℝ}
    (hAdm : IsAdmissibleCARESAVOperators L_K G_K) (C₀ : ℝ) {dt : ℝ} (hdt : 0 < dt)
    {b c_n : EuclideanSpace ℝ (Fin K)} {r_n : ℝ}
    {c_next d_half : EuclideanSpace ℝ (Fin K)} {r_next : ℝ}
    (hStep : IsCARESAVStep L_K G_K dt b c_n r_n c_next d_half r_next) :
    careSAVDiscreteEnergy L_K C₀ c_next r_next - careSAVDiscreteEnergy L_K C₀ c_n r_n =
        dt * dotProduct d_half.ofLp (G_K *ᵥ d_half.ofLp) ∧
      dt * dotProduct d_half.ofLp (G_K *ᵥ d_half.ofLp) ≤ 0 :=
  ⟨careSAVDiscreteEnergy_sub_eq hAdm.isSymm C₀ hdt.ne' hStep,
    mul_nonpos_of_nonneg_of_nonpos hdt.le (hAdm.dotProduct_mulVec_nonpos d_half.ofLp)⟩

end Papers.arxiv_2608_25300
