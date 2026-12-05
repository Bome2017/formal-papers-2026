module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josip Tambača, Ninoslav Truhar, "Optimal
   placement and tuning of pointwise dampers for vibrating strings via a Lyapunov framework",
   arXiv:2606.17748, https://arxiv.org/abs/2606.17748. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_17748.FEMString

/-!
# Single-Damper Veselić–Brabender Trace Heuristic and Analytical String Profiles

Phase-space formulation for a single pointwise viscous damper, Veselić's explicit rational trace
formula for solutions of the continuous-time Lyapunov equation `Aᵀ X + X A = -I`, closed-form
optimal viscosity and optimal trace, modal node obstruction, and analytical string material
profiles with uniform positivity proofs.

## Main declarations (`Papers.«arxiv-2606.17748»`)

* Phase-space matrices: `singleDamperMatrix`, `diagWeightMatrix`.
* Veselić–Brabender trace formula & optimality: `veselicCoeffA`, `veselicCoeffB`,
  `veselicCoeffA_pos`, `veselicCoeffB_pos`, `veselic_trace_formula`, `veselicOptViscosity`,
  `veselicOptTrace`, `veselicTrace_ge_optTrace`, `veselicTrace_eq_optTrace_iff`,
  `not_exists_lyap_of_node`.
* Analytical string profiles & witness: `borgDensity`, `hasUniformPositivity_borgDensity`,
  `polyDensity`, `hasUniformPositivity_polyDensity`, `aeolianTension`,
  `hasUniformPositivity_aeolianTension`, `bumpDensity`, `hasUniformPositivity_bumpDensity`,
  `exists_nontrivial_veselic_witness`.

## Source correspondence

* `StringZAMM2026.tex`:
  * Section 5 (`\eqref{LyapEq1Dnum-heur}`–`\eqref{OptimalTrace-heur}`): `singleDamperMatrix`,
    `diagWeightMatrix`, `veselicCoeffA`, `veselicCoeffB`, `veselic_trace_formula`,
    `veselicOptViscosity`, `veselicOptTrace`, `veselicTrace_ge_optTrace`,
    `veselicTrace_eq_optTrace_iff`
  * Section 5 (modal node obstruction): `not_exists_lyap_of_node`
  * Section 6 (Borg, polynomial, aeolian tension, localized bump profiles): `borgDensity`,
    `polyDensity`, `aeolianTension`, `bumpDensity`, `exists_nontrivial_veselic_witness`
-/

public section

noncomputable section

open Set Matrix Finset

namespace Papers.arxiv_2606_17748

/-! ### Single-Damper Phase-Space Matrix and Diagonal Weighting -/

/-- Phase-space system matrix `A = [[0, Ω], [-Ω, -v d dᵀ]]` for a single damper with modal
frequencies `ω`, modal damping vector `δ`, and viscosity `v`. -/
@[expose] def singleDamperMatrix {n : ℕ} (ω δ : Fin n → ℝ) (v : ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 0 (diagonal ω) (-diagonal ω) (-(v • vecMulVec δ δ))

/-- Definitional unfolding of `singleDamperMatrix`. -/
theorem singleDamperMatrix_def {n : ℕ} (ω δ : Fin n → ℝ) (v : ℝ) :
    singleDamperMatrix ω δ v =
      Matrix.fromBlocks 0 (diagonal ω) (-diagonal ω) (-(v • vecMulVec δ δ)) := rfl

/-- Top-left block entry of `singleDamperMatrix`. -/
@[simp]
theorem singleDamperMatrix_inl_inl {n : ℕ} (ω δ : Fin n → ℝ) (v : ℝ) (i j : Fin n) :
    singleDamperMatrix ω δ v (Sum.inl i) (Sum.inl j) = 0 := by
  simp [singleDamperMatrix]

/-- Top-right block entry of `singleDamperMatrix`. -/
@[simp]
theorem singleDamperMatrix_inl_inr {n : ℕ} (ω δ : Fin n → ℝ) (v : ℝ) (i j : Fin n) :
    singleDamperMatrix ω δ v (Sum.inl i) (Sum.inr j) = if i = j then ω i else 0 := by
  simp [singleDamperMatrix, diagonal_apply]

/-- Bottom-left block entry of `singleDamperMatrix`. -/
@[simp]
theorem singleDamperMatrix_inr_inl {n : ℕ} (ω δ : Fin n → ℝ) (v : ℝ) (i j : Fin n) :
    singleDamperMatrix ω δ v (Sum.inr i) (Sum.inl j) = if i = j then -ω i else 0 := by
  simp [singleDamperMatrix, diagonal_apply]

/-- Bottom-right block entry of `singleDamperMatrix`. -/
@[simp]
theorem singleDamperMatrix_inr_inr {n : ℕ} (ω δ : Fin n → ℝ) (v : ℝ) (i j : Fin n) :
    singleDamperMatrix ω δ v (Sum.inr i) (Sum.inr j) = -(v * δ i * δ j) := by
  simp [singleDamperMatrix, vecMulVec_apply, mul_assoc]

/-- Diagonal modal weighting matrix `Z_Δ = diag(z₁, ..., z_n, z₁, ..., z_n)`. -/
@[expose] def diagWeightMatrix {n : ℕ} (z : Fin n → ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (diagonal z) 0 0 (diagonal z)

/-- Definitional unfolding of `diagWeightMatrix`. -/
theorem diagWeightMatrix_def {n : ℕ} (z : Fin n → ℝ) :
    diagWeightMatrix z = Matrix.fromBlocks (diagonal z) 0 0 (diagonal z) := rfl

/-- Top-left block entry of `diagWeightMatrix`. -/
@[simp]
theorem diagWeightMatrix_inl_inl {n : ℕ} (z : Fin n → ℝ) (i j : Fin n) :
    diagWeightMatrix z (Sum.inl i) (Sum.inl j) = if i = j then z i else 0 := by
  simp [diagWeightMatrix, diagonal_apply]

/-- Top-right block entry of `diagWeightMatrix`. -/
@[simp]
theorem diagWeightMatrix_inl_inr {n : ℕ} (z : Fin n → ℝ) (i j : Fin n) :
    diagWeightMatrix z (Sum.inl i) (Sum.inr j) = 0 := by
  simp [diagWeightMatrix]

/-- Bottom-left block entry of `diagWeightMatrix`. -/
@[simp]
theorem diagWeightMatrix_inr_inl {n : ℕ} (z : Fin n → ℝ) (i j : Fin n) :
    diagWeightMatrix z (Sum.inr i) (Sum.inl j) = 0 := by
  simp [diagWeightMatrix]

/-- Bottom-right block entry of `diagWeightMatrix`. -/
@[simp]
theorem diagWeightMatrix_inr_inr {n : ℕ} (z : Fin n → ℝ) (i j : Fin n) :
    diagWeightMatrix z (Sum.inr i) (Sum.inr j) = if i = j then z i else 0 := by
  simp [diagWeightMatrix, diagonal_apply]

/-- Symmetry of `diagWeightMatrix z`. -/
theorem isSymm_diagWeightMatrix {n : ℕ} (z : Fin n → ℝ) :
    (diagWeightMatrix z).IsSymm := by
  ext a b
  cases a <;> cases b <;> simp
  · split_ifs with h <;> simp_all
  · split_ifs with h <;> simp_all

/-! ### Veselić–Brabender Trace Coefficients and Algebraic Derivation -/

/-- Inverse-viscosity coefficient `a = ∑_{k=s₁}^{s₀} 2 z_k / δ_k²` in Veselić's trace formula. -/
@[expose] def veselicCoeffA {n : ℕ} (z δ : Fin n → ℝ) (s₁ s₀ : ℕ) : ℝ :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ s₁ ≤ k.1 ∧ k.1 ≤ s₀), 2 * z k / (δ k) ^ 2

/-- Definitional unfolding of `veselicCoeffA`. -/
theorem veselicCoeffA_def {n : ℕ} (z δ : Fin n → ℝ) (s₁ s₀ : ℕ) :
    veselicCoeffA z δ s₁ s₀ =
      ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ s₁ ≤ k.1 ∧ k.1 ≤ s₀), 2 * z k / (δ k) ^ 2 := rfl

/-- Linear-viscosity coefficient `b` in Veselić's trace formula. -/
@[expose] def veselicCoeffB {n : ℕ} (ω z δ : Fin n → ℝ) (s₁ s₀ : ℕ) : ℝ :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ s₁ ≤ k.1 ∧ k.1 ≤ s₀),
    (z k * (δ k) ^ 2 / (2 * (ω k) ^ 2) +
      z k * ((∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j ≠ k),
        (3 * (ω k) ^ 2 * (δ j) ^ 2 + (ω k) ^ 2 * (δ k) ^ 2 +
          (ω j) ^ 2 * (δ j) ^ 2 + (ω j) ^ 2 * (δ k) ^ 2) /
          ((ω k) ^ 2 - (ω j) ^ 2) ^ 2) +
        2 * ((ω k) ^ 2 / (δ k) ^ 2) *
          (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j ≠ k),
            (δ j) ^ 2 / ((ω k) ^ 2 - (ω j) ^ 2)) ^ 2))

/-- Definitional unfolding of `veselicCoeffB`. -/
theorem veselicCoeffB_def {n : ℕ} (ω z δ : Fin n → ℝ) (s₁ s₀ : ℕ) :
    veselicCoeffB ω z δ s₁ s₀ =
      ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ s₁ ≤ k.1 ∧ k.1 ≤ s₀),
        (z k * (δ k) ^ 2 / (2 * (ω k) ^ 2) +
          z k * ((∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j ≠ k),
            (3 * (ω k) ^ 2 * (δ j) ^ 2 + (ω k) ^ 2 * (δ k) ^ 2 +
              (ω j) ^ 2 * (δ j) ^ 2 + (ω j) ^ 2 * (δ k) ^ 2) /
              ((ω k) ^ 2 - (ω j) ^ 2) ^ 2) +
            2 * ((ω k) ^ 2 / (δ k) ^ 2) *
              (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j ≠ k),
                (δ j) ^ 2 / ((ω k) ^ 2 - (ω j) ^ 2)) ^ 2)) := rfl

/-- Positivity of `veselicCoeffA` when weights are nonnegative, at least one selected mode has
strictly positive weight, and all modal damping entries `δ_k` are nonzero. -/
theorem veselicCoeffA_pos {n : ℕ} {z δ : Fin n → ℝ} {s₁ s₀ : ℕ}
    (hz_nonneg : ∀ k : Fin n, 0 ≤ z k)
    (hz_pos : ∃ k : Fin n, s₁ ≤ k.1 ∧ k.1 ≤ s₀ ∧ 0 < z k)
    (hδ : ∀ k : Fin n, δ k ≠ 0) :
    0 < veselicCoeffA z δ s₁ s₀ := by
  unfold veselicCoeffA
  refine Finset.sum_pos' (fun k _ ↦ ?_) ?_
  · exact div_nonneg (mul_nonneg zero_le_two (hz_nonneg k)) (sq_nonneg _)
  · obtain ⟨k, hk1, hk2, hzk⟩ := hz_pos
    refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk1, hk2⟩, ?_⟩
    exact div_pos (mul_pos zero_lt_two hzk) (sq_pos_of_ne_zero (hδ k))

/-- Positivity of `veselicCoeffB` under distinct positive eigenfrequencies, nonzero modal
damping components, and nonnegative weights with at least one positive selected weight. -/
theorem veselicCoeffB_pos {n : ℕ} {ω z δ : Fin n → ℝ} {s₁ s₀ : ℕ}
    (hω : ∀ k : Fin n, 0 < ω k)
    (hω_inj : Pairwise (fun i j : Fin n ↦ (ω i) ^ 2 ≠ (ω j) ^ 2))
    (hz_nonneg : ∀ k : Fin n, 0 ≤ z k)
    (hz_pos : ∃ k : Fin n, s₁ ≤ k.1 ∧ k.1 ≤ s₀ ∧ 0 < z k)
    (hδ : ∀ k : Fin n, δ k ≠ 0) :
    0 < veselicCoeffB ω z δ s₁ s₀ := by
  have hterm_nonneg : ∀ k : Fin n, 0 ≤
      z k * (δ k) ^ 2 / (2 * (ω k) ^ 2) +
        z k * ((∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j ≠ k),
          (3 * (ω k) ^ 2 * (δ j) ^ 2 + (ω k) ^ 2 * (δ k) ^ 2 +
            (ω j) ^ 2 * (δ j) ^ 2 + (ω j) ^ 2 * (δ k) ^ 2) /
            ((ω k) ^ 2 - (ω j) ^ 2) ^ 2) +
          2 * ((ω k) ^ 2 / (δ k) ^ 2) *
            (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j ≠ k),
              (δ j) ^ 2 / ((ω k) ^ 2 - (ω j) ^ 2)) ^ 2) := by
    intro k
    have h1 : 0 ≤ z k * (δ k) ^ 2 / (2 * (ω k) ^ 2) :=
      div_nonneg (mul_nonneg (hz_nonneg k) (sq_nonneg _)) (mul_nonneg zero_le_two (sq_nonneg _))
    have h2 : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j ≠ k),
        (3 * (ω k) ^ 2 * (δ j) ^ 2 + (ω k) ^ 2 * (δ k) ^ 2 +
          (ω j) ^ 2 * (δ j) ^ 2 + (ω j) ^ 2 * (δ k) ^ 2) /
          ((ω k) ^ 2 - (ω j) ^ 2) ^ 2 := by
      refine Finset.sum_nonneg fun j _ ↦ div_nonneg ?_ (sq_nonneg _)
      have ha : 0 ≤ 3 * (ω k) ^ 2 * (δ j) ^ 2 := by positivity
      have hb : 0 ≤ (ω k) ^ 2 * (δ k) ^ 2 := by positivity
      have hc : 0 ≤ (ω j) ^ 2 * (δ j) ^ 2 := by positivity
      have hd : 0 ≤ (ω j) ^ 2 * (δ k) ^ 2 := by positivity
      linarith
    have h3 : 0 ≤ 2 * ((ω k) ^ 2 / (δ k) ^ 2) *
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j ≠ k),
          (δ j) ^ 2 / ((ω k) ^ 2 - (ω j) ^ 2)) ^ 2 := by positivity
    exact add_nonneg h1 (mul_nonneg (hz_nonneg k) (add_nonneg h2 h3))
  unfold veselicCoeffB
  refine Finset.sum_pos' (fun k _ ↦ hterm_nonneg k) ?_
  obtain ⟨k, hk1, hk2, hzk⟩ := hz_pos
  refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk1, hk2⟩, ?_⟩
  have h1 : 0 < z k * (δ k) ^ 2 / (2 * (ω k) ^ 2) :=
    div_pos (mul_pos hzk (sq_pos_of_ne_zero (hδ k)))
      (mul_pos zero_lt_two (sq_pos_of_pos (hω k)))
  have h2 : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j ≠ k),
      (3 * (ω k) ^ 2 * (δ j) ^ 2 + (ω k) ^ 2 * (δ k) ^ 2 +
        (ω j) ^ 2 * (δ j) ^ 2 + (ω j) ^ 2 * (δ k) ^ 2) /
        ((ω k) ^ 2 - (ω j) ^ 2) ^ 2 := by
    refine Finset.sum_nonneg fun j hj ↦ div_nonneg ?_ (sq_nonneg _)
    have hne : j ≠ k := (Finset.mem_filter.mp hj).2
    have _ := hω_inj hne
    positivity
  have h3 : 0 ≤ 2 * ((ω k) ^ 2 / (δ k) ^ 2) *
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j ≠ k),
        (δ j) ^ 2 / ((ω k) ^ 2 - (ω j) ^ 2)) ^ 2 := by positivity
  linarith [mul_nonneg hzk.le (add_nonneg h2 h3)]

private lemma lyap_inl_inl {n : ℕ} {ω δ : Fin n → ℝ} {v : ℝ}
    {X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hLyap : (singleDamperMatrix ω δ v)ᵀ * X + X * singleDamperMatrix ω δ v = -1)
    (i j : Fin n) :
    ω i * X (Sum.inr i) (Sum.inl j) + ω j * X (Sum.inl i) (Sum.inr j) =
      if i = j then 1 else 0 := by
  have h := congr_fun (congr_fun hLyap (Sum.inl i)) (Sum.inl j)
  simp only [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, transpose_apply,
    singleDamperMatrix_inl_inl, singleDamperMatrix_inr_inl, zero_mul, Finset.sum_const_zero,
    zero_add, mul_zero] at h
  have hi : ∑ x : Fin n, (if x = i then -ω x else 0) * X (Sum.inr x) (Sum.inl j) =
      -ω i * X (Sum.inr i) (Sum.inl j) := by
    simp [ite_mul]
  have hj : ∑ x : Fin n, X (Sum.inl i) (Sum.inr x) * (if x = j then -ω x else 0) =
      -ω j * X (Sum.inl i) (Sum.inr j) := by
    simp [mul_comm]
  rw [hi, hj] at h
  simp only [Matrix.neg_apply, Matrix.one_apply, Sum.inl.injEq] at h
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte] at h ⊢
    linarith
  · simp only [hij, ↓reduceIte] at h ⊢
    linarith

private lemma lyap_inl_inr {n : ℕ} {ω δ : Fin n → ℝ} {v : ℝ}
    {X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hLyap : (singleDamperMatrix ω δ v)ᵀ * X + X * singleDamperMatrix ω δ v = -1)
    (i j : Fin n) :
    ω j * X (Sum.inl i) (Sum.inl j) =
      ω i * X (Sum.inr i) (Sum.inr j) +
        v * δ j * ∑ m : Fin n, X (Sum.inl i) (Sum.inr m) * δ m := by
  have h := congr_fun (congr_fun hLyap (Sum.inl i)) (Sum.inr j)
  simp only [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, transpose_apply,
    singleDamperMatrix_inl_inl, singleDamperMatrix_inr_inl, singleDamperMatrix_inl_inr,
    singleDamperMatrix_inr_inr, zero_mul, Finset.sum_const_zero, zero_add, Matrix.neg_apply,
    Matrix.one_apply, reduceCtorEq, ↓reduceIte] at h
  have hi : ∑ x : Fin n, (if x = i then -ω x else 0) * X (Sum.inr x) (Sum.inr j) =
      -ω i * X (Sum.inr i) (Sum.inr j) := by
    simp [ite_mul]
  have hj : ∑ x : Fin n, X (Sum.inl i) (Sum.inl x) * (if x = j then ω x else 0) =
      ω j * X (Sum.inl i) (Sum.inl j) := by
    simp [mul_comm]
  have hm : ∑ x : Fin n, X (Sum.inl i) (Sum.inr x) * -(v * δ x * δ j) =
      -(v * δ j * ∑ x : Fin n, X (Sum.inl i) (Sum.inr x) * δ x) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hi, hj, hm] at h
  linarith

private lemma lyap_inr_inr {n : ℕ} {ω δ : Fin n → ℝ} {v : ℝ}
    {X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hX : X.IsSymm)
    (hLyap : (singleDamperMatrix ω δ v)ᵀ * X + X * singleDamperMatrix ω δ v = -1)
    (i j : Fin n) :
    ω i * X (Sum.inl i) (Sum.inr j) + ω j * X (Sum.inl j) (Sum.inr i) -
      v * (δ i * (∑ m : Fin n, X (Sum.inr j) (Sum.inr m) * δ m) +
        δ j * (∑ m : Fin n, X (Sum.inr i) (Sum.inr m) * δ m)) =
      if i = j then -1 else 0 := by
  have h := congr_fun (congr_fun hLyap (Sum.inr i)) (Sum.inr j)
  simp only [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, transpose_apply,
    singleDamperMatrix_inl_inr, singleDamperMatrix_inr_inr] at h
  have h1 : ∑ x : Fin n, (if x = i then ω x else 0) * X (Sum.inl x) (Sum.inr j) =
      ω i * X (Sum.inl i) (Sum.inr j) := by
    simp [ite_mul]
  have h2 : ∑ x : Fin n, -(v * δ x * δ i) * X (Sum.inr x) (Sum.inr j) =
      -(v * δ i * ∑ x : Fin n, X (Sum.inr j) (Sum.inr x) * δ x) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hsym : X (Sum.inr x) (Sum.inr j) = X (Sum.inr j) (Sum.inr x) := hX.apply _ _
    rw [hsym]
    ring
  have h3 : ∑ x : Fin n, X (Sum.inr i) (Sum.inl x) * (if x = j then ω x else 0) =
      ω j * X (Sum.inl j) (Sum.inr i) := by
    have hsym : X (Sum.inr i) (Sum.inl j) = X (Sum.inl j) (Sum.inr i) := hX.apply _ _
    simp [hsym, mul_comm]
  have h4 : ∑ x : Fin n, X (Sum.inr i) (Sum.inr x) * -(v * δ x * δ j) =
      -(v * δ j * ∑ x : Fin n, X (Sum.inr i) (Sum.inr x) * δ x) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  rw [h1, h2, h3, h4] at h
  simp only [Matrix.neg_apply, Matrix.one_apply, Sum.inr.injEq] at h
  split_ifs at h ⊢ <;> linarith

private lemma x12_diag {n : ℕ} {ω δ : Fin n → ℝ} {v : ℝ}
    {X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hX : X.IsSymm)
    (hLyap : (singleDamperMatrix ω δ v)ᵀ * X + X * singleDamperMatrix ω δ v = -1)
    {k : Fin n} (hωk : ω k ≠ 0) :
    X (Sum.inl k) (Sum.inr k) = 1 / (2 * ω k) := by
  have h := lyap_inl_inl hLyap k k
  have hsym : X (Sum.inr k) (Sum.inl k) = X (Sum.inl k) (Sum.inr k) := hX.apply _ _
  rw [hsym] at h
  simp only [↓reduceIte] at h
  rw [eq_div_iff (mul_ne_zero two_ne_zero hωk)]
  linarith

private lemma sum_x22_mul_delta {n : ℕ} {ω δ : Fin n → ℝ} {v : ℝ} (hv : v ≠ 0)
    {X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hX : X.IsSymm)
    (hLyap : (singleDamperMatrix ω δ v)ᵀ * X + X * singleDamperMatrix ω δ v = -1)
    {k : Fin n} (hωk : ω k ≠ 0) (hδk : δ k ≠ 0) :
    ∑ m : Fin n, X (Sum.inr k) (Sum.inr m) * δ m = 1 / (v * δ k) := by
  have h := lyap_inr_inr hX hLyap k k
  simp only [↓reduceIte] at h
  rw [x12_diag hX hLyap hωk] at h
  have hcancel : ω k * (1 / (2 * ω k)) + ω k * (1 / (2 * ω k)) = 1 := by
    field_simp [hωk]
    ring
  rw [eq_div_iff (mul_ne_zero hv hδk)]
  linarith

private lemma x12_offdiag {n : ℕ} {ω δ : Fin n → ℝ} {v : ℝ} (hv : v ≠ 0)
    {X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hX : X.IsSymm)
    (hLyap : (singleDamperMatrix ω δ v)ᵀ * X + X * singleDamperMatrix ω δ v = -1)
    {i j : Fin n} (hij : i ≠ j) (hωi : ω i ≠ 0) (hωj : ω j ≠ 0)
    (hωij : (ω i) ^ 2 ≠ (ω j) ^ 2) (hδi : δ i ≠ 0) (hδj : δ j ≠ 0) :
    X (Sum.inl i) (Sum.inr j) =
      ω i * ((δ i) ^ 2 + (δ j) ^ 2) / (δ i * δ j * ((ω i) ^ 2 - (ω j) ^ 2)) := by
  have h1 := lyap_inl_inl hLyap j i
  have hsym : X (Sum.inr j) (Sum.inl i) = X (Sum.inl i) (Sum.inr j) := hX.apply _ _
  rw [hsym] at h1
  simp only [hij.symm, ↓reduceIte] at h1
  have h2 := lyap_inr_inr hX hLyap i j
  simp only [hij, ↓reduceIte] at h2
  rw [sum_x22_mul_delta hv hX hLyap hωj hδj,
    sum_x22_mul_delta hv hX hLyap hωi hδi] at h2
  have hsub : (ω i) ^ 2 - (ω j) ^ 2 ≠ 0 := sub_ne_zero.mpr hωij
  have hcomb : ((ω i) ^ 2 - (ω j) ^ 2) * X (Sum.inl i) (Sum.inr j) =
      ω i * (ω i * X (Sum.inl i) (Sum.inr j) + ω j * X (Sum.inl j) (Sum.inr i)) -
        ω j * (ω j * X (Sum.inl i) (Sum.inr j) + ω i * X (Sum.inl j) (Sum.inr i)) := by ring
  rw [h1, mul_zero, sub_zero] at hcomb
  have hlin : ω i * X (Sum.inl i) (Sum.inr j) + ω j * X (Sum.inl j) (Sum.inr i) =
      ((δ i) ^ 2 + (δ j) ^ 2) / (δ i * δ j) := by
    field_simp [hv, hδi, hδj] at h2 ⊢
    linarith
  rw [hlin] at hcomb
  rw [eq_div_iff (mul_ne_zero (mul_ne_zero hδi hδj) hsub)]
  calc
    X (Sum.inl i) (Sum.inr j) * (δ i * δ j * ((ω i) ^ 2 - (ω j) ^ 2)) =
        (((ω i) ^ 2 - (ω j) ^ 2) * X (Sum.inl i) (Sum.inr j)) * (δ i * δ j) := by ring
    _ = (ω i * (((δ i) ^ 2 + (δ j) ^ 2) / (δ i * δ j))) * (δ i * δ j) := by rw [hcomb]
    _ = ω i * ((δ i) ^ 2 + (δ j) ^ 2) := by field_simp [hδi, hδj]

private lemma x22_offdiag {n : ℕ} {ω δ : Fin n → ℝ} {v : ℝ}
    {X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hX : X.IsSymm)
    (hLyap : (singleDamperMatrix ω δ v)ᵀ * X + X * singleDamperMatrix ω δ v = -1)
    {i j : Fin n} (_hij : i ≠ j) (hωij : (ω i) ^ 2 ≠ (ω j) ^ 2) :
    X (Sum.inr i) (Sum.inr j) =
      v * (ω j * δ i * (∑ m : Fin n, X (Sum.inl j) (Sum.inr m) * δ m) -
        ω i * δ j * (∑ m : Fin n, X (Sum.inl i) (Sum.inr m) * δ m)) /
        ((ω i) ^ 2 - (ω j) ^ 2) := by
  have h1 := lyap_inl_inr hLyap i j
  have h2 := lyap_inl_inr hLyap j i
  have hsym11 : X (Sum.inl j) (Sum.inl i) = X (Sum.inl i) (Sum.inl j) := hX.apply _ _
  have hsym22 : X (Sum.inr j) (Sum.inr i) = X (Sum.inr i) (Sum.inr j) := hX.apply _ _
  rw [hsym11, hsym22] at h2
  have hsub : (ω i) ^ 2 - (ω j) ^ 2 ≠ 0 := sub_ne_zero.mpr hωij
  rw [eq_div_iff hsub]
  have hcomb : ((ω i) ^ 2 - (ω j) ^ 2) * X (Sum.inr i) (Sum.inr j) =
      (ω i * (ω j * X (Sum.inl i) (Sum.inl j)) - ω j * (ω i * X (Sum.inl i) (Sum.inl j))) +
        v * (ω j * δ i * (∑ m : Fin n, X (Sum.inl j) (Sum.inr m) * δ m) -
          ω i * δ j * (∑ m : Fin n, X (Sum.inl i) (Sum.inr m) * δ m)) := by
    rw [h1, h2]
    ring
  linarith

private lemma sum_x12_mul_delta {n : ℕ} {ω δ : Fin n → ℝ} {v : ℝ} (hv : v ≠ 0)
    {X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hX : X.IsSymm)
    (hLyap : (singleDamperMatrix ω δ v)ᵀ * X + X * singleDamperMatrix ω δ v = -1)
    (hω : ∀ k, ω k ≠ 0) (hω_inj : Pairwise (fun i j : Fin n ↦ (ω i) ^ 2 ≠ (ω j) ^ 2))
    (hδ : ∀ k, δ k ≠ 0) (k : Fin n) :
    ∑ m : Fin n, X (Sum.inl k) (Sum.inr m) * δ m =
      δ k / (2 * ω k) +
        (ω k / δ k) * ∑ m ∈ Finset.univ.filter (fun m : Fin n ↦ m ≠ k),
          ((δ k) ^ 2 + (δ m) ^ 2) / ((ω k) ^ 2 - (ω m) ^ 2) := by
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun m : Fin n ↦ X (Sum.inl k) (Sum.inr m) * δ m) (Finset.mem_univ k)
  rw [← hsplit, x12_diag hX hLyap (hω k)]
  have herase : Finset.univ.erase k = Finset.univ.filter (fun m : Fin n ↦ m ≠ k) := by
    ext m
    simp
  rw [herase, Finset.mul_sum]
  congr 1
  · field_simp [hω k]
  · refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmk : m ≠ k := (Finset.mem_filter.mp hm).2
    rw [x12_offdiag hv hX hLyap hmk.symm (hω k) (hω m) (hω_inj hmk.symm) (hδ k) (hδ m)]
    field_simp [hδ k, hδ m, sub_ne_zero.mpr (hω_inj hmk.symm)]

private lemma partial_fraction_triple {a b c : ℝ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    b / ((a - b) * (b - c)) + c / ((a - c) * (c - b)) = a / ((a - b) * (a - c)) := by
  have h1 : a - b ≠ 0 := sub_ne_zero.mpr hab
  have h2 : a - c ≠ 0 := sub_ne_zero.mpr hac
  have h3 : b - c ≠ 0 := sub_ne_zero.mpr hbc
  have h4 : c - b ≠ 0 := sub_ne_zero.mpr hbc.symm
  field_simp [h1, h2, h3, h4]
  ring

private lemma triple_sum_identity {n : ℕ} (ω δ : Fin n → ℝ)
    (hω_inj : Pairwise (fun i j : Fin n ↦ (ω i) ^ 2 ≠ (ω j) ^ 2)) (k : Fin n) :
    2 * (ω k) ^ 2 *
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j ≠ k), 1 / ((ω k) ^ 2 - (ω j) ^ 2)) *
      (∑ m ∈ Finset.univ.filter (fun m : Fin n ↦ m ≠ k),
        (δ m) ^ 2 / ((ω k) ^ 2 - (ω m) ^ 2)) -
    2 * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j ≠ k),
      (ω j) ^ 2 *
        (∑ m ∈ Finset.univ.filter (fun m : Fin n ↦ m ≠ j ∧ m ≠ k),
          ((δ j) ^ 2 + (δ m) ^ 2) / ((ω j) ^ 2 - (ω m) ^ 2)) /
        ((ω k) ^ 2 - (ω j) ^ 2) =
    ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j ≠ k),
      2 * (ω k) ^ 2 * (δ j) ^ 2 / ((ω k) ^ 2 - (ω j) ^ 2) ^ 2 := by
  let S := Finset.univ.filter (fun j : Fin n ↦ j ≠ k)
  have hprod :
      2 * (ω k) ^ 2 * (∑ j ∈ S, 1 / ((ω k) ^ 2 - (ω j) ^ 2)) *
        (∑ m ∈ S, (δ m) ^ 2 / ((ω k) ^ 2 - (ω m) ^ 2)) =
      (∑ j ∈ S, 2 * (ω k) ^ 2 * (δ j) ^ 2 / ((ω k) ^ 2 - (ω j) ^ 2) ^ 2) +
        ∑ j ∈ S, ∑ m ∈ S.filter (fun m : Fin n ↦ m ≠ j),
          2 * (ω k) ^ 2 * (δ m) ^ 2 /
            (((ω k) ^ 2 - (ω j) ^ 2) * ((ω k) ^ 2 - (ω m) ^ 2)) := by
    rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have herase_j :
        ∑ m ∈ S, (2 * (ω k) ^ 2) *
          ((1 / ((ω k) ^ 2 - (ω j) ^ 2)) * ((δ m) ^ 2 / ((ω k) ^ 2 - (ω m) ^ 2))) =
        (2 * (ω k) ^ 2) *
          ((1 / ((ω k) ^ 2 - (ω j) ^ 2)) * ((δ j) ^ 2 / ((ω k) ^ 2 - (ω j) ^ 2))) +
        ∑ m ∈ S.erase j, (2 * (ω k) ^ 2) *
          ((1 / ((ω k) ^ 2 - (ω j) ^ 2)) * ((δ m) ^ 2 / ((ω k) ^ 2 - (ω m) ^ 2))) :=
      (Finset.add_sum_erase S _ hj).symm
    rw [Finset.mul_sum]
    rw [herase_j]
    congr 1
    · rw [one_div_mul_eq_div, div_div, ← sq]; ring
    · refine Finset.sum_congr (Finset.ext fun m ↦ by simp [S, and_comm]) fun m _ ↦ ?_
      rw [one_div_mul_eq_div, div_div]; ring
  have hsymm_pair :
      ∑ j ∈ S, ∑ m ∈ S.filter (fun m : Fin n ↦ m ≠ j),
        2 * (ω k) ^ 2 * (δ m) ^ 2 /
          (((ω k) ^ 2 - (ω j) ^ 2) * ((ω k) ^ 2 - (ω m) ^ 2)) =
      ∑ j ∈ S, ∑ m ∈ S.filter (fun m : Fin n ↦ m ≠ j),
        (ω k) ^ 2 * ((δ j) ^ 2 + (δ m) ^ 2) /
          (((ω k) ^ 2 - (ω j) ^ 2) * ((ω k) ^ 2 - (ω m) ^ 2)) := by
    have hswap :
        ∑ j ∈ S, ∑ m ∈ S.filter (fun m : Fin n ↦ m ≠ j),
          2 * (ω k) ^ 2 * (δ m) ^ 2 /
            (((ω k) ^ 2 - (ω j) ^ 2) * ((ω k) ^ 2 - (ω m) ^ 2)) =
        ∑ j ∈ S, ∑ m ∈ S.filter (fun m : Fin n ↦ m ≠ j),
          2 * (ω k) ^ 2 * (δ j) ^ 2 /
            (((ω k) ^ 2 - (ω j) ^ 2) * ((ω k) ^ 2 - (ω m) ^ 2)) := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
      by_cases hmj : m = j
      · subst hmj
        simp
      · simp only [hmj, ne_comm.mp hmj, ne_eq, not_false_eq_true, ↓reduceIte]
        ring
    linarith [show
      (∑ j ∈ S, ∑ m ∈ S.filter (fun m : Fin n ↦ m ≠ j),
        2 * (ω k) ^ 2 * (δ m) ^ 2 /
          (((ω k) ^ 2 - (ω j) ^ 2) * ((ω k) ^ 2 - (ω m) ^ 2))) +
      (∑ j ∈ S, ∑ m ∈ S.filter (fun m : Fin n ↦ m ≠ j),
        2 * (ω k) ^ 2 * (δ j) ^ 2 /
          (((ω k) ^ 2 - (ω j) ^ 2) * ((ω k) ^ 2 - (ω m) ^ 2))) =
      2 * ∑ j ∈ S, ∑ m ∈ S.filter (fun m : Fin n ↦ m ≠ j),
        (ω k) ^ 2 * ((δ j) ^ 2 + (δ m) ^ 2) /
          (((ω k) ^ 2 - (ω j) ^ 2) * ((ω k) ^ 2 - (ω m) ^ 2)) by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ by ring]
  have hsecond :
      2 * ∑ j ∈ S,
        (ω j) ^ 2 *
          (∑ m ∈ Finset.univ.filter (fun m : Fin n ↦ m ≠ j ∧ m ≠ k),
            ((δ j) ^ 2 + (δ m) ^ 2) / ((ω j) ^ 2 - (ω m) ^ 2)) /
          ((ω k) ^ 2 - (ω j) ^ 2) =
      ∑ j ∈ S, ∑ m ∈ S.filter (fun m : Fin n ↦ m ≠ j),
        (ω k) ^ 2 * ((δ j) ^ 2 + (δ m) ^ 2) /
          (((ω k) ^ 2 - (ω j) ^ 2) * ((ω k) ^ 2 - (ω m) ^ 2)) := by
    have hfilt : ∀ j : Fin n,
        Finset.univ.filter (fun m : Fin n ↦ m ≠ j ∧ m ≠ k) =
          S.filter (fun m : Fin n ↦ m ≠ j) := by
      intro j
      ext m
      simp [S, and_comm]
    have hrewrite :
        2 * ∑ j ∈ S,
          (ω j) ^ 2 *
            (∑ m ∈ Finset.univ.filter (fun m : Fin n ↦ m ≠ j ∧ m ≠ k),
              ((δ j) ^ 2 + (δ m) ^ 2) / ((ω j) ^ 2 - (ω m) ^ 2)) /
            ((ω k) ^ 2 - (ω j) ^ 2) =
        ∑ j ∈ S, ∑ m ∈ S.filter (fun m : Fin n ↦ m ≠ j),
          2 * (ω j) ^ 2 * ((δ j) ^ 2 + (δ m) ^ 2) /
            (((ω k) ^ 2 - (ω j) ^ 2) * ((ω j) ^ 2 - (ω m) ^ 2)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hfilt j, mul_div_assoc', Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun m _ ↦ by
        rw [← mul_div_assoc', ← mul_div_assoc', div_div]
        ring
    have hswap2 :
        ∑ j ∈ S, ∑ m ∈ S.filter (fun m : Fin n ↦ m ≠ j),
          2 * (ω j) ^ 2 * ((δ j) ^ 2 + (δ m) ^ 2) /
            (((ω k) ^ 2 - (ω j) ^ 2) * ((ω j) ^ 2 - (ω m) ^ 2)) =
        ∑ j ∈ S, ∑ m ∈ S.filter (fun m : Fin n ↦ m ≠ j),
          2 * (ω m) ^ 2 * ((δ j) ^ 2 + (δ m) ^ 2) /
            (((ω k) ^ 2 - (ω m) ^ 2) * ((ω m) ^ 2 - (ω j) ^ 2)) := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
      by_cases hmj : m = j
      · subst hmj
        simp
      · simp only [hmj, ne_comm.mp hmj, ne_eq, not_false_eq_true, ↓reduceIte]
        ring
    have havg :
        (∑ j ∈ S, ∑ m ∈ S.filter (fun m ↦ m ≠ j),
          2 * (ω j) ^ 2 * ((δ j) ^ 2 + (δ m) ^ 2) /
            (((ω k) ^ 2 - (ω j) ^ 2) * ((ω j) ^ 2 - (ω m) ^ 2))) +
        (∑ j ∈ S, ∑ m ∈ S.filter (fun m ↦ m ≠ j),
          2 * (ω m) ^ 2 * ((δ j) ^ 2 + (δ m) ^ 2) /
            (((ω k) ^ 2 - (ω m) ^ 2) * ((ω m) ^ 2 - (ω j) ^ 2))) =
        2 * ∑ j ∈ S, ∑ m ∈ S.filter (fun m ↦ m ≠ j),
          (ω k) ^ 2 * ((δ j) ^ 2 + (δ m) ^ 2) /
            (((ω k) ^ 2 - (ω j) ^ 2) * ((ω k) ^ 2 - (ω m) ^ 2)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hjk : j ≠ k := (Finset.mem_filter.mp hj).2
      have hmk : m ≠ k := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2
      have hmj : m ≠ j := (Finset.mem_filter.mp hm).2
      have hpf := partial_fraction_triple (hω_inj hjk.symm) (hω_inj hmk.symm) (hω_inj hmj.symm)
      calc
        2 * (ω j) ^ 2 * ((δ j) ^ 2 + (δ m) ^ 2) /
            (((ω k) ^ 2 - (ω j) ^ 2) * ((ω j) ^ 2 - (ω m) ^ 2)) +
          2 * (ω m) ^ 2 * ((δ j) ^ 2 + (δ m) ^ 2) /
            (((ω k) ^ 2 - (ω m) ^ 2) * ((ω m) ^ 2 - (ω j) ^ 2)) =
            2 * ((δ j) ^ 2 + (δ m) ^ 2) *
              ((ω j) ^ 2 / (((ω k) ^ 2 - (ω j) ^ 2) * ((ω j) ^ 2 - (ω m) ^ 2)) +
                (ω m) ^ 2 / (((ω k) ^ 2 - (ω m) ^ 2) * ((ω m) ^ 2 - (ω j) ^ 2))) := by ring
        _ = 2 * ((δ j) ^ 2 + (δ m) ^ 2) *
              ((ω k) ^ 2 / (((ω k) ^ 2 - (ω j) ^ 2) * ((ω k) ^ 2 - (ω m) ^ 2))) := by rw [hpf]
        _ = 2 * ((ω k) ^ 2 * ((δ j) ^ 2 + (δ m) ^ 2) /
              (((ω k) ^ 2 - (ω j) ^ 2) * ((ω k) ^ 2 - (ω m) ^ 2))) := by ring
    linarith
  linarith

private lemma diag_block_sum_formula {n : ℕ} {ω δ : Fin n → ℝ} {v : ℝ} (hv : v ≠ 0)
    {X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hX : X.IsSymm)
    (hLyap : (singleDamperMatrix ω δ v)ᵀ * X + X * singleDamperMatrix ω δ v = -1)
    (hω : ∀ k, ω k ≠ 0) (hω_inj : Pairwise (fun i j : Fin n ↦ (ω i) ^ 2 ≠ (ω j) ^ 2))
    (hδ : ∀ k, δ k ≠ 0) (k : Fin n) :
    X (Sum.inl k) (Sum.inl k) + X (Sum.inr k) (Sum.inr k) =
      (2 / (δ k) ^ 2) / v +
        ((δ k) ^ 2 / (2 * (ω k) ^ 2) +
          ((∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j ≠ k),
            (3 * (ω k) ^ 2 * (δ j) ^ 2 + (ω k) ^ 2 * (δ k) ^ 2 +
              (ω j) ^ 2 * (δ j) ^ 2 + (ω j) ^ 2 * (δ k) ^ 2) /
              ((ω k) ^ 2 - (ω j) ^ 2) ^ 2) +
            2 * ((ω k) ^ 2 / (δ k) ^ 2) *
              (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j ≠ k),
                (δ j) ^ 2 / ((ω k) ^ 2 - (ω j) ^ 2)) ^ 2)) * v := by
  let S := Finset.univ.filter (fun j : Fin n ↦ j ≠ k)
  let T : Fin n → ℝ := fun i ↦
    ∑ m ∈ Finset.univ.filter (fun m : Fin n ↦ m ≠ i),
      ((δ i) ^ 2 + (δ m) ^ 2) / ((ω i) ^ 2 - (ω m) ^ 2)
  have h11 : X (Sum.inl k) (Sum.inl k) =
      X (Sum.inr k) (Sum.inr k) +
        (v * δ k / ω k) * ∑ m : Fin n, X (Sum.inl k) (Sum.inr m) * δ m := by
    have h := lyap_inl_inr hLyap k k
    field_simp [hω k] at h ⊢
    linarith
  have hs22 : X (Sum.inr k) (Sum.inr k) * δ k +
      ∑ j ∈ S, X (Sum.inr k) (Sum.inr j) * δ j = 1 / (v * δ k) := by
    have h := sum_x22_mul_delta hv hX hLyap (hω k) (hδ k)
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)] at h
    have her : Finset.univ.erase k = S := by
      ext m
      simp [S]
    rwa [her] at h
  have h22 : X (Sum.inr k) (Sum.inr k) =
      1 / (v * (δ k) ^ 2) - (1 / δ k) * ∑ j ∈ S, X (Sum.inr k) (Sum.inr j) * δ j := by
    rw [eq_sub_iff_add_eq]
    calc
      X (Sum.inr k) (Sum.inr k) + (1 / δ k) * ∑ j ∈ S, X (Sum.inr k) (Sum.inr j) * δ j =
          (X (Sum.inr k) (Sum.inr k) * δ k + ∑ j ∈ S, X (Sum.inr k) (Sum.inr j) * δ j) / δ k := by
        field_simp [hδ k]
      _ = (1 / (v * δ k)) / δ k := by rw [hs22]
      _ = 1 / (v * (δ k) ^ 2) := by ring
  have hsum_x22 : ∑ j ∈ S, X (Sum.inr k) (Sum.inr j) * δ j =
      v * ∑ j ∈ S,
        (ω j * δ k * δ j * (∑ m : Fin n, X (Sum.inl j) (Sum.inr m) * δ m) -
          ω k * (δ j) ^ 2 * (∑ m : Fin n, X (Sum.inl k) (Sum.inr m) * δ m)) /
          ((ω k) ^ 2 - (ω j) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≠ k := (Finset.mem_filter.mp hj).2
    rw [x22_offdiag hX hLyap hjk.symm (hω_inj hjk.symm)]
    ring
  have hinner : ∑ j ∈ S,
      (ω j * δ k * δ j * (∑ m : Fin n, X (Sum.inl j) (Sum.inr m) * δ m) -
        ω k * (δ j) ^ 2 * (∑ m : Fin n, X (Sum.inl k) (Sum.inr m) * δ m)) /
        ((ω k) ^ 2 - (ω j) ^ 2) =
      ∑ j ∈ S,
        ((ω j) ^ 2 * δ k * T j - ω k * (δ j) ^ 2 * (ω k / δ k * T k)) /
          ((ω k) ^ 2 - (ω j) ^ 2) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sum_x12_mul_delta hv hX hLyap hω hω_inj hδ j,
      sum_x12_mul_delta hv hX hLyap hω hω_inj hδ k]
    dsimp only [T]
    have hcancel :
        ω j * δ k * δ j * (δ j / (2 * ω j) + ω j / δ j * T j) -
          ω k * (δ j) ^ 2 * (δ k / (2 * ω k) + ω k / δ k * T k) =
        (ω j) ^ 2 * δ k * T j - ω k * (δ j) ^ 2 * (ω k / δ k * T k) := by
      field_simp [hω j, hω k, hδ j]
      ring
    rw [hcancel]
  have hTk_split : T k =
      (δ k) ^ 2 * (∑ j ∈ S, 1 / ((ω k) ^ 2 - (ω j) ^ 2)) +
        ∑ j ∈ S, (δ j) ^ 2 / ((ω k) ^ 2 - (ω j) ^ 2) := by
    dsimp only [T, S]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hTj_split : ∑ j ∈ S, (ω j) ^ 2 * T j / ((ω k) ^ 2 - (ω j) ^ 2) =
      (∑ j ∈ S, -(ω j) ^ 2 * ((δ j) ^ 2 + (δ k) ^ 2) / ((ω k) ^ 2 - (ω j) ^ 2) ^ 2) +
        ∑ j ∈ S, (ω j) ^ 2 *
          (∑ m ∈ Finset.univ.filter (fun m : Fin n ↦ m ≠ j ∧ m ≠ k),
            ((δ j) ^ 2 + (δ m) ^ 2) / ((ω j) ^ 2 - (ω m) ^ 2)) /
          ((ω k) ^ 2 - (ω j) ^ 2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≠ k := (Finset.mem_filter.mp hj).2
    have hmem : k ∈ Finset.univ.filter (fun m : Fin n ↦ m ≠ j) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ k, hjk.symm⟩
    have her : (Finset.univ.filter (fun m : Fin n ↦ m ≠ j)).erase k =
        Finset.univ.filter (fun m : Fin n ↦ m ≠ j ∧ m ≠ k) := by
      ext m
      simp [and_comm]
    dsimp only [T]
    rw [← Finset.add_sum_erase _ _ hmem, her]
    have hkj_sub : (ω j) ^ 2 - (ω k) ^ 2 ≠ 0 := sub_ne_zero.mpr (hω_inj hjk)
    have hjk_sub : (ω k) ^ 2 - (ω j) ^ 2 ≠ 0 := sub_ne_zero.mpr (hω_inj hjk.symm)
    have hfirst : (ω j) ^ 2 * (((δ j) ^ 2 + (δ k) ^ 2) / ((ω j) ^ 2 - (ω k) ^ 2)) /
        ((ω k) ^ 2 - (ω j) ^ 2) =
        -(ω j) ^ 2 * ((δ j) ^ 2 + (δ k) ^ 2) / ((ω k) ^ 2 - (ω j) ^ 2) ^ 2 := by
      field_simp [hkj_sub, hjk_sub]
      ring
    rw [mul_add, add_div, hfirst]
  have hdiag_quad :
      T k + 2 * ∑ j ∈ S, (ω j) ^ 2 * ((δ j) ^ 2 + (δ k) ^ 2) / ((ω k) ^ 2 - (ω j) ^ 2) ^ 2 +
        ∑ j ∈ S, 2 * (ω k) ^ 2 * (δ j) ^ 2 / ((ω k) ^ 2 - (ω j) ^ 2) ^ 2 =
      ∑ j ∈ S,
        (3 * (ω k) ^ 2 * (δ j) ^ 2 + (ω k) ^ 2 * (δ k) ^ 2 +
          (ω j) ^ 2 * (δ j) ^ 2 + (ω j) ^ 2 * (δ k) ^ 2) /
          ((ω k) ^ 2 - (ω j) ^ 2) ^ 2 := by
    dsimp only [T, S]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≠ k := (Finset.mem_filter.mp hj).2
    have hjk_sub : (ω k) ^ 2 - (ω j) ^ 2 ≠ 0 := sub_ne_zero.mpr (hω_inj hjk.symm)
    field_simp [hjk_sub]
    ring
  have htriple := triple_sum_identity ω δ hω_inj k
  dsimp only [S] at htriple hTk_split hTj_split hdiag_quad
  rw [h11, h22, hsum_x22, hinner, sum_x12_mul_delta hv hX hLyap hω hω_inj hδ k]
  have hlin_v :
      (1 / (v * (δ k) ^ 2) -
        (1 / δ k) * (v * ∑ j ∈ S,
          ((ω j) ^ 2 * δ k * T j - ω k * (δ j) ^ 2 * (ω k / δ k * T k)) /
            ((ω k) ^ 2 - (ω j) ^ 2))) +
      ((1 / (v * (δ k) ^ 2) -
        (1 / δ k) * (v * ∑ j ∈ S,
          ((ω j) ^ 2 * δ k * T j - ω k * (δ j) ^ 2 * (ω k / δ k * T k)) /
            ((ω k) ^ 2 - (ω j) ^ 2))) +
        (v * δ k / ω k) * (δ k / (2 * ω k) + ω k / δ k * T k)) =
      (2 / (δ k) ^ 2) / v +
        ((δ k) ^ 2 / (2 * (ω k) ^ 2) +
          (T k + 2 * ((ω k) ^ 2 / (δ k) ^ 2) * T k *
              (∑ j ∈ S, (δ j) ^ 2 / ((ω k) ^ 2 - (ω j) ^ 2)) -
            2 * ∑ j ∈ S, (ω j) ^ 2 * T j / ((ω k) ^ 2 - (ω j) ^ 2))) * v := by
    have hsum_split :
        (1 / δ k) * ∑ j ∈ S,
          ((ω j) ^ 2 * δ k * T j - ω k * (δ j) ^ 2 * (ω k / δ k * T k)) /
            ((ω k) ^ 2 - (ω j) ^ 2) =
        (∑ j ∈ S, (ω j) ^ 2 * T j / ((ω k) ^ 2 - (ω j) ^ 2)) -
          ((ω k) ^ 2 / (δ k) ^ 2) * T k *
            (∑ j ∈ S, (δ j) ^ 2 / ((ω k) ^ 2 - (ω j) ^ 2)) := by
      have hsub_sum :
          (∑ j ∈ S, (ω j) ^ 2 * T j / ((ω k) ^ 2 - (ω j) ^ 2)) -
            ((ω k) ^ 2 / (δ k) ^ 2) * T k *
              (∑ j ∈ S, (δ j) ^ 2 / ((ω k) ^ 2 - (ω j) ^ 2)) =
          ∑ j ∈ S,
            ((ω j) ^ 2 * T j / ((ω k) ^ 2 - (ω j) ^ 2) -
              ((ω k) ^ 2 / (δ k) ^ 2) * T k *
                ((δ j) ^ 2 / ((ω k) ^ 2 - (ω j) ^ 2))) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      rw [Finset.mul_sum, hsub_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      field_simp [hδ k]
    have hcoeff1 : (v * δ k / ω k) * (δ k / (2 * ω k) + ω k / δ k * T k) =
        ((δ k) ^ 2 / (2 * (ω k) ^ 2) + T k) * v := by
      field_simp [hω k, hδ k]
    have hv_inv : 1 / (v * (δ k) ^ 2) + 1 / (v * (δ k) ^ 2) = (2 / (δ k) ^ 2) / v := by
      field_simp [hv, hδ k]
      ring
    calc
      (1 / (v * (δ k) ^ 2) -
        (1 / δ k) * (v * ∑ j ∈ S,
          ((ω j) ^ 2 * δ k * T j - ω k * (δ j) ^ 2 * (ω k / δ k * T k)) /
            ((ω k) ^ 2 - (ω j) ^ 2))) +
      ((1 / (v * (δ k) ^ 2) -
        (1 / δ k) * (v * ∑ j ∈ S,
          ((ω j) ^ 2 * δ k * T j - ω k * (δ j) ^ 2 * (ω k / δ k * T k)) /
            ((ω k) ^ 2 - (ω j) ^ 2))) +
        (v * δ k / ω k) * (δ k / (2 * ω k) + ω k / δ k * T k)) =
          (1 / (v * (δ k) ^ 2) + 1 / (v * (δ k) ^ 2)) -
            2 * ((1 / δ k) * ∑ j ∈ S,
              ((ω j) ^ 2 * δ k * T j - ω k * (δ j) ^ 2 * (ω k / δ k * T k)) /
                ((ω k) ^ 2 - (ω j) ^ 2)) * v +
            (v * δ k / ω k) * (δ k / (2 * ω k) + ω k / δ k * T k) := by ring
      _ = (2 / (δ k) ^ 2) / v +
            ((δ k) ^ 2 / (2 * (ω k) ^ 2) +
              (T k + 2 * ((ω k) ^ 2 / (δ k) ^ 2) * T k *
                  (∑ j ∈ S, (δ j) ^ 2 / ((ω k) ^ 2 - (ω j) ^ 2)) -
                2 * ∑ j ∈ S, (ω j) ^ 2 * T j / ((ω k) ^ 2 - (ω j) ^ 2))) * v := by
          rw [hv_inv, hsum_split, hcoeff1]
          ring
  have hTk_expand :
      2 * ((ω k) ^ 2 / (δ k) ^ 2) * T k *
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j ≠ k),
          (δ j) ^ 2 / ((ω k) ^ 2 - (ω j) ^ 2)) =
      2 * (ω k) ^ 2 *
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j ≠ k), 1 / ((ω k) ^ 2 - (ω j) ^ 2)) *
        (∑ m ∈ Finset.univ.filter (fun m : Fin n ↦ m ≠ k),
          (δ m) ^ 2 / ((ω k) ^ 2 - (ω m) ^ 2)) +
      2 * ((ω k) ^ 2 / (δ k) ^ 2) *
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j ≠ k),
          (δ j) ^ 2 / ((ω k) ^ 2 - (ω j) ^ 2)) ^ 2 := by
    rw [hTk_split]
    field_simp [hδ k]
  have h2neg :
      2 * (-(∑ x ∈ Finset.univ.filter (fun j : Fin n ↦ j ≠ k),
          (ω x) ^ 2 * ((δ x) ^ 2 + (δ k) ^ 2) / ((ω k) ^ 2 - (ω x) ^ 2) ^ 2) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j ≠ k), (ω j) ^ 2 *
          (∑ m ∈ Finset.univ.filter (fun m : Fin n ↦ m ≠ j ∧ m ≠ k),
            ((δ j) ^ 2 + (δ m) ^ 2) / ((ω j) ^ 2 - (ω m) ^ 2)) /
          ((ω k) ^ 2 - (ω j) ^ 2)) =
      -(2 * ∑ x ∈ Finset.univ.filter (fun j : Fin n ↦ j ≠ k),
          (ω x) ^ 2 * ((δ x) ^ 2 + (δ k) ^ 2) / ((ω k) ^ 2 - (ω x) ^ 2) ^ 2) +
        2 * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j ≠ k), (ω j) ^ 2 *
          (∑ m ∈ Finset.univ.filter (fun m : Fin n ↦ m ≠ j ∧ m ≠ k),
            ((δ j) ^ 2 + (δ m) ^ 2) / ((ω j) ^ 2 - (ω m) ^ 2)) /
          ((ω k) ^ 2 - (ω j) ^ 2) := by ring
  have hB_eq :
      T k + 2 * ((ω k) ^ 2 / (δ k) ^ 2) * T k *
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j ≠ k),
          (δ j) ^ 2 / ((ω k) ^ 2 - (ω j) ^ 2)) -
      2 * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j ≠ k),
        (ω j) ^ 2 * T j / ((ω k) ^ 2 - (ω j) ^ 2) =
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j ≠ k),
        (3 * (ω k) ^ 2 * (δ j) ^ 2 + (ω k) ^ 2 * (δ k) ^ 2 +
          (ω j) ^ 2 * (δ j) ^ 2 + (ω j) ^ 2 * (δ k) ^ 2) /
          ((ω k) ^ 2 - (ω j) ^ 2) ^ 2) +
      2 * ((ω k) ^ 2 / (δ k) ^ 2) *
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j ≠ k),
          (δ j) ^ 2 / ((ω k) ^ 2 - (ω j) ^ 2)) ^ 2 := by
    rw [hTk_expand, hTj_split]
    simp_rw [neg_mul, neg_div, Finset.sum_neg_distrib]
    rw [h2neg]
    dsimp only [T] at hdiag_quad ⊢
    linarith [hdiag_quad, htriple]
  dsimp only [T, S] at hlin_v ⊢
  rw [hB_eq] at hlin_v
  linarith [hlin_v]

/-- Veselić's single-damper trace formula: for a symmetric solution `X` of
`Aᵀ X + X A = -I` with distinct positive eigenfrequencies `ω_k`, nonzero modal damping entries
`δ_k`, and diagonal modal weight `Z_Δ` supported on `s₁ ≤ k ≤ s₀`,
`tr(Z_Δ X) = a / v + b v`. -/
theorem veselic_trace_formula {n : ℕ} {ω z δ : Fin n → ℝ} {v : ℝ} (hv : v ≠ 0)
    (hω : ∀ k : Fin n, 0 < ω k)
    (hω_inj : Pairwise (fun i j : Fin n ↦ (ω i) ^ 2 ≠ (ω j) ^ 2))
    (hδ : ∀ k : Fin n, δ k ≠ 0) {s₁ s₀ : ℕ}
    (hz : ∀ k : Fin n, ¬ (s₁ ≤ k.1 ∧ k.1 ≤ s₀) → z k = 0)
    {X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hX_symm : X.IsSymm)
    (hLyap : (singleDamperMatrix ω δ v)ᵀ * X + X * singleDamperMatrix ω δ v = -1) :
    Matrix.trace (diagWeightMatrix z * X) =
      veselicCoeffA z δ s₁ s₀ / v + veselicCoeffB ω z δ s₁ s₀ * v := by
  have htrace : Matrix.trace (diagWeightMatrix z * X) =
      ∑ k : Fin n, z k * (X (Sum.inl k) (Sum.inl k) + X (Sum.inr k) (Sum.inr k)) := by
    simp only [Matrix.trace, diag_apply, Matrix.mul_apply, Fintype.sum_sum_type,
      diagWeightMatrix_inl_inl, diagWeightMatrix_inl_inr, diagWeightMatrix_inr_inl,
      diagWeightMatrix_inr_inr, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h1 : ∑ x : Fin n, (if k = x then z k else 0) * X (Sum.inl x) (Sum.inl k) =
        z k * X (Sum.inl k) (Sum.inl k) := by
      simp [ite_mul]
    have h2 : ∑ x : Fin n, (if k = x then z k else 0) * X (Sum.inr x) (Sum.inr k) =
        z k * X (Sum.inr k) (Sum.inr k) := by
      simp [ite_mul]
    rw [h1, h2]
    ring
  rw [htrace]
  have hfilter : ∑ k : Fin n,
      z k * (X (Sum.inl k) (Sum.inl k) + X (Sum.inr k) (Sum.inr k)) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ s₁ ≤ k.1 ∧ k.1 ≤ s₀),
        z k * (X (Sum.inl k) (Sum.inl k) + X (Sum.inr k) (Sum.inr k)) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ ?_
    have hnot : ¬ (s₁ ≤ k.1 ∧ k.1 ≤ s₀) := by
      simpa using hk
    simp [hz k hnot]
  rw [hfilter, veselicCoeffA_def, veselicCoeffB_def, Finset.sum_div, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [diag_block_sum_formula hv hX_symm hLyap (fun i ↦ (hω i).ne') hω_inj hδ k]
  ring

/-! ### Closed-Form Optimal Viscosity, Optimal Trace, and Modal Node Obstruction -/

/-- Closed-form optimal single-damper viscosity `v_opt = √(a / b)`. -/
@[expose] def veselicOptViscosity (a b : ℝ) : ℝ :=
  Real.sqrt (a / b)

/-- Definitional unfolding of `veselicOptViscosity`. -/
theorem veselicOptViscosity_def (a b : ℝ) :
    veselicOptViscosity a b = Real.sqrt (a / b) := rfl

/-- Closed-form optimal single-damper trace `tr(X_opt) = 2 √(a b)`. -/
@[expose] def veselicOptTrace (a b : ℝ) : ℝ :=
  2 * Real.sqrt (a * b)

/-- Definitional unfolding of `veselicOptTrace`. -/
theorem veselicOptTrace_def (a b : ℝ) :
    veselicOptTrace a b = 2 * Real.sqrt (a * b) := rfl

/-- Positivity of `veselicOptViscosity` for `a > 0` and `b > 0`. -/
theorem veselicOptViscosity_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < veselicOptViscosity a b :=
  Real.sqrt_pos.mpr (div_pos ha hb)

/-- Exact evaluation `a / v_opt + b * v_opt = 2 √(a b)` at `v_opt = √(a / b)`. -/
theorem veselicTrace_at_optViscosity {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a / veselicOptViscosity a b + b * veselicOptViscosity a b = veselicOptTrace a b := by
  rw [veselicOptViscosity_def, veselicOptTrace_def, Real.sqrt_div ha.le]
  have hsb : Real.sqrt b ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
  have hsqa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  have hsqb : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb.le
  rw [Real.sqrt_mul ha.le]
  field_simp [hsb]
  nlinarith

/-- Lower bound `2 √(a b) ≤ a / v + b v` for all `v > 0` when `a > 0` and `b > 0`. -/
theorem veselicTrace_ge_optTrace {a b v : ℝ} (ha : 0 < a) (hb : 0 < b) (hv : 0 < v) :
    veselicOptTrace a b ≤ a / v + b * v := by
  rw [veselicOptTrace_def, Real.sqrt_mul ha.le]
  have hsq : 0 ≤ (Real.sqrt a - Real.sqrt b * v) ^ 2 / v :=
    div_nonneg (sq_nonneg _) hv.le
  have hsqa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  have hsqb : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb.le
  rw [le_div_iff₀ hv] at hsq
  have hexp : (Real.sqrt a - Real.sqrt b * v) ^ 2 =
      a + b * v * v - v * (2 * (Real.sqrt a * Real.sqrt b)) := by
    calc
      (Real.sqrt a - Real.sqrt b * v) ^ 2 =
          Real.sqrt a ^ 2 + Real.sqrt b ^ 2 * v * v - v * (2 * (Real.sqrt a * Real.sqrt b)) := by
        ring
      _ = a + b * v * v - v * (2 * (Real.sqrt a * Real.sqrt b)) := by rw [hsqa, hsqb]
  rw [← sub_nonneg, div_add', div_sub', le_div_iff₀ hv]
  · linarith
  · exact hv.ne'
  · exact hv.ne'

/-- Uniqueness of the global minimizer `v = v_opt`: `a / v + b v = 2 √(a b)` if and only if
`v = √(a / b)`. -/
theorem veselicTrace_eq_optTrace_iff {a b v : ℝ} (ha : 0 < a) (hb : 0 < b) (hv : 0 < v) :
    a / v + b * v = veselicOptTrace a b ↔ v = veselicOptViscosity a b := by
  constructor
  · intro heq
    rw [veselicOptTrace_def, Real.sqrt_mul ha.le] at heq
    have hsqa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
    have hsqb : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb.le
    have hmul : (Real.sqrt a - Real.sqrt b * v) ^ 2 = 0 := by
      have h1 : a + b * v ^ 2 = 2 * Real.sqrt a * Real.sqrt b * v := by
        field_simp [hv.ne'] at heq
        linarith
      nlinarith
    have hdiff : Real.sqrt a - Real.sqrt b * v = 0 := sq_eq_zero_iff.mp hmul
    have hsb : Real.sqrt b ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
    rw [veselicOptViscosity_def, Real.sqrt_div ha.le]
    field_simp [hsb]
    linarith
  · rintro rfl
    exact veselicTrace_at_optViscosity ha hb

/-- Modal node obstruction: if a single damper is placed at a node of some eigenmode (`δ_k = 0`),
then `Aᵀ X + X A = -I` has no solution `X`. -/
theorem not_exists_lyap_of_node {n : ℕ} {ω δ : Fin n → ℝ} {v : ℝ}
    (hnode : ∃ k : Fin n, δ k = 0) :
    ¬ ∃ X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ,
      (singleDamperMatrix ω δ v)ᵀ * X + X * singleDamperMatrix ω δ v = -1 := by
  rintro ⟨X, hLyap⟩
  obtain ⟨k, hδk⟩ := hnode
  have h1 := lyap_inl_inl hLyap k k
  simp only [↓reduceIte] at h1
  have h2 := congr_fun (congr_fun hLyap (Sum.inr k)) (Sum.inr k)
  simp only [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, transpose_apply,
    singleDamperMatrix_inl_inr, singleDamperMatrix_inr_inr, hδk, mul_zero, neg_zero, zero_mul,
    Finset.sum_const_zero, add_zero] at h2
  have ha : ∑ x : Fin n, (if x = k then ω x else 0) * X (Sum.inl x) (Sum.inr k) =
      ω k * X (Sum.inl k) (Sum.inr k) := by
    simp [ite_mul]
  have hb : ∑ x : Fin n, X (Sum.inr k) (Sum.inl x) * (if x = k then ω x else 0) =
      ω k * X (Sum.inr k) (Sum.inl k) := by
    simp [mul_comm]
  rw [ha, hb] at h2
  simp at h2
  linarith

/-! ### Analytical String Coefficient Profiles (Section 6) and Non-Vacuity Witness -/

/-- Borg string density profile `ρ(x) = (1 + α_ρ)² / (1 + α_ρ x)⁴` on `[0, 1]`. -/
@[expose] def borgDensity (αρ x : ℝ) : ℝ :=
  (1 + αρ) ^ 2 / (1 + αρ * x) ^ 4

/-- Definitional unfolding of `borgDensity`. -/
theorem borgDensity_def (αρ x : ℝ) :
    borgDensity αρ x = (1 + αρ) ^ 2 / (1 + αρ * x) ^ 4 := rfl

/-- Uniform positivity of `borgDensity αρ` on `[0, 1]` whenever `0 ≤ αρ`. -/
theorem hasUniformPositivity_borgDensity {αρ : ℝ} (hαρ : 0 ≤ αρ) :
    HasUniformPositivity 1 (borgDensity αρ) := by
  refine ⟨(1 + αρ) ^ 2 / (1 + αρ) ^ 4, div_pos (by positivity) (by positivity), fun x hx ↦ ?_⟩
  rw [borgDensity_def]
  have h1 : 1 ≤ 1 + αρ * x := by nlinarith [hx.1]
  have h2 : 1 + αρ * x ≤ 1 + αρ := by nlinarith [hx.2]
  have hpow : (1 + αρ * x) ^ 4 ≤ (1 + αρ) ^ 4 :=
    pow_le_pow_left₀ (by positivity) h2 4
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hpow

/-- Polynomial string density profile `ρ(x) = (1 + α_ρ x)²` on `[0, 1]`. -/
@[expose] def polyDensity (αρ x : ℝ) : ℝ :=
  (1 + αρ * x) ^ 2

/-- Definitional unfolding of `polyDensity`. -/
theorem polyDensity_def (αρ x : ℝ) :
    polyDensity αρ x = (1 + αρ * x) ^ 2 := rfl

/-- Uniform positivity of `polyDensity αρ` on `[0, 1]` whenever `0 ≤ αρ`. -/
theorem hasUniformPositivity_polyDensity {αρ : ℝ} (hαρ : 0 ≤ αρ) :
    HasUniformPositivity 1 (polyDensity αρ) := by
  refine ⟨1, zero_lt_one, fun x hx ↦ ?_⟩
  rw [polyDensity_def]
  have h1 : 1 ≤ 1 + αρ * x := by nlinarith [hx.1]
  nlinarith

/-- Spatially varying aeolian transmission-line tension
`T(x) = 37000 * (1 + 0.1 * (|x - L / 2| / (L / 2)))`. -/
@[expose] def aeolianTension (L x : ℝ) : ℝ :=
  37000 * (1 + 0.1 * (|x - L / 2| / (L / 2)))

/-- Definitional unfolding of `aeolianTension`. -/
theorem aeolianTension_def (L x : ℝ) :
    aeolianTension L x = 37000 * (1 + 0.1 * (|x - L / 2| / (L / 2))) := rfl

/-- Uniform positivity of `aeolianTension L` on `[0, L]` whenever `0 < L`. -/
theorem hasUniformPositivity_aeolianTension {L : ℝ} (hL : 0 < L) :
    HasUniformPositivity L (aeolianTension L) := by
  refine ⟨37000, by norm_num, fun x _ ↦ ?_⟩
  rw [aeolianTension_def]
  have hnonneg : 0 ≤ |x - L / 2| / (L / 2) := div_nonneg (abs_nonneg _) (by linarith)
  linarith

/-- Smooth localized bump density profile `ρ(x) = 10 x (1 - x) exp(-40 (x - 0.2)²) + 0.1`. -/
@[expose] def bumpDensity (x : ℝ) : ℝ :=
  10 * x * (1 - x) * Real.exp (-40 * (x - 0.2) ^ 2) + 0.1

/-- Definitional unfolding of `bumpDensity`. -/
theorem bumpDensity_def (x : ℝ) :
    bumpDensity x = 10 * x * (1 - x) * Real.exp (-40 * (x - 0.2) ^ 2) + 0.1 := rfl

/-- Uniform positivity of `bumpDensity` on `[0, 1]`. -/
theorem hasUniformPositivity_bumpDensity :
    HasUniformPositivity 1 bumpDensity := by
  refine ⟨0.1, by norm_num, fun x hx ↦ ?_⟩
  rw [bumpDensity_def]
  have h1 : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
  have h2 : 0 ≤ 10 * x * (1 - x) * Real.exp (-40 * (x - 0.2) ^ 2) := by
    have hexp : 0 ≤ Real.exp (-40 * (x - 0.2) ^ 2) := (Real.exp_pos _).le
    have hmul : 0 ≤ 10 * x * (1 - x) := by nlinarith [hx.1]
    exact mul_nonneg hmul hexp
  linarith

/-- Joint non-vacuity witness on `n = 2` (`ω = ![1, 2]`, `δ = ![1, 1]`, `z = ![1, 1]`, `v = 1`):
all hypotheses of `veselic_trace_formula` and `veselicTrace_ge_optTrace` hold simultaneously with
explicit rational Lyapunov solution `X` and exact trace `653 / 72`. -/
theorem exists_nontrivial_veselic_witness :
    ∃ (ω z δ : Fin 2 → ℝ) (v : ℝ) (X : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ),
      0 < v ∧
      (∀ k : Fin 2, 0 < ω k) ∧
      Pairwise (fun i j : Fin 2 ↦ (ω i) ^ 2 ≠ (ω j) ^ 2) ∧
      (∀ k : Fin 2, δ k ≠ 0) ∧
      X.IsSymm ∧
      (singleDamperMatrix ω δ v)ᵀ * X + X * singleDamperMatrix ω δ v = -1 ∧
      0 < veselicCoeffA z δ 0 1 ∧
      0 < veselicCoeffB ω z δ 0 1 ∧
      Matrix.trace (diagWeightMatrix z * X) =
        veselicCoeffA z δ 0 1 / v + veselicCoeffB ω z δ 0 1 * v := by
  let ω : Fin 2 → ℝ := ![1, 2]
  let z : Fin 2 → ℝ := ![1, 1]
  let δ : Fin 2 → ℝ := ![1, 1]
  let X11 : Matrix (Fin 2) (Fin 2) ℝ := !![(35 / 18 : ℝ), -(23 / 36); -(23 / 36), (209 / 72)]
  let X12 : Matrix (Fin 2) (Fin 2) ℝ := !![(1 / 2 : ℝ), -(2 / 3); (4 / 3), (1 / 4)]
  let X22 : Matrix (Fin 2) (Fin 2) ℝ := !![(19 / 9 : ℝ), -(10 / 9); -(10 / 9), (19 / 9)]
  let X : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
    Matrix.fromBlocks X11 X12 X12ᵀ X22
  have hω : ∀ k : Fin 2, 0 < ω k := by
    intro k
    fin_cases k <;> norm_num [ω]
  have hω_inj : Pairwise (fun i j : Fin 2 ↦ (ω i) ^ 2 ≠ (ω j) ^ 2) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [ω] <;> norm_num
  have hδ : ∀ k : Fin 2, δ k ≠ 0 := by
    intro k
    fin_cases k <;> norm_num [δ]
  have hX_symm : X.IsSymm := by
    ext a b
    rcases a with i | i <;> rcases b with j | j <;>
      fin_cases i <;> fin_cases j <;> norm_num [X, X11, X12, X22]
  have hLyap : (singleDamperMatrix ω δ 1)ᵀ * X + X * singleDamperMatrix ω δ 1 = -1 := by
    ext a b
    rcases a with i | i <;> rcases b with j | j <;>
      fin_cases i <;> fin_cases j <;>
      simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
        X, X11, X12, X22, ω, δ] <;>
      norm_num
  have ha : 0 < veselicCoeffA z δ 0 1 :=
    veselicCoeffA_pos (fun k ↦ by fin_cases k <;> norm_num [z])
      ⟨0, by norm_num, by norm_num, by norm_num [z]⟩ hδ
  have hb : 0 < veselicCoeffB ω z δ 0 1 :=
    veselicCoeffB_pos hω hω_inj (fun k ↦ by fin_cases k <;> norm_num [z])
      ⟨0, by norm_num, by norm_num, by norm_num [z]⟩ hδ
  refine ⟨ω, z, δ, 1, X, zero_lt_one, hω, hω_inj, hδ, hX_symm, hLyap, ha, hb, ?_⟩
  exact veselic_trace_formula one_ne_zero hω hω_inj hδ
    (fun k hk ↦ absurd ⟨Nat.zero_le _, Nat.lt_succ_iff.mp k.2⟩ hk) hX_symm hLyap

end Papers.arxiv_2606_17748

end
