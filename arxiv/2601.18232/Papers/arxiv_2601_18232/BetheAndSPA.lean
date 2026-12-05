module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junda Zhou, Pascal O. Vontobel,
   "Complex-Valued-Matrix Permanents: SPA-based Approximations and Double-Cover Analysis",
   arXiv:2601.18232 (v1), https://arxiv.org/abs/2601.18232. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2601_18232.Defs

import Mathlib.Analysis.Matrix.Order

/-!
# Bethe Free Energy and Sum-Product Algorithm for the DE-NFG (`arXiv:2601.18232v1`)

This module formalizes Appendix B (the DE-NFG belief polytope $\mathcal{B}$, projection-matrix
marginalization, the Bethe free energy $F_{\mathrm{B}}$, and the Bethe partition function
$Z_{\mathrm{B}}$) and Appendix C through the fixed-point belief proposition (SPA message update
rules, the determinant ratio identity, rank-$1$ edge updates, fixed-point beliefs, edge
consistency, and positive-semidefiniteness preservation) of Zhou and Vontobel
(`arXiv:2601.18232v1`), using only standard Lean axioms.
-/

namespace Papers.arxiv_2601_18232

public section

open scoped BigOperators Matrix ComplexConjugate ComplexOrder

private lemma matrix_fin2_ext {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext x y; fin_cases x <;> fin_cases y <;> assumption

/-! ### Appendix B: Belief Polytope and Projection-Matrix Marginalization -/

/-- A pseudo-belief $\boldsymbol{\beta} = ((\mathbf{b}^{\mathrm{L}}_i)_i,
(\mathbf{b}^{\mathrm{R}}_j)_j, (\mathbf{b}_{i,j})_{i,j})$ for the DE-NFG. -/
@[ext]
structure PseudoBelief (n : ℕ) where
  /-- Left check-node beliefs $\mathbf{b}^{\mathrm{L}}_i \in \mathbb{C}^{n \times n}$. -/
  bL : Fin n → Matrix (Fin n) (Fin n) ℂ
  /-- Right check-node beliefs $\mathbf{b}^{\mathrm{R}}_j \in \mathbb{C}^{n \times n}$. -/
  bR : Fin n → Matrix (Fin n) (Fin n) ℂ
  /-- Edge beliefs $\mathbf{b}_{i,j} \in \mathbb{C}^{2 \times 2}$. -/
  bE : Fin n → Fin n → Matrix (Fin 2) (Fin 2) ℂ

/-- Sum of all entries of a square matrix written as $\mathrm{tr}(\mathbf{1}_m M)$. -/
def entrySum {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) : ℂ :=
  (allOneMatrix m ℂ * M).trace

lemma entrySum_def {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) :
    entrySum M = (allOneMatrix m ℂ * M).trace := by rfl

lemma entrySum_eq_sum {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) :
    entrySum M = ∑ l : Fin m, ∑ k : Fin m, M l k := by
  rw [entrySum_def, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, allOneMatrix_apply, one_mul]
  exact Finset.sum_comm

@[simp]
lemma entrySum_smul {m : ℕ} (c : ℂ) (M : Matrix (Fin m) (Fin m) ℂ) :
    entrySum (c • M) = c * entrySum M := by
  simp only [entrySum_eq_sum, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]

lemma entrySum_nonneg_of_posSemidef {m : ℕ} {M : Matrix (Fin m) (Fin m) ℂ}
    (hM : M.PosSemidef) : 0 ≤ entrySum M := by
  have hdot : entrySum M =
      star (fun _ : Fin m => (1 : ℂ)) ⬝ᵥ (M *ᵥ (fun _ : Fin m => (1 : ℂ))) := by
    rw [entrySum_eq_sum]; simp [dotProduct, Matrix.mulVec]
  rw [hdot]
  exact hM.dotProduct_mulVec_nonneg (fun _ => 1)

lemma entrySum_re_pos_of_posSemidef {m : ℕ} {M : Matrix (Fin m) (Fin m) ℂ}
    (hM : M.PosSemidef) (hne : entrySum M ≠ 0) :
    0 < (entrySum M).re ∧ (entrySum M).im = 0 := by
  have hle := Complex.le_def.mp (entrySum_nonneg_of_posSemidef hM)
  refine ⟨lt_of_le_of_ne hle.1 fun h0 => hne (Complex.ext h0.symm hle.2.symm), hle.2.symm⟩

/-- Edge marginalization of an $n \times n$ belief matrix $M$ at coordinate `idx`. -/
def marginalMat {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (idx : Fin n) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  ![![∑ l ∈ Finset.univ.erase idx, ∑ k ∈ Finset.univ.erase idx, M l k,
      ∑ l ∈ Finset.univ.erase idx, M l idx],
    ![∑ k ∈ Finset.univ.erase idx, M idx k, M idx idx]]

@[simp]
lemma marginalMat_zero_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (idx : Fin n) :
    marginalMat M idx 0 0 =
      ∑ l ∈ Finset.univ.erase idx, ∑ k ∈ Finset.univ.erase idx, M l k := by rfl

@[simp]
lemma marginalMat_zero_one {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (idx : Fin n) :
    marginalMat M idx 0 1 = ∑ l ∈ Finset.univ.erase idx, M l idx := by rfl

@[simp]
lemma marginalMat_one_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (idx : Fin n) :
    marginalMat M idx 1 0 = ∑ k ∈ Finset.univ.erase idx, M idx k := by rfl

@[simp]
lemma marginalMat_one_one {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (idx : Fin n) :
    marginalMat M idx 1 1 = M idx idx := by rfl

@[simp]
lemma marginalMat_smul {n : ℕ} (c : ℂ) (M : Matrix (Fin n) (Fin n) ℂ) (idx : Fin n) :
    marginalMat (c • M) idx = c • marginalMat M idx := by
  refine matrix_fin2_ext ?_ ?_ ?_ ?_
  · simp only [marginalMat_zero_zero, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  · simp only [marginalMat_zero_one, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  · simp only [marginalMat_one_zero, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  · simp only [marginalMat_one_one, Matrix.smul_apply, smul_eq_mul]

lemma entrySum_marginalMat {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (idx : Fin n) :
    entrySum (marginalMat M idx) = entrySum M := by
  rw [entrySum_eq_sum, entrySum_eq_sum, Fin.sum_univ_two]
  simp only [Fin.sum_univ_two, marginalMat_zero_zero, marginalMat_zero_one,
    marginalMat_one_zero, marginalMat_one_one]
  have hsplit : ∀ f : Fin n → ℂ,
      (∑ k : Fin n, f k) = f idx + ∑ k ∈ Finset.univ.erase idx, f k := fun f =>
    (Finset.add_sum_erase Finset.univ f (Finset.mem_univ idx)).symm
  conv_rhs => rw [hsplit]
  rw [hsplit (M idx)]
  have hinner :
      (∑ l ∈ Finset.univ.erase idx, ∑ k : Fin n, M l k) =
      (∑ l ∈ Finset.univ.erase idx, M l idx) +
        ∑ l ∈ Finset.univ.erase idx, ∑ k ∈ Finset.univ.erase idx, M l k := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => hsplit (M l)
  rw [hinner]; ring

/-- The DE-NFG belief polytope $\mathcal{B}$ of normalized PSD pseudo-beliefs satisfying left
and right edge consistency. -/
def beliefPolytope (n : ℕ) : Set (PseudoBelief n) :=
  {β | (∀ i, entrySum (β.bL i) = 1 ∧ (β.bL i).PosSemidef) ∧
    (∀ j, entrySum (β.bR j) = 1 ∧ (β.bR j).PosSemidef) ∧
    (∀ i j, entrySum (β.bE i j) = 1 ∧ (β.bE i j).PosSemidef) ∧
    (∀ i j, β.bE i j = marginalMat (β.bL i) j) ∧
    (∀ i j, β.bE i j = marginalMat (β.bR j) i)}

lemma mem_beliefPolytope_iff {n : ℕ} (β : PseudoBelief n) :
    β ∈ beliefPolytope n ↔
      (∀ i, entrySum (β.bL i) = 1 ∧ (β.bL i).PosSemidef) ∧
      (∀ j, entrySum (β.bR j) = 1 ∧ (β.bR j).PosSemidef) ∧
      (∀ i j, entrySum (β.bE i j) = 1 ∧ (β.bE i j).PosSemidef) ∧
      (∀ i j, β.bE i j = marginalMat (β.bL i) j) ∧
      (∀ i j, β.bE i j = marginalMat (β.bR j) i) := by rfl

/-- Projection matrix $\mathbf{V}_{\mathrm{idx}} \in \mathbb{C}^{2 \times n}$ whose first row
is `1` except `0` at column `idx`, and whose second row is `0` except `1` at column `idx`. -/
def marginalProjMat {n : ℕ} (idx : Fin n) : Matrix (Fin 2) (Fin n) ℂ :=
  Matrix.of fun x k =>
    if x = 0 then (if k = idx then 0 else 1) else (if k = idx then 1 else 0)

@[simp]
lemma marginalProjMat_zero {n : ℕ} (idx k : Fin n) :
    marginalProjMat idx 0 k = if k = idx then 0 else 1 := by rfl

@[simp]
lemma marginalProjMat_one {n : ℕ} (idx k : Fin n) :
    marginalProjMat idx 1 k = if k = idx then 1 else 0 := by rfl

lemma marginalProjMat_conjTranspose_eq_transpose {n : ℕ} (idx : Fin n) :
    (marginalProjMat idx)ᴴ = (marginalProjMat idx)ᵀ := by
  ext k x; fin_cases x <;> by_cases hk : k = idx <;> simp [Matrix.conjTranspose_apply, hk]

/-- Matrix-product formula for marginalization:
$\mathbf{V}_{\mathrm{idx}} M \mathbf{V}_{\mathrm{idx}}^{\mathsf{T}} =
\mathrm{marginalMat}(M, \mathrm{idx})$. -/
theorem marginalProjMat_mul_mul_transpose {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℂ) (idx : Fin n) :
    marginalProjMat idx * M * (marginalProjMat idx)ᵀ = marginalMat M idx := by
  refine matrix_fin2_ext ?_ ?_ ?_ ?_
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, marginalProjMat_zero,
      marginalMat_zero_zero, Finset.sum_mul]
    rw [Finset.sum_comm, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ idx)]
    simp only [↓reduceIte, zero_mul, Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ idx)]
    simp only [Finset.ne_of_mem_erase hl, ↓reduceIte, one_mul, mul_zero, zero_add]
    exact Finset.sum_congr rfl fun k hk => by simp [Finset.ne_of_mem_erase hk]
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, marginalProjMat_zero,
      marginalProjMat_one, marginalMat_zero_one]
    rw [Finset.sum_eq_single idx (fun k _ h => by simp [h]) (fun h => absurd (Finset.mem_univ _) h)]
    simp only [↓reduceIte, mul_one]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ idx)]
    simp only [↓reduceIte, zero_mul, zero_add]
    exact Finset.sum_congr rfl fun l hl => by simp [Finset.ne_of_mem_erase hl]
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, marginalProjMat_one,
      marginalProjMat_zero, marginalMat_one_zero]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ idx)]
    simp only [↓reduceIte, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.ne_of_mem_erase hk, ↓reduceIte, mul_one]
    rw [Finset.sum_eq_single idx (fun l _ h => by simp [h]) (fun h => absurd (Finset.mem_univ _) h)]
    simp
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, marginalProjMat_one,
      marginalMat_one_one]
    rw [Finset.sum_eq_single idx (fun k _ h => by simp [h]) (fun h => absurd (Finset.mem_univ _) h)]
    simp only [↓reduceIte, mul_one]
    rw [Finset.sum_eq_single idx (fun l _ h => by simp [h]) (fun h => absurd (Finset.mem_univ _) h)]
    simp

/-- Projection-matrix reformulation of edge consistency in $\mathcal{B}$. -/
theorem edgeConsistency_iff_projMat {n : ℕ} (β : PseudoBelief n) :
    ((∀ i j, β.bE i j = marginalMat (β.bL i) j) ∧
      (∀ i j, β.bE i j = marginalMat (β.bR j) i)) ↔
    (∀ i j, marginalProjMat j * β.bL i * (marginalProjMat j)ᵀ = β.bE i j ∧
      marginalProjMat i * β.bR j * (marginalProjMat i)ᵀ = β.bE i j) := by
  simp only [marginalProjMat_mul_mul_transpose]
  exact ⟨fun ⟨hL, hR⟩ i j => ⟨(hL i j).symm, (hR i j).symm⟩,
    fun h => ⟨fun i j => (h i j).1.symm, fun i j => (h i j).2.symm⟩⟩

/-- Marginalization preserves positive semidefiniteness. -/
theorem marginalMat_posSemidef {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.PosSemidef) (idx : Fin n) : (marginalMat M idx).PosSemidef := by
  rw [← marginalProjMat_mul_mul_transpose, ← marginalProjMat_conjTranspose_eq_transpose]
  exact hM.mul_mul_conjTranspose_same (marginalProjMat idx)

/-- Non-vacuity of the belief polytope: for every $n \ge 1$, the uniform diagonal pseudo-belief
belongs to $\mathcal{B}$. -/
theorem beliefPolytope_nonempty {n : ℕ} (hn : 1 ≤ n) : (beliefPolytope n).Nonempty := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let d : Matrix (Fin n) (Fin n) ℂ := ((n : ℂ)⁻¹) • (1 : Matrix (Fin n) (Fin n) ℂ)
  have hsum : entrySum d = 1 := by
    rw [entrySum_smul, entrySum_eq_sum]
    have h1 : (∑ l : Fin n, ∑ k : Fin n, (1 : Matrix (Fin n) (Fin n) ℂ) l k) = (n : ℂ) := by
      simp [Matrix.one_apply]
    rw [h1, inv_mul_cancel₀ hn0]
  have hpsd : d.PosSemidef := by
    have hr : d = ((n : ℝ)⁻¹ : ℝ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      ext l k; simp [d, Complex.real_smul]
    rw [hr]; exact Matrix.PosSemidef.one.smul (by positivity)
  have hval : ∀ idx : Fin n,
      marginalMat d idx = ![![(((n - 1 : ℕ) : ℂ) * (n : ℂ)⁻¹), 0], ![0, (n : ℂ)⁻¹]] := by
    intro idx
    refine matrix_fin2_ext ?_ ?_ ?_ ?_
    · simp only [marginalMat_zero_zero, d, Matrix.smul_apply, smul_eq_mul,
        Matrix.one_apply, mul_ite, mul_one, mul_zero, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_fin_one]
      have hin : ∀ l ∈ Finset.univ.erase idx,
          (∑ k ∈ Finset.univ.erase idx, if l = k then (n : ℂ)⁻¹ else 0) = (n : ℂ)⁻¹ :=
        fun l hl => by
          rw [Finset.sum_eq_single l (fun k _ h => by simp [h.symm]) (fun h => absurd hl h)]
          simp
      rw [Finset.sum_congr rfl hin, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ idx), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    · simp only [marginalMat_zero_one, d, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact Finset.sum_eq_zero fun l hl => by simp [Finset.ne_of_mem_erase hl]
    · simp only [marginalMat_one_zero, d, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
        Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_fin_one]
      exact Finset.sum_eq_zero fun k hk => by simp [(Finset.ne_of_mem_erase hk).symm]
    · simp [d]
  refine ⟨⟨fun _ => d, fun _ => d, fun _ j => marginalMat d j⟩, ?_⟩
  rw [mem_beliefPolytope_iff]
  exact ⟨fun _ => ⟨hsum, hpsd⟩, fun _ => ⟨hsum, hpsd⟩,
    fun _ j => ⟨by rw [entrySum_marginalMat, hsum], marginalMat_posSemidef hpsd j⟩,
    fun _ _ => rfl, fun i j => by dsimp; rw [hval j, hval i]⟩

/-! ### Appendix B: Bethe Free Energy and Bethe Partition Function -/

/-- Principal complex logarithm with the convention $0 \ln 0 = 0$. -/
noncomputable def cLog (z : ℂ) : ℂ := if z = 0 then 0 else Complex.log z

lemma cLog_def (z : ℂ) : cLog z = if z = 0 then 0 else Complex.log z := by rfl

@[simp]
lemma cLog_zero : cLog 0 = 0 := by simp [cLog]

lemma cLog_of_ne_zero {z : ℂ} (hz : z ≠ 0) : cLog z = Complex.log z := by simp [cLog, hz]

lemma cLog_conj {z : ℂ} (hz : ¬(z.re < 0 ∧ z.im = 0)) : cLog (star z) = star (cLog z) := by
  by_cases h0 : z = 0
  · subst h0; simp
  · rw [cLog_of_ne_zero (star_ne_zero.mpr h0), cLog_of_ne_zero h0]
    exact Complex.log_conj z (mt Complex.arg_eq_pi_iff.mp hz)

/-- Edge energy $U_{\mathrm{B}, i, j}(\mathbf{b}_{i, j})$ for $\epsilon = 0$. -/
noncomputable def betheEdgeEnergy (θ : ℂ) (bE : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  -∑ x : Fin 2, ∑ x' : Fin 2, bE x x' * cLog (deEdgeWeightMat θ 0 x x')

lemma betheEdgeEnergy_def (θ : ℂ) (bE : Matrix (Fin 2) (Fin 2) ℂ) :
    betheEdgeEnergy θ bE =
      -∑ x : Fin 2, ∑ x' : Fin 2, bE x x' * cLog (deEdgeWeightMat θ 0 x x') := by rfl

/-- Complex Bethe average energy $U_{\mathrm{B}}(\boldsymbol{\beta})$. -/
noncomputable def betheAvgEnergy {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℂ)
    (β : PseudoBelief n) : ℂ :=
  ∑ i : Fin n, ∑ j : Fin n, betheEdgeEnergy (θ i j) (β.bE i j)

lemma betheAvgEnergy_def {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℂ) (β : PseudoBelief n) :
    betheAvgEnergy θ β = ∑ i : Fin n, ∑ j : Fin n, betheEdgeEnergy (θ i j) (β.bE i j) := by rfl

/-- Left check-node entropy $H_{\mathrm{B}, i}(\mathbf{b}^{\mathrm{L}}_i)$. -/
noncomputable def betheLeftEntropy {n : ℕ} (bL : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  -∑ l : Fin n, ∑ k : Fin n, bL l k * cLog (bL l k)

lemma betheLeftEntropy_def {n : ℕ} (bL : Matrix (Fin n) (Fin n) ℂ) :
    betheLeftEntropy bL = -∑ l : Fin n, ∑ k : Fin n, bL l k * cLog (bL l k) := by rfl

/-- Right check-node entropy $H_{\mathrm{B}, j}(\mathbf{b}^{\mathrm{R}}_j)$. -/
noncomputable def betheRightEntropy {n : ℕ} (bR : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  -∑ l : Fin n, ∑ k : Fin n, bR l k * cLog (bR l k)

lemma betheRightEntropy_def {n : ℕ} (bR : Matrix (Fin n) (Fin n) ℂ) :
    betheRightEntropy bR = -∑ l : Fin n, ∑ k : Fin n, bR l k * cLog (bR l k) := by rfl

/-- Edge entropy $H_{\mathrm{B}, i, j}(\mathbf{b}_{i, j})$. -/
noncomputable def betheEdgeEntropy (bE : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  -∑ x : Fin 2, ∑ x' : Fin 2, bE x x' * cLog (bE x x')

lemma betheEdgeEntropy_def (bE : Matrix (Fin 2) (Fin 2) ℂ) :
    betheEdgeEntropy bE = -∑ x : Fin 2, ∑ x' : Fin 2, bE x x' * cLog (bE x x') := by rfl

/-- Complex Bethe entropy $H_{\mathrm{B}}(\boldsymbol{\beta})$. -/
noncomputable def betheEntropy {n : ℕ} (β : PseudoBelief n) : ℂ :=
  (∑ i : Fin n, betheLeftEntropy (β.bL i)) + (∑ j : Fin n, betheRightEntropy (β.bR j)) -
    ∑ i : Fin n, ∑ j : Fin n, betheEdgeEntropy (β.bE i j)

lemma betheEntropy_def {n : ℕ} (β : PseudoBelief n) :
    betheEntropy β =
      (∑ i : Fin n, betheLeftEntropy (β.bL i)) + (∑ j : Fin n, betheRightEntropy (β.bR j)) -
        ∑ i : Fin n, ∑ j : Fin n, betheEdgeEntropy (β.bE i j) := by rfl

/-- Complex Bethe free energy expression $U_{\mathrm{B}}(\boldsymbol{\beta}) -
H_{\mathrm{B}}(\boldsymbol{\beta})$. -/
noncomputable def betheFreeEnergyComplex {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℂ)
    (β : PseudoBelief n) : ℂ :=
  betheAvgEnergy θ β - betheEntropy β

lemma betheFreeEnergyComplex_def {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℂ) (β : PseudoBelief n) :
    betheFreeEnergyComplex θ β = betheAvgEnergy θ β - betheEntropy β := by rfl

/-- Real-valued Bethe free energy $F_{\mathrm{B}}(\boldsymbol{\beta}) =
\mathrm{Re}(U_{\mathrm{B}}(\boldsymbol{\beta}) - H_{\mathrm{B}}(\boldsymbol{\beta}))$. -/
noncomputable def betheFreeEnergy {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℂ)
    (β : PseudoBelief n) : ℝ :=
  (betheFreeEnergyComplex θ β).re

lemma betheFreeEnergy_def {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℂ) (β : PseudoBelief n) :
    betheFreeEnergy θ β = (betheFreeEnergyComplex θ β).re := by rfl

private lemma sum_mul_cLog_im_eq_zero {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hcut : ∀ l k, ¬((B l k).re < 0 ∧ (B l k).im = 0)) :
    (∑ l : Fin m, ∑ k : Fin m, A l k * cLog (B l k)).im = 0 := by
  let S : ℂ := ∑ l : Fin m, ∑ k : Fin m, A l k * cLog (B l k)
  have hstar : star S = S := by
    simp only [S, star_sum, star_mul]
    calc ∑ l : Fin m, ∑ k : Fin m, star (cLog (B l k)) * star (A l k)
        = ∑ l : Fin m, ∑ k : Fin m, A k l * cLog (B k l) := by
          refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
          rw [← cLog_conj (hcut l k)]
          have hA' : star (A l k) = A k l := by
            simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA k) l
          have hB' : star (B l k) = B k l := by
            simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hB k) l
          rw [hA', hB', mul_comm]
      _ = ∑ k : Fin m, ∑ l : Fin m, A k l * cLog (B k l) := Finset.sum_comm
  have him : -S.im = S.im := by
    simpa [Complex.star_def, Complex.conj_im] using congrArg Complex.im hstar
  linarith

private lemma deEdgeWeightMat_isHermitian (θ : ℂ) (ε : ℝ) :
    (deEdgeWeightMat θ ε).IsHermitian := by
  refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;> simp [Matrix.conjTranspose_apply, mul_comm]

private lemma deEdgeWeightMat_zero_off_negReal {θ : ℂ} (hθ : ¬(θ.re < 0 ∧ θ.im = 0))
    (x y : Fin 2) :
    ¬((deEdgeWeightMat θ 0 x y).re < 0 ∧ (deEdgeWeightMat θ 0 x y).im = 0) := by
  have h00 : ¬((deEdgeWeightMat θ 0 0 0).re < 0 ∧ (deEdgeWeightMat θ 0 0 0).im = 0) := by simp
  have h01 : ¬((deEdgeWeightMat θ 0 0 1).re < 0 ∧ (deEdgeWeightMat θ 0 0 1).im = 0) := by
    simpa [Complex.star_def] using hθ
  have h10 : ¬((deEdgeWeightMat θ 0 1 0).re < 0 ∧ (deEdgeWeightMat θ 0 1 0).im = 0) := by
    simpa using hθ
  have h11 : ¬((deEdgeWeightMat θ 0 1 1).re < 0 ∧ (deEdgeWeightMat θ 0 1 1).im = 0) := by
    rw [deEdgeWeightMat_one_one_normSq]
    simp only [add_zero, Complex.ofReal_re, Complex.ofReal_im, and_true, not_lt]; positivity
  fin_cases x <;> fin_cases y <;> assumption

/-- Real-valuedness of $U_{\mathrm{B}}(\boldsymbol{\beta})$ off $\mathbb{R}_{< 0}$. -/
theorem betheAvgEnergy_im_eq_zero {n : ℕ} {θ : Matrix (Fin n) (Fin n) ℂ} {β : PseudoBelief n}
    (hE : ∀ i j, (β.bE i j).IsHermitian)
    (hθ : ∀ i j, ¬((θ i j).re < 0 ∧ (θ i j).im = 0)) :
    (betheAvgEnergy θ β).im = 0 := by
  rw [betheAvgEnergy_def, Complex.im_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Complex.im_sum]
  exact Finset.sum_eq_zero fun j _ => by
    rw [betheEdgeEnergy_def, Complex.neg_im,
      sum_mul_cLog_im_eq_zero (hE i j) (deEdgeWeightMat_isHermitian (θ i j) 0)
        (deEdgeWeightMat_zero_off_negReal (hθ i j)), neg_zero]

/-- Real-valuedness of $H_{\mathrm{B}}(\boldsymbol{\beta})$ off $\mathbb{R}_{< 0}$. -/
theorem betheEntropy_im_eq_zero {n : ℕ} {β : PseudoBelief n}
    (hL : ∀ i, (β.bL i).IsHermitian) (hR : ∀ j, (β.bR j).IsHermitian)
    (hE : ∀ i j, (β.bE i j).IsHermitian)
    (hLcut : ∀ i l k, ¬((β.bL i l k).re < 0 ∧ (β.bL i l k).im = 0))
    (hRcut : ∀ j l k, ¬((β.bR j l k).re < 0 ∧ (β.bR j l k).im = 0))
    (hEcut : ∀ i j x x', ¬((β.bE i j x x').re < 0 ∧ (β.bE i j x x').im = 0)) :
    (betheEntropy β).im = 0 := by
  rw [betheEntropy_def, Complex.sub_im, Complex.add_im, Complex.im_sum, Complex.im_sum,
    Complex.im_sum]
  have h1 : (∑ i : Fin n, (betheLeftEntropy (β.bL i)).im) = 0 :=
    Finset.sum_eq_zero fun i _ => by
      rw [betheLeftEntropy_def, Complex.neg_im,
        sum_mul_cLog_im_eq_zero (hL i) (hL i) (hLcut i), neg_zero]
  have h2 : (∑ j : Fin n, (betheRightEntropy (β.bR j)).im) = 0 :=
    Finset.sum_eq_zero fun j _ => by
      rw [betheRightEntropy_def, Complex.neg_im,
        sum_mul_cLog_im_eq_zero (hR j) (hR j) (hRcut j), neg_zero]
  have h3 : (∑ i : Fin n, (∑ j : Fin n, betheEdgeEntropy (β.bE i j)).im) = 0 :=
    Finset.sum_eq_zero fun i _ => by
      rw [Complex.im_sum]
      exact Finset.sum_eq_zero fun j _ => by
        rw [betheEdgeEntropy_def, Complex.neg_im,
          sum_mul_cLog_im_eq_zero (hE i j) (hE i j) (hEcut i j), neg_zero]
  rw [h1, h2, h3]; ring

/-- Real-valuedness of $U_{\mathrm{B}}(\boldsymbol{\beta}) - H_{\mathrm{B}}(\boldsymbol{\beta})$
for pseudo-beliefs in $\mathcal{B}$ whose entries and $\boldsymbol{\theta}$ avoid
$\mathbb{R}_{< 0}$. -/
theorem betheFreeEnergyComplex_im_eq_zero {n : ℕ} {θ : Matrix (Fin n) (Fin n) ℂ}
    {β : PseudoBelief n} (hβ : β ∈ beliefPolytope n)
    (hθ : ∀ i j, ¬((θ i j).re < 0 ∧ (θ i j).im = 0))
    (hLcut : ∀ i l k, ¬((β.bL i l k).re < 0 ∧ (β.bL i l k).im = 0))
    (hRcut : ∀ j l k, ¬((β.bR j l k).re < 0 ∧ (β.bR j l k).im = 0))
    (hEcut : ∀ i j x x', ¬((β.bE i j x x').re < 0 ∧ (β.bE i j x x').im = 0)) :
    (betheFreeEnergyComplex θ β).im = 0 := by
  rw [mem_beliefPolytope_iff] at hβ
  rw [betheFreeEnergyComplex_def, Complex.sub_im,
    betheAvgEnergy_im_eq_zero (fun i j => (hβ.2.2.1 i j).2.isHermitian) hθ,
    betheEntropy_im_eq_zero (fun i => (hβ.1 i).2.isHermitian)
      (fun j => (hβ.2.1 j).2.isHermitian) (fun i j => (hβ.2.2.1 i j).2.isHermitian)
      hLcut hRcut hEcut, sub_zero]

/-- Real affine perturbation $\boldsymbol{\beta} + t \boldsymbol{\delta}$ of a pseudo-belief. -/
def pseudoBeliefAddSmul {n : ℕ} (β : PseudoBelief n) (t : ℝ) (δ : PseudoBelief n) :
    PseudoBelief n where
  bL := fun i => β.bL i + (t : ℂ) • δ.bL i
  bR := fun j => β.bR j + (t : ℂ) • δ.bR j
  bE := fun i j => β.bE i j + (t : ℂ) • δ.bE i j

lemma pseudoBeliefAddSmul_bL {n : ℕ} (β : PseudoBelief n) (t : ℝ) (δ : PseudoBelief n)
    (i : Fin n) : (pseudoBeliefAddSmul β t δ).bL i = β.bL i + (t : ℂ) • δ.bL i := by rfl

lemma pseudoBeliefAddSmul_bR {n : ℕ} (β : PseudoBelief n) (t : ℝ) (δ : PseudoBelief n)
    (j : Fin n) : (pseudoBeliefAddSmul β t δ).bR j = β.bR j + (t : ℂ) • δ.bR j := by rfl

lemma pseudoBeliefAddSmul_bE {n : ℕ} (β : PseudoBelief n) (t : ℝ) (δ : PseudoBelief n)
    (i j : Fin n) : (pseudoBeliefAddSmul β t δ).bE i j = β.bE i j + (t : ℂ) • δ.bE i j := by rfl

/-- Tangent direction to the affine hull of $\mathcal{B}$: Hermitian zero-sum perturbations
satisfying linearized edge consistency. -/
def IsBetheTangent {n : ℕ} (δ : PseudoBelief n) : Prop :=
  (∀ i, entrySum (δ.bL i) = 0 ∧ (δ.bL i).IsHermitian) ∧
  (∀ j, entrySum (δ.bR j) = 0 ∧ (δ.bR j).IsHermitian) ∧
  (∀ i j, entrySum (δ.bE i j) = 0 ∧ (δ.bE i j).IsHermitian) ∧
  (∀ i j, δ.bE i j = marginalMat (δ.bL i) j) ∧
  (∀ i j, δ.bE i j = marginalMat (δ.bR j) i)

lemma isBetheTangent_def {n : ℕ} (δ : PseudoBelief n) :
    IsBetheTangent δ ↔
      (∀ i, entrySum (δ.bL i) = 0 ∧ (δ.bL i).IsHermitian) ∧
      (∀ j, entrySum (δ.bR j) = 0 ∧ (δ.bR j).IsHermitian) ∧
      (∀ i j, entrySum (δ.bE i j) = 0 ∧ (δ.bE i j).IsHermitian) ∧
      (∀ i j, δ.bE i j = marginalMat (δ.bL i) j) ∧
      (∀ i j, δ.bE i j = marginalMat (δ.bR j) i) := by rfl

/-- Stationarity of $F_{\mathrm{B}}$ at $\boldsymbol{\beta} \in \mathcal{B}$ along all
tangent directions to $\mathcal{B}$. -/
def IsBetheStationaryPoint {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℂ)
    (β : PseudoBelief n) : Prop :=
  β ∈ beliefPolytope n ∧
  ∀ δ : PseudoBelief n, IsBetheTangent δ →
    HasDerivAt (fun t : ℝ => betheFreeEnergy θ (pseudoBeliefAddSmul β t δ)) 0 0

lemma isBetheStationaryPoint_def {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℂ)
    (β : PseudoBelief n) :
    IsBetheStationaryPoint θ β ↔
      β ∈ beliefPolytope n ∧
      ∀ δ : PseudoBelief n, IsBetheTangent δ →
        HasDerivAt (fun t : ℝ => betheFreeEnergy θ (pseudoBeliefAddSmul β t δ)) 0 0 := by rfl

/-- Set of Bethe partition-function values $\exp(-F_{\mathrm{B}}(\boldsymbol{\beta}))$ at
stationary points $\boldsymbol{\beta} \in \mathcal{B}$. -/
def bethePartitionSumSet {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℂ) : Set ℝ :=
  {z | ∃ β, IsBetheStationaryPoint θ β ∧ z = Real.exp (-betheFreeEnergy θ β)}

/-- Bethe partition function $Z_{\mathrm{B}}(\mathsf{N}_{\mathrm{DE}}(\boldsymbol{\theta}))$. -/
noncomputable def bethePartitionSum {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  sSup (bethePartitionSumSet θ)

lemma bethePartitionSum_eq_of_unique {n : ℕ} {θ : Matrix (Fin n) (Fin n) ℂ}
    {β : PseudoBelief n} (hstat : IsBetheStationaryPoint θ β)
    (huniq : ∀ β', IsBetheStationaryPoint θ β' →
      betheFreeEnergy θ β' = betheFreeEnergy θ β) :
    bethePartitionSum θ = Real.exp (-betheFreeEnergy θ β) := by
  have hset : bethePartitionSumSet θ = {Real.exp (-betheFreeEnergy θ β)} := by
    ext z; simp only [bethePartitionSumSet, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨β', hβ', hz⟩ => hz.trans (by rw [huniq β' hβ']), fun hz => ⟨β, hstat, hz⟩⟩
  rw [bethePartitionSum, hset, csSup_singleton]

/-! ### Appendix C: SPA Message Updates and Determinant Lemma -/

/-- Entrywise (Hadamard) product $A \odot B$ of complex matrices. -/
def hadamardMul {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℂ) : Matrix (Fin m) (Fin n) ℂ :=
  Matrix.hadamard A B

lemma hadamardMul_eq_hadamard {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℂ) :
    hadamardMul A B = Matrix.hadamard A B := by rfl

@[simp]
lemma hadamardMul_apply {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℂ) (i : Fin m) (j : Fin n) :
    hadamardMul A B i j = A i j * B i j := by rfl

/-- Left-going and right-going $2 \times 2$ SPA messages on the DE-NFG. -/
@[ext]
structure SPAMessages (n : ℕ) where
  /-- Left-going messages $\overleftarrow{\mu}^{\mathrm{L}}_{i, j}$. -/
  muLeftL : Fin n → Fin n → Matrix (Fin 2) (Fin 2) ℂ
  /-- Right-going messages $\overrightarrow{\mu}^{\mathrm{L}}_{i, j}$. -/
  muRightL : Fin n → Fin n → Matrix (Fin 2) (Fin 2) ℂ
  /-- Left-going messages $\overleftarrow{\mu}^{\mathrm{R}}_{i, j}$. -/
  muLeftR : Fin n → Fin n → Matrix (Fin 2) (Fin 2) ℂ
  /-- Right-going messages $\overrightarrow{\mu}^{\mathrm{R}}_{i, j}$. -/
  muRightR : Fin n → Fin n → Matrix (Fin 2) (Fin 2) ℂ

/-- Sum-product message update at a left check node $\tilde{f}^{\mathrm{L}}_i$ along edge $j$
in un-divided polynomial form. -/
def spaLeftCheckUpdate {n : ℕ} (inMsgs : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (j : Fin n) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  ![![(∑ j' ∈ Finset.univ.erase j,
        inMsgs j' 1 1 * ∏ j'' ∈ (Finset.univ.erase j).erase j', inMsgs j'' 0 0) +
      ∑ j₁ ∈ Finset.univ.erase j, ∑ j₂ ∈ (Finset.univ.erase j).erase j₁,
        inMsgs j₁ 1 0 * inMsgs j₂ 0 1 *
          ∏ j'' ∈ ((Finset.univ.erase j).erase j₁).erase j₂, inMsgs j'' 0 0,
      ∑ j' ∈ Finset.univ.erase j,
        inMsgs j' 1 0 * ∏ j'' ∈ (Finset.univ.erase j).erase j', inMsgs j'' 0 0],
    ![∑ j' ∈ Finset.univ.erase j,
        inMsgs j' 0 1 * ∏ j'' ∈ (Finset.univ.erase j).erase j', inMsgs j'' 0 0,
      ∏ j' ∈ Finset.univ.erase j, inMsgs j' 0 0]]

@[simp]
lemma spaLeftCheckUpdate_one_one {n : ℕ} (inMsgs : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (j : Fin n) :
    spaLeftCheckUpdate inMsgs j 1 1 = ∏ j' ∈ Finset.univ.erase j, inMsgs j' 0 0 := by rfl

@[simp]
lemma spaLeftCheckUpdate_zero_one {n : ℕ} (inMsgs : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (j : Fin n) :
    spaLeftCheckUpdate inMsgs j 0 1 =
      ∑ j' ∈ Finset.univ.erase j,
        inMsgs j' 1 0 * ∏ j'' ∈ (Finset.univ.erase j).erase j', inMsgs j'' 0 0 := by rfl

@[simp]
lemma spaLeftCheckUpdate_one_zero {n : ℕ} (inMsgs : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (j : Fin n) :
    spaLeftCheckUpdate inMsgs j 1 0 =
      ∑ j' ∈ Finset.univ.erase j,
        inMsgs j' 0 1 * ∏ j'' ∈ (Finset.univ.erase j).erase j', inMsgs j'' 0 0 := by rfl

@[simp]
lemma spaLeftCheckUpdate_zero_zero {n : ℕ}
    (inMsgs : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (j : Fin n) :
    spaLeftCheckUpdate inMsgs j 0 0 =
      (∑ j' ∈ Finset.univ.erase j,
        inMsgs j' 1 1 * ∏ j'' ∈ (Finset.univ.erase j).erase j', inMsgs j'' 0 0) +
      ∑ j₁ ∈ Finset.univ.erase j, ∑ j₂ ∈ (Finset.univ.erase j).erase j₁,
        inMsgs j₁ 1 0 * inMsgs j₂ 0 1 *
          ∏ j'' ∈ ((Finset.univ.erase j).erase j₁).erase j₂, inMsgs j'' 0 0 := by rfl

/-- Sum-product message update at a right check node $\tilde{f}^{\mathrm{R}}_j$ along edge $i$. -/
def spaRightCheckUpdate {n : ℕ} (inMsgs : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (i : Fin n) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  spaLeftCheckUpdate inMsgs i

lemma spaRightCheckUpdate_def {n : ℕ} (inMsgs : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (i : Fin n) :
    spaRightCheckUpdate inMsgs i = spaLeftCheckUpdate inMsgs i := by rfl

/-- Left-going edge-node SPA update $\mathbf{W}(\theta, \epsilon) \odot M$. -/
def spaEdgeUpdateLeft (θ : ℂ) (ε : ℝ) (msg : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  hadamardMul (deEdgeWeightMat θ ε) msg

lemma spaEdgeUpdateLeft_def (θ : ℂ) (ε : ℝ) (msg : Matrix (Fin 2) (Fin 2) ℂ) :
    spaEdgeUpdateLeft θ ε msg = hadamardMul (deEdgeWeightMat θ ε) msg := by rfl

/-- Right-going edge-node SPA update $\mathbf{W}(\theta, \epsilon) \odot M$. -/
def spaEdgeUpdateRight (θ : ℂ) (ε : ℝ) (msg : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  hadamardMul (deEdgeWeightMat θ ε) msg

lemma spaEdgeUpdateRight_def (θ : ℂ) (ε : ℝ) (msg : Matrix (Fin 2) (Fin 2) ℂ) :
    spaEdgeUpdateRight θ ε msg = hadamardMul (deEdgeWeightMat θ ε) msg := by rfl

/-- SPA fixed-point predicate up to nonzero scalar proportionality constants. -/
def IsSPAFixedPoint {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℂ) (ε : Matrix (Fin n) (Fin n) ℝ)
    (m : SPAMessages n) : Prop :=
  ∃ cRL cLR cLL cRR : Fin n → Fin n → ℂ,
    (∀ i j, cRL i j ≠ 0 ∧ cLR i j ≠ 0 ∧ cLL i j ≠ 0 ∧ cRR i j ≠ 0) ∧
    (∀ i j, m.muRightL i j = cRL i j • spaLeftCheckUpdate (m.muLeftL i) j) ∧
    (∀ i j, m.muLeftR i j = cLR i j • spaRightCheckUpdate (fun i' => m.muRightR i' j) i) ∧
    (∀ i j, m.muLeftL i j = cLL i j • spaEdgeUpdateLeft (θ i j) (ε i j) (m.muLeftR i j)) ∧
    (∀ i j, m.muRightR i j = cRR i j • spaEdgeUpdateRight (θ i j) (ε i j) (m.muRightL i j))

lemma isSPAFixedPoint_def {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℂ) (ε : Matrix (Fin n) (Fin n) ℝ)
    (m : SPAMessages n) :
    IsSPAFixedPoint θ ε m ↔
      ∃ cRL cLR cLL cRR : Fin n → Fin n → ℂ,
        (∀ i j, cRL i j ≠ 0 ∧ cLR i j ≠ 0 ∧ cLL i j ≠ 0 ∧ cRR i j ≠ 0) ∧
        (∀ i j, m.muRightL i j = cRL i j • spaLeftCheckUpdate (m.muLeftL i) j) ∧
        (∀ i j, m.muLeftR i j = cLR i j • spaRightCheckUpdate (fun i' => m.muRightR i' j) i) ∧
        (∀ i j, m.muLeftL i j = cLL i j • spaEdgeUpdateLeft (θ i j) (ε i j) (m.muLeftR i j)) ∧
        (∀ i j, m.muRightR i j =
          cRR i j • spaEdgeUpdateRight (θ i j) (ε i j) (m.muRightL i j)) := by rfl

private lemma prod_erase_div_prod {α : Type*} [DecidableEq α] {s : Finset α}
    (f : α → ℂ) (hf : ∀ x ∈ s, f x ≠ 0) {a : α} (ha : a ∈ s) :
    (∏ x ∈ s.erase a, f x) / (∏ x ∈ s, f x) = (f a)⁻¹ := by
  have h1 : ∏ x ∈ s, f x = f a * ∏ x ∈ s.erase a, f x := (Finset.mul_prod_erase s f ha).symm
  have hne_a : f a ≠ 0 := hf a ha
  have hne_e : (∏ x ∈ s.erase a, f x) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun x hx => hf x (Finset.mem_of_mem_erase hx)
  rw [h1]; field_simp

private lemma prod_erase_erase_div_prod {α : Type*} [DecidableEq α] {s : Finset α}
    (f : α → ℂ) (hf : ∀ x ∈ s, f x ≠ 0) {a b : α} (ha : a ∈ s) (hb : b ∈ s.erase a) :
    (∏ x ∈ (s.erase a).erase b, f x) / (∏ x ∈ s, f x) = (f a * f b)⁻¹ := by
  have h1 : ∏ x ∈ s, f x = f a * ∏ x ∈ s.erase a, f x := (Finset.mul_prod_erase s f ha).symm
  have h2 : ∏ x ∈ s.erase a, f x = f b * ∏ x ∈ (s.erase a).erase b, f x :=
    (Finset.mul_prod_erase (s.erase a) f hb).symm
  have hne_a : f a ≠ 0 := hf a ha
  have hne_b : f b ≠ 0 := hf b (Finset.mem_of_mem_erase hb)
  have hne_e : (∏ x ∈ (s.erase a).erase b, f x) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun x hx =>
      hf x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
  rw [h1, h2]; field_simp

/-- Ratio equations for the check-node SPA update when incoming `(0, 0)` entries are nonzero. -/
theorem spaLeftCheckUpdate_ratio_zero_one {n : ℕ}
    (inMsgs : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (j : Fin n)
    (h0 : ∀ j' ∈ Finset.univ.erase j, inMsgs j' 0 0 ≠ 0) :
    spaLeftCheckUpdate inMsgs j 0 1 / spaLeftCheckUpdate inMsgs j 1 1 =
      ∑ j' ∈ Finset.univ.erase j, inMsgs j' 1 0 / inMsgs j' 0 0 := by
  simp only [spaLeftCheckUpdate_zero_one, spaLeftCheckUpdate_one_one, Finset.sum_div]
  refine Finset.sum_congr rfl fun j' hj' => ?_
  rw [mul_div_assoc, prod_erase_div_prod (fun k => inMsgs k 0 0) h0 hj', div_eq_mul_inv]

theorem spaLeftCheckUpdate_ratio_one_zero {n : ℕ}
    (inMsgs : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (j : Fin n)
    (h0 : ∀ j' ∈ Finset.univ.erase j, inMsgs j' 0 0 ≠ 0) :
    spaLeftCheckUpdate inMsgs j 1 0 / spaLeftCheckUpdate inMsgs j 1 1 =
      ∑ j' ∈ Finset.univ.erase j, inMsgs j' 0 1 / inMsgs j' 0 0 := by
  simp only [spaLeftCheckUpdate_one_zero, spaLeftCheckUpdate_one_one, Finset.sum_div]
  refine Finset.sum_congr rfl fun j' hj' => ?_
  rw [mul_div_assoc, prod_erase_div_prod (fun k => inMsgs k 0 0) h0 hj', div_eq_mul_inv]

theorem spaLeftCheckUpdate_ratio_zero_zero {n : ℕ}
    (inMsgs : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (j : Fin n)
    (h0 : ∀ j' ∈ Finset.univ.erase j, inMsgs j' 0 0 ≠ 0) :
    spaLeftCheckUpdate inMsgs j 0 0 / spaLeftCheckUpdate inMsgs j 1 1 =
      (∑ j' ∈ Finset.univ.erase j, inMsgs j' 1 1 / inMsgs j' 0 0) +
      ∑ j₁ ∈ Finset.univ.erase j, ∑ j₂ ∈ (Finset.univ.erase j).erase j₁,
        (inMsgs j₁ 1 0 / inMsgs j₁ 0 0) * (inMsgs j₂ 0 1 / inMsgs j₂ 0 0) := by
  simp only [spaLeftCheckUpdate_zero_zero, spaLeftCheckUpdate_one_one, add_div, Finset.sum_div]
  congr 1
  · refine Finset.sum_congr rfl fun j' hj' => ?_
    rw [mul_div_assoc, prod_erase_div_prod (fun k => inMsgs k 0 0) h0 hj', div_eq_mul_inv]
  · refine Finset.sum_congr rfl fun j₁ hj₁ => Finset.sum_congr rfl fun j₂ hj₂ => ?_
    rw [mul_div_assoc, prod_erase_erase_div_prod (fun k => inMsgs k 0 0) h0 hj₁ hj₂]
    have h1 := h0 j₁ hj₁; have h2 := h0 j₂ (Finset.mem_of_mem_erase hj₂); field_simp

/-- Determinant ratio identity at a check node:
$\det(\mathrm{out}) / \mathrm{out}(1,1)^2 = \sum_{j' \neq j} \det(\mu_{j'}) / \mu_{j'}(0,0)^2$. -/
theorem spaLeftCheckUpdate_det_ratio {n : ℕ}
    (inMsgs : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (j : Fin n)
    (h0 : ∀ j' ∈ Finset.univ.erase j, inMsgs j' 0 0 ≠ 0) :
    (spaLeftCheckUpdate inMsgs j).det / (spaLeftCheckUpdate inMsgs j 1 1) ^ 2 =
      ∑ j' ∈ Finset.univ.erase j, (inMsgs j').det / (inMsgs j' 0 0) ^ 2 := by
  have hout11 : spaLeftCheckUpdate inMsgs j 1 1 ≠ 0 := by
    rw [spaLeftCheckUpdate_one_one]; exact Finset.prod_ne_zero_iff.mpr h0
  have hdet :
      (spaLeftCheckUpdate inMsgs j).det / (spaLeftCheckUpdate inMsgs j 1 1) ^ 2 =
        spaLeftCheckUpdate inMsgs j 0 0 / spaLeftCheckUpdate inMsgs j 1 1 -
          (spaLeftCheckUpdate inMsgs j 0 1 / spaLeftCheckUpdate inMsgs j 1 1) *
            (spaLeftCheckUpdate inMsgs j 1 0 / spaLeftCheckUpdate inMsgs j 1 1) := by
    rw [Matrix.det_fin_two]; field_simp
  rw [hdet, spaLeftCheckUpdate_ratio_zero_zero inMsgs j h0,
    spaLeftCheckUpdate_ratio_zero_one inMsgs j h0, spaLeftCheckUpdate_ratio_one_zero inMsgs j h0]
  set S : Finset (Fin n) := Finset.univ.erase j
  set a : Fin n → ℂ := fun k => inMsgs k 1 0 / inMsgs k 0 0
  set b : Fin n → ℂ := fun k => inMsgs k 0 1 / inMsgs k 0 0
  have hmul :
      (∑ j₁ ∈ S, a j₁) * (∑ j₂ ∈ S, b j₂) =
        (∑ j' ∈ S, a j' * b j') + ∑ j₁ ∈ S, ∑ j₂ ∈ S.erase j₁, a j₁ * b j₂ := by
    rw [Finset.sum_mul_sum, Finset.sum_congr rfl fun j₁ hj₁ =>
      (Finset.add_sum_erase S (fun j₂ => a j₁ * b j₂) hj₁).symm, Finset.sum_add_distrib]
  rw [hmul]
  have hcancel :
      (∑ j' ∈ S, inMsgs j' 1 1 / inMsgs j' 0 0) +
        (∑ j₁ ∈ S, ∑ j₂ ∈ S.erase j₁, a j₁ * b j₂) -
        ((∑ j' ∈ S, a j' * b j') + ∑ j₁ ∈ S, ∑ j₂ ∈ S.erase j₁, a j₁ * b j₂) =
      ∑ j' ∈ S, (inMsgs j' 1 1 / inMsgs j' 0 0 - a j' * b j') := by
    rw [Finset.sum_sub_distrib]; ring
  rw [hcancel]
  refine Finset.sum_congr rfl fun j' hj' => ?_
  have hne := h0 j' hj'; simp only [a, b, Matrix.det_fin_two]; field_simp

lemma hadamardMul_rankOne_zero_zero (θ : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    hadamardMul (deEdgeWeightMat θ 0) M 0 0 = M 0 0 := by simp [hadamardMul_apply]

lemma hadamardMul_rankOne_zero_one (θ : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    hadamardMul (deEdgeWeightMat θ 0) M 0 1 = star θ * M 0 1 := by simp [hadamardMul_apply]

lemma hadamardMul_rankOne_one_zero (θ : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    hadamardMul (deEdgeWeightMat θ 0) M 1 0 = θ * M 1 0 := by simp [hadamardMul_apply]

/-- Rank-$1$ edge-update determinant identity:
$\det(\mathbf{W}(\theta, 0) \odot M) = \theta \overline{\theta} \det(M)$. -/
theorem hadamardMul_rankOne_det (θ : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (hadamardMul (deEdgeWeightMat θ 0) M).det = (θ * star θ) * M.det := by
  simp only [Matrix.det_fin_two, hadamardMul_apply, deEdgeWeightMat_zero_zero,
    deEdgeWeightMat_zero_one, deEdgeWeightMat_one_zero, deEdgeWeightMat_one_one,
    Complex.ofReal_zero, add_zero]
  ring

/-- Norm-squared form of the rank-$1$ edge-update determinant identity. -/
theorem hadamardMul_rankOne_det_normSq (θ : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (hadamardMul (deEdgeWeightMat θ 0) M).det = ((‖θ‖ ^ 2 : ℝ) : ℂ) * M.det := by
  rw [hadamardMul_rankOne_det, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

/-! ### Appendix C: Fixed-Point Beliefs, Edge Consistency, and PSD Preservation -/

/-- Unnormalized left check-node SPA belief matrix. -/
def spaUnnormLeftBelief {n : ℕ} (m : SPAMessages n) (i : Fin n) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun l k =>
    ∏ j : Fin n, m.muLeftL i j (if j = l then 1 else 0) (if j = k then 1 else 0)

@[simp]
lemma spaUnnormLeftBelief_apply {n : ℕ} (m : SPAMessages n) (i l k : Fin n) :
    spaUnnormLeftBelief m i l k =
      ∏ j : Fin n, m.muLeftL i j (if j = l then 1 else 0) (if j = k then 1 else 0) := by rfl

/-- Unnormalized right check-node SPA belief matrix. -/
def spaUnnormRightBelief {n : ℕ} (m : SPAMessages n) (j : Fin n) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun l k =>
    ∏ i : Fin n, m.muRightR i j (if i = l then 1 else 0) (if i = k then 1 else 0)

@[simp]
lemma spaUnnormRightBelief_apply {n : ℕ} (m : SPAMessages n) (j l k : Fin n) :
    spaUnnormRightBelief m j l k =
      ∏ i : Fin n, m.muRightR i j (if i = l then 1 else 0) (if i = k then 1 else 0) := by rfl

/-- Unnormalized edge SPA belief matrix
$\mathbf{W}_{i,j} \odot \overrightarrow{\mu}^{\mathrm{L}}_{i,j} \odot
\overleftarrow{\mu}^{\mathrm{R}}_{i,j}$. -/
def spaUnnormEdgeBelief {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℂ) (ε : Matrix (Fin n) (Fin n) ℝ)
    (m : SPAMessages n) (i j : Fin n) : Matrix (Fin 2) (Fin 2) ℂ :=
  hadamardMul (hadamardMul (deEdgeWeightMat (θ i j) (ε i j)) (m.muRightL i j)) (m.muLeftR i j)

lemma spaUnnormEdgeBelief_def {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℂ)
    (ε : Matrix (Fin n) (Fin n) ℝ) (m : SPAMessages n) (i j : Fin n) :
    spaUnnormEdgeBelief θ ε m i j =
      hadamardMul (hadamardMul (deEdgeWeightMat (θ i j) (ε i j)) (m.muRightL i j))
        (m.muLeftR i j) := by rfl

/-- Normalized left check-node SPA belief $\mathbf{b}^{\mathrm{L}}_i$. -/
noncomputable def spaLeftBelief {n : ℕ} (m : SPAMessages n) (i : Fin n) :
    Matrix (Fin n) (Fin n) ℂ :=
  (entrySum (spaUnnormLeftBelief m i))⁻¹ • spaUnnormLeftBelief m i

lemma spaLeftBelief_def {n : ℕ} (m : SPAMessages n) (i : Fin n) :
    spaLeftBelief m i = (entrySum (spaUnnormLeftBelief m i))⁻¹ • spaUnnormLeftBelief m i := by rfl

/-- Normalized right check-node SPA belief $\mathbf{b}^{\mathrm{R}}_j$. -/
noncomputable def spaRightBelief {n : ℕ} (m : SPAMessages n) (j : Fin n) :
    Matrix (Fin n) (Fin n) ℂ :=
  (entrySum (spaUnnormRightBelief m j))⁻¹ • spaUnnormRightBelief m j

lemma spaRightBelief_def {n : ℕ} (m : SPAMessages n) (j : Fin n) :
    spaRightBelief m j = (entrySum (spaUnnormRightBelief m j))⁻¹ • spaUnnormRightBelief m j := by
  rfl

/-- Normalized edge SPA belief $\mathbf{b}_{i, j}$. -/
noncomputable def spaEdgeBelief {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℂ)
    (ε : Matrix (Fin n) (Fin n) ℝ) (m : SPAMessages n) (i j : Fin n) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (entrySum (spaUnnormEdgeBelief θ ε m i j))⁻¹ • spaUnnormEdgeBelief θ ε m i j

lemma spaEdgeBelief_def {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℂ)
    (ε : Matrix (Fin n) (Fin n) ℝ) (m : SPAMessages n) (i j : Fin n) :
    spaEdgeBelief θ ε m i j =
      (entrySum (spaUnnormEdgeBelief θ ε m i j))⁻¹ • spaUnnormEdgeBelief θ ε m i j := by rfl

/-- Normalized SPA pseudo-belief $\boldsymbol{\beta}_{\mathrm{F}}$ built from messages `m`. -/
noncomputable def spaFixedPointBelief {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℂ)
    (ε : Matrix (Fin n) (Fin n) ℝ) (m : SPAMessages n) : PseudoBelief n where
  bL := spaLeftBelief m
  bR := spaRightBelief m
  bE := spaEdgeBelief θ ε m

lemma spaFixedPointBelief_bL {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℂ)
    (ε : Matrix (Fin n) (Fin n) ℝ) (m : SPAMessages n) (i : Fin n) :
    (spaFixedPointBelief θ ε m).bL i = spaLeftBelief m i := by rfl

lemma spaFixedPointBelief_bR {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℂ)
    (ε : Matrix (Fin n) (Fin n) ℝ) (m : SPAMessages n) (j : Fin n) :
    (spaFixedPointBelief θ ε m).bR j = spaRightBelief m j := by rfl

lemma spaFixedPointBelief_bE {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℂ)
    (ε : Matrix (Fin n) (Fin n) ℝ) (m : SPAMessages n) (i j : Fin n) :
    (spaFixedPointBelief θ ε m).bE i j = spaEdgeBelief θ ε m i j := by rfl

private def liftEdgeMsg {n : ℕ} (idx : Fin n) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun l k => A (if idx = l then 1 else 0) (if idx = k then 1 else 0)

private lemma liftEdgeMsg_eq_transpose_mul_mul {n : ℕ} (idx : Fin n)
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    liftEdgeMsg idx A = (marginalProjMat idx)ᵀ * A * marginalProjMat idx := by
  ext l k
  simp only [liftEdgeMsg, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_two, marginalProjMat_zero, marginalProjMat_one]
  by_cases hl : l = idx <;> by_cases hk : k = idx
  · subst hl; subst hk; simp
  · subst hl; simp [hk, Ne.symm hk]
  · subst hk; simp [hl, Ne.symm hl]
  · simp [hl, hk, Ne.symm hl, Ne.symm hk]

private lemma liftEdgeMsg_posSemidef {n : ℕ} (idx : Fin n) {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A.PosSemidef) : (liftEdgeMsg idx A).PosSemidef := by
  rw [liftEdgeMsg_eq_transpose_mul_mul, ← marginalProjMat_conjTranspose_eq_transpose]
  exact hA.conjTranspose_mul_mul_same (marginalProjMat idx)

private def finsetHadamardProd {n : ℕ} (s : Finset (Fin n))
    (F : Fin n → Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun l k => ∏ j ∈ s, F j l k

private lemma allOneMatrix_posSemidef (n : ℕ) : (allOneMatrix n ℂ).PosSemidef := by
  let B : Matrix (Fin n) (Fin 1) ℂ := Matrix.of fun _ _ => 1
  have h : allOneMatrix n ℂ = B * (1 : Matrix (Fin 1) (Fin 1) ℂ) * Bᴴ := by
    ext l k; simp [B, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [h]
  exact Matrix.PosSemidef.one.mul_mul_conjTranspose_same B

private lemma finsetHadamardProd_posSemidef {n : ℕ} (s : Finset (Fin n))
    {F : Fin n → Matrix (Fin n) (Fin n) ℂ} (hF : ∀ j ∈ s, (F j).PosSemidef) :
    (finsetHadamardProd s F).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hemp : finsetHadamardProd ∅ F = allOneMatrix n ℂ := by ext l k; simp [finsetHadamardProd]
    rw [hemp]; exact allOneMatrix_posSemidef n
  | insert a s ha ih =>
    have hins : finsetHadamardProd (insert a s) F =
        Matrix.hadamard (F a) (finsetHadamardProd s F) := by
      ext l k; simp [finsetHadamardProd, Matrix.hadamard_apply, Finset.prod_insert ha]
    rw [hins]
    exact (hF a (Finset.mem_insert_self a s)).hadamard
      (ih fun j hj => hF j (Finset.mem_insert_of_mem hj))

private lemma spaLeftCheckUpdate_eq_marginalMat_prod {n : ℕ}
    (inMsgs : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (j : Fin n) :
    spaLeftCheckUpdate inMsgs j =
      marginalMat
        (finsetHadamardProd (Finset.univ.erase j) fun j' => liftEdgeMsg j' (inMsgs j')) j := by
  set S : Finset (Fin n) := Finset.univ.erase j
  set K : Matrix (Fin n) (Fin n) ℂ :=
    finsetHadamardProd S fun j' => liftEdgeMsg j' (inMsgs j')
  refine matrix_fin2_ext ?_ ?_ ?_ ?_
  · simp only [spaLeftCheckUpdate_zero_zero, marginalMat_zero_zero]
    rw [Finset.sum_congr rfl fun l hl => (Finset.add_sum_erase S (fun k => K l k) hl).symm,
      Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun l hl => ?_
      simp only [K, finsetHadamardProd, liftEdgeMsg, Matrix.of_apply]
      rw [← Finset.mul_prod_erase S _ hl]; simp only [↓reduceIte]
      exact congrArg _ (Finset.prod_congr rfl fun j'' hj'' => by simp [Finset.ne_of_mem_erase hj''])
    · refine Finset.sum_congr rfl fun l hl => Finset.sum_congr rfl fun k hk => ?_
      have hkl : k ≠ l := Finset.ne_of_mem_erase hk
      simp only [K, finsetHadamardProd, liftEdgeMsg, Matrix.of_apply]
      rw [← Finset.mul_prod_erase S _ hl, ← Finset.mul_prod_erase (S.erase l) _ hk]
      simp only [↓reduceIte, hkl, hkl.symm, mul_assoc]
      exact congrArg _ (congrArg _ (Finset.prod_congr rfl fun j'' hj'' => by
        simp [Finset.ne_of_mem_erase hj'', Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj'')]))
  · simp only [spaLeftCheckUpdate_zero_one, marginalMat_zero_one]
    refine Finset.sum_congr rfl fun l hl => ?_
    simp only [K, finsetHadamardProd, liftEdgeMsg, Matrix.of_apply]
    rw [← Finset.mul_prod_erase S _ hl]; simp only [↓reduceIte, Finset.ne_of_mem_erase hl]
    exact congrArg _ (Finset.prod_congr rfl fun j'' hj'' => by
      simp [Finset.ne_of_mem_erase hj'', Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj'')])
  · simp only [spaLeftCheckUpdate_one_zero, marginalMat_one_zero]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [K, finsetHadamardProd, liftEdgeMsg, Matrix.of_apply]
    rw [← Finset.mul_prod_erase S _ hk]; simp only [↓reduceIte, Finset.ne_of_mem_erase hk]
    exact congrArg _ (Finset.prod_congr rfl fun j'' hj'' => by
      simp [Finset.ne_of_mem_erase hj'', Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj'')])
  · simp only [spaLeftCheckUpdate_one_one, marginalMat_one_one, K, finsetHadamardProd,
      liftEdgeMsg, Matrix.of_apply]
    exact Finset.prod_congr rfl fun j' hj' => by simp [Finset.ne_of_mem_erase hj']

private lemma marginalMat_prod_lift {n : ℕ}
    (inMsgs : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (j : Fin n) :
    marginalMat (finsetHadamardProd Finset.univ fun j' => liftEdgeMsg j' (inMsgs j')) j =
      hadamardMul (inMsgs j) (spaLeftCheckUpdate inMsgs j) := by
  rw [spaLeftCheckUpdate_eq_marginalMat_prod]
  set K : Matrix (Fin n) (Fin n) ℂ :=
    finsetHadamardProd (Finset.univ.erase j) fun j' => liftEdgeMsg j' (inMsgs j')
  have hpeel : ∀ l k : Fin n,
      finsetHadamardProd Finset.univ (fun j' => liftEdgeMsg j' (inMsgs j')) l k =
        inMsgs j (if j = l then 1 else 0) (if j = k then 1 else 0) * K l k := fun l k =>
    (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)).symm
  refine matrix_fin2_ext ?_ ?_ ?_ ?_
  · simp only [marginalMat_zero_zero, hadamardMul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl => Finset.sum_congr rfl fun k hk => ?_
    simp [hpeel l k, (Finset.ne_of_mem_erase hl).symm, (Finset.ne_of_mem_erase hk).symm]
  · simp only [marginalMat_zero_one, hadamardMul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l hl => by simp [hpeel l j, (Finset.ne_of_mem_erase hl).symm]
  · simp only [marginalMat_one_zero, hadamardMul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k hk => by simp [hpeel j k, (Finset.ne_of_mem_erase hk).symm]
  · simp [hpeel j j]

private lemma spaUnnormLeftBelief_eq_prod {n : ℕ} (m : SPAMessages n) (i : Fin n) :
    spaUnnormLeftBelief m i =
      finsetHadamardProd Finset.univ fun j' => liftEdgeMsg j' (m.muLeftL i j') := by ext l k; rfl

private lemma spaUnnormRightBelief_eq_prod {n : ℕ} (m : SPAMessages n) (j : Fin n) :
    spaUnnormRightBelief m j =
      finsetHadamardProd Finset.univ fun i' => liftEdgeMsg i' (m.muRightR i' j) := by ext l k; rfl

private lemma normalized_marginal_eq_of_prop {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    {E : Matrix (Fin 2) (Fin 2) ℂ} {idx : Fin n} {c : ℂ} (hc : c ≠ 0) (hE : entrySum E ≠ 0)
    (hprop : marginalMat M idx = c • E) :
    (entrySum E)⁻¹ • E = marginalMat ((entrySum M)⁻¹ • M) idx := by
  have hsum : entrySum M = c * entrySum E := by rw [← entrySum_marginalMat M idx, hprop]; simp
  rw [marginalMat_smul, hprop, hsum, smul_smul]; congr 1; field_simp

/-- Edge consistency of SPA fixed-point beliefs (Appendix C Proposition, Part 1). -/
theorem spaFixedPointBelief_edgeConsistency {n : ℕ}
    {θ : Matrix (Fin n) (Fin n) ℂ} {ε : Matrix (Fin n) (Fin n) ℝ} {m : SPAMessages n}
    (hfp : IsSPAFixedPoint θ ε m)
    (hE0 : ∀ i j, entrySum (spaUnnormEdgeBelief θ ε m i j) ≠ 0) :
    (∀ i j, (spaFixedPointBelief θ ε m).bE i j =
      marginalMat ((spaFixedPointBelief θ ε m).bL i) j) ∧
    (∀ i j, (spaFixedPointBelief θ ε m).bE i j =
      marginalMat ((spaFixedPointBelief θ ε m).bR j) i) := by
  obtain ⟨cRL, cLR, cLL, cRR, hc, hRL, hLR, hLL, hRR⟩ := hfp
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · have hcRL := (hc i j).1; have hcLL := (hc i j).2.2.1
    refine normalized_marginal_eq_of_prop (mul_ne_zero hcLL (inv_ne_zero hcRL)) (hE0 i j) ?_
    rw [spaUnnormLeftBelief_eq_prod, marginalMat_prod_lift]
    ext x y
    have h1 := congrFun (congrFun (hLL i j) x) y; have h2 := congrFun (congrFun (hRL i j) x) y
    simp only [hadamardMul_apply, spaEdgeUpdateLeft_def, spaUnnormEdgeBelief_def,
      Matrix.smul_apply, smul_eq_mul] at h1 h2 ⊢
    rw [h1, h2]; field_simp
  · have hcLR := (hc i j).2.1; have hcRR := (hc i j).2.2.2
    refine normalized_marginal_eq_of_prop (mul_ne_zero hcRR (inv_ne_zero hcLR)) (hE0 i j) ?_
    rw [spaUnnormRightBelief_eq_prod, marginalMat_prod_lift]
    ext x y
    have h1 := congrFun (congrFun (hRR i j) x) y; have h2 := congrFun (congrFun (hLR i j) x) y
    simp only [hadamardMul_apply, spaEdgeUpdateRight_def, spaRightCheckUpdate_def,
      spaUnnormEdgeBelief_def, Matrix.smul_apply, smul_eq_mul] at h1 h2 ⊢
    rw [h1, h2]; field_simp

/-- Schur product theorem for `hadamardMul`. -/
theorem hadamardMul_posSemidef {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : (hadamardMul A B).PosSemidef :=
  hA.hadamard hB

/-- The DE-NFG edge weight matrix $\mathbf{W}(\theta, \epsilon)$ is PSD for $\epsilon \ge 0$. -/
theorem deEdgeWeightMat_posSemidef (θ : ℂ) {ε : ℝ} (hε : 0 ≤ ε) :
    (deEdgeWeightMat θ ε).PosSemidef := by
  let B : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun x _ => if x = 0 then 1 else θ
  let D : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![0, (ε : ℂ)]
  have hdecomp : deEdgeWeightMat θ ε = B * (1 : Matrix (Fin 1) (Fin 1) ℂ) * Bᴴ + D := by
    refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;>
      simp [B, D, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [hdecomp]
  refine (Matrix.PosSemidef.one.mul_mul_conjTranspose_same B).add
    (Matrix.PosSemidef.diagonal fun x => ?_)
  fin_cases x
  · simp
  · exact Complex.le_def.mpr ⟨hε, rfl⟩

/-- Left check-node SPA updates preserve positive semidefiniteness. -/
theorem spaLeftCheckUpdate_posSemidef {n : ℕ}
    {inMsgs : Fin n → Matrix (Fin 2) (Fin 2) ℂ}
    (hpsd : ∀ j', (inMsgs j').PosSemidef) (j : Fin n) :
    (spaLeftCheckUpdate inMsgs j).PosSemidef := by
  rw [spaLeftCheckUpdate_eq_marginalMat_prod]
  exact marginalMat_posSemidef
    (finsetHadamardProd_posSemidef _ fun j' _ => liftEdgeMsg_posSemidef j' (hpsd j')) j

/-- Right check-node SPA updates preserve positive semidefiniteness. -/
theorem spaRightCheckUpdate_posSemidef {n : ℕ}
    {inMsgs : Fin n → Matrix (Fin 2) (Fin 2) ℂ}
    (hpsd : ∀ i', (inMsgs i').PosSemidef) (i : Fin n) :
    (spaRightCheckUpdate inMsgs i).PosSemidef :=
  spaLeftCheckUpdate_posSemidef hpsd i

/-- Left-going edge-node SPA updates preserve positive semidefiniteness for $\epsilon \ge 0$. -/
theorem spaEdgeUpdateLeft_posSemidef (θ : ℂ) {ε : ℝ} (hε : 0 ≤ ε)
    {msg : Matrix (Fin 2) (Fin 2) ℂ} (hpsd : msg.PosSemidef) :
    (spaEdgeUpdateLeft θ ε msg).PosSemidef :=
  hadamardMul_posSemidef (deEdgeWeightMat_posSemidef θ hε) hpsd

/-- Right-going edge-node SPA updates preserve positive semidefiniteness for $\epsilon \ge 0$. -/
theorem spaEdgeUpdateRight_posSemidef (θ : ℂ) {ε : ℝ} (hε : 0 ≤ ε)
    {msg : Matrix (Fin 2) (Fin 2) ℂ} (hpsd : msg.PosSemidef) :
    (spaEdgeUpdateRight θ ε msg).PosSemidef :=
  hadamardMul_posSemidef (deEdgeWeightMat_posSemidef θ hε) hpsd

private lemma posSemidef_inv_entrySum_smul {m : ℕ} {M : Matrix (Fin m) (Fin m) ℂ}
    (hM : M.PosSemidef) (hne : entrySum M ≠ 0) :
    ((entrySum M)⁻¹ • M).PosSemidef := by
  obtain ⟨hre, him⟩ := entrySum_re_pos_of_posSemidef hM hne
  have hcast : entrySum M = ((entrySum M).re : ℂ) := Complex.ext rfl him
  have hreal : (entrySum M)⁻¹ • M = (((entrySum M).re)⁻¹ : ℝ) • M := by
    ext l k; rw [hcast]; simp [Complex.real_smul]
  rw [hreal]; exact hM.smul (inv_nonneg.mpr hre.le)

/-- PSD preservation for normalized SPA fixed-point beliefs (Appendix C Proposition, Part 2). -/
theorem spaFixedPointBelief_posSemidef {n : ℕ}
    {θ : Matrix (Fin n) (Fin n) ℂ} {ε : Matrix (Fin n) (Fin n) ℝ} {m : SPAMessages n}
    (hε : ∀ i j, 0 ≤ ε i j)
    (hLpsd : ∀ i j, (m.muLeftL i j).PosSemidef) (hRpsd : ∀ i j, (m.muRightR i j).PosSemidef)
    (hRLpsd : ∀ i j, (m.muRightL i j).PosSemidef) (hLRpsd : ∀ i j, (m.muLeftR i j).PosSemidef)
    (hL0 : ∀ i, entrySum (spaUnnormLeftBelief m i) ≠ 0)
    (hR0 : ∀ j, entrySum (spaUnnormRightBelief m j) ≠ 0)
    (hE0 : ∀ i j, entrySum (spaUnnormEdgeBelief θ ε m i j) ≠ 0) :
    (∀ i, ((spaFixedPointBelief θ ε m).bL i).PosSemidef) ∧
    (∀ j, ((spaFixedPointBelief θ ε m).bR j).PosSemidef) ∧
    (∀ i j, ((spaFixedPointBelief θ ε m).bE i j).PosSemidef) := by
  refine ⟨fun i => ?_, fun j => ?_, fun i j => ?_⟩
  · refine posSemidef_inv_entrySum_smul ?_ (hL0 i)
    rw [spaUnnormLeftBelief_eq_prod]
    exact finsetHadamardProd_posSemidef _ fun j' _ => liftEdgeMsg_posSemidef j' (hLpsd i j')
  · refine posSemidef_inv_entrySum_smul ?_ (hR0 j)
    rw [spaUnnormRightBelief_eq_prod]
    exact finsetHadamardProd_posSemidef _ fun i' _ => liftEdgeMsg_posSemidef i' (hRpsd i' j)
  · refine posSemidef_inv_entrySum_smul ?_ (hE0 i j)
    rw [spaUnnormEdgeBelief_def]
    exact hadamardMul_posSemidef
      (hadamardMul_posSemidef (deEdgeWeightMat_posSemidef (θ i j) (hε i j)) (hRLpsd i j))
      (hLRpsd i j)

/-- Combined conclusion of the Appendix C Proposition: at a PSD SPA fixed point with
$\epsilon_{i,j} \ge 0$ and nonzero normalization denominators, $\boldsymbol{\beta}_{\mathrm{F}}$
belongs to the belief polytope $\mathcal{B}$. -/
theorem spaFixedPointBelief_mem_beliefPolytope {n : ℕ}
    {θ : Matrix (Fin n) (Fin n) ℂ} {ε : Matrix (Fin n) (Fin n) ℝ} {m : SPAMessages n}
    (hfp : IsSPAFixedPoint θ ε m) (hε : ∀ i j, 0 ≤ ε i j)
    (hLpsd : ∀ i j, (m.muLeftL i j).PosSemidef) (hRpsd : ∀ i j, (m.muRightR i j).PosSemidef)
    (hRLpsd : ∀ i j, (m.muRightL i j).PosSemidef) (hLRpsd : ∀ i j, (m.muLeftR i j).PosSemidef)
    (hL0 : ∀ i, entrySum (spaUnnormLeftBelief m i) ≠ 0)
    (hR0 : ∀ j, entrySum (spaUnnormRightBelief m j) ≠ 0)
    (hE0 : ∀ i j, entrySum (spaUnnormEdgeBelief θ ε m i j) ≠ 0) :
    spaFixedPointBelief θ ε m ∈ beliefPolytope n := by
  have hcons := spaFixedPointBelief_edgeConsistency hfp hE0
  have hpsd := spaFixedPointBelief_posSemidef hε hLpsd hRpsd hRLpsd hLRpsd hL0 hR0 hE0
  rw [mem_beliefPolytope_iff]
  exact ⟨fun i => ⟨by rw [show (spaFixedPointBelief θ ε m).bL i = spaLeftBelief m i from rfl,
      spaLeftBelief_def, entrySum_smul, inv_mul_cancel₀ (hL0 i)], hpsd.1 i⟩,
    fun j => ⟨by rw [show (spaFixedPointBelief θ ε m).bR j = spaRightBelief m j from rfl,
      spaRightBelief_def, entrySum_smul, inv_mul_cancel₀ (hR0 j)], hpsd.2.1 j⟩,
    fun i j => ⟨by rw [show (spaFixedPointBelief θ ε m).bE i j = spaEdgeBelief θ ε m i j from rfl,
      spaEdgeBelief_def, entrySum_smul, inv_mul_cancel₀ (hE0 i j)], hpsd.2.2 i j⟩,
    hcons.1, hcons.2⟩

/-- Non-vacuity witness for the Appendix C Proposition: for $n = 2$, $\boldsymbol{\theta} = 0$,
$\boldsymbol{\epsilon} = \mathbf{1}_2$, setting every message to $I_2$ yields a PSD SPA fixed
point with nonzero normalization denominators. -/
theorem exists_psd_spaFixedPoint_two :
    ∃ (θ : Matrix (Fin 2) (Fin 2) ℂ) (ε : Matrix (Fin 2) (Fin 2) ℝ) (m : SPAMessages 2),
      IsSPAFixedPoint θ ε m ∧ (∀ i j, 0 ≤ ε i j) ∧
      (∀ i j, (m.muLeftL i j).PosSemidef ∧ (m.muRightR i j).PosSemidef ∧
        (m.muRightL i j).PosSemidef ∧ (m.muLeftR i j).PosSemidef) ∧
      (∀ i, entrySum (spaUnnormLeftBelief m i) ≠ 0) ∧
      (∀ j, entrySum (spaUnnormRightBelief m j) ≠ 0) ∧
      (∀ i j, entrySum (spaUnnormEdgeBelief θ ε m i j) ≠ 0) := by
  let θ : Matrix (Fin 2) (Fin 2) ℂ := 0
  let ε : Matrix (Fin 2) (Fin 2) ℝ := allOneMatrix 2 ℝ
  let I2 : Matrix (Fin 2) (Fin 2) ℂ := 1
  let m : SPAMessages 2 := ⟨fun _ _ => I2, fun _ _ => I2, fun _ _ => I2, fun _ _ => I2⟩
  have hW : ∀ i j : Fin 2, deEdgeWeightMat (θ i j) (ε i j) = I2 := fun i j => by
    refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;> simp [θ, ε, I2]
  have hchk : ∀ j : Fin 2, spaLeftCheckUpdate (fun _ => I2) j = I2 := fun j => by
    fin_cases j <;> refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;> simp [spaLeftCheckUpdate, I2]
  have hedge : ∀ i j : Fin 2, spaEdgeUpdateLeft (θ i j) (ε i j) I2 = I2 := fun i j => by
    refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;>
      simp [spaEdgeUpdateLeft_def, hadamardMul_apply, hW i j, I2]
  have hfp : IsSPAFixedPoint θ ε m :=
    ⟨fun _ _ => 1, fun _ _ => 1, fun _ _ => 1, fun _ _ => 1,
      fun _ _ => ⟨one_ne_zero, one_ne_zero, one_ne_zero, one_ne_zero⟩,
      fun _ j => by simp [m, hchk j], fun i _ => by simp [m, spaRightCheckUpdate_def, hchk i],
      fun i j => by simp [m, hedge i j],
      fun i j => by simp [m, spaEdgeUpdateRight_def, ← spaEdgeUpdateLeft_def, hedge i j]⟩
  refine ⟨θ, ε, m, hfp, fun _ _ => by simp [ε],
    fun _ _ => ⟨Matrix.PosSemidef.one, Matrix.PosSemidef.one,
      Matrix.PosSemidef.one, Matrix.PosSemidef.one⟩,
    fun i => ?_, fun j => ?_, fun i j => ?_⟩
  · rw [entrySum_eq_sum]; simp [spaUnnormLeftBelief, m, I2, Fin.sum_univ_two, Fin.prod_univ_two]
  · rw [entrySum_eq_sum]; simp [spaUnnormRightBelief, m, I2, Fin.sum_univ_two, Fin.prod_univ_two]
  · rw [entrySum_eq_sum, spaUnnormEdgeBelief_def, hW i j]; simp [m, I2, Fin.sum_univ_two]

end

end Papers.arxiv_2601_18232
