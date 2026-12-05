module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harshitha A, Madhumitha K, Sabitha D'Souza,
   "Vertex energies of splitting and shadow graphs", arXiv:2603.19590 (v1),
   https://arxiv.org/abs/2603.19590v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.VertexEnergy

import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Vertex Energies of Splitting and $m$-Splitting Graphs (`arXiv:2603.19590v1`, Section 2)

This module formalizes Section 2 of Harshitha A, Madhumitha K V, and Sabitha D'Souza,
*"Vertex energies of splitting and shadow graphs"* (`arXiv:2603.19590v1`, `vertex_energy.tex`),
establishing the exact vertex-energy scaling formulas and total graph energies for the
$m$-splitting graph $\mathrm{Spl}_m(G)$ and the classical splitting graph $S'(G)$.

## Main declarations

- `Papers.arxiv_2603_19590.splittingKernel`: the $(1 + m) \times (1 + m)$ real symmetric kernel
  matrix $\begin{pmatrix} 1 & \mathbf{1}_{1 \times m} \\
  \mathbf{1}_{m \times 1} & 0_{m} \end{pmatrix}$ such that
  $A(\mathrm{Spl}_m(G)) \cong K_m \otimes A(G)$.
- `Papers.arxiv_2603_19590.vertexEnergy_multiSplittingGraph_original`,
  `Papers.arxiv_2603_19590.vertexEnergy_multiSplittingGraph_split`,
  `Papers.arxiv_2603_19590.vertexEnergy_multiSplittingGraph`: **Theorem 1**,
  proving $\mathcal{E}_{\mathrm{Spl}_m(G)}(v) = \frac{2m+1}{\sqrt{4m+1}}\,\mathcal{E}_G(v)$ on
  original vertices and
  $\mathcal{E}_{\mathrm{Spl}_m(G)}(v^k) = \frac{2}{\sqrt{4m+1}}\,\mathcal{E}_G(v)$
  on split vertices.
- `Papers.arxiv_2603_19590.energy_multiSplittingGraph`: **Remark 1**, proving
  $\mathcal{E}(\mathrm{Spl}_m(G)) = \sqrt{4m+1}\,\mathcal{E}(G)$.
- `Papers.arxiv_2603_19590.vertexEnergy_splittingGraph_original`,
  `Papers.arxiv_2603_19590.vertexEnergy_splittingGraph_split`,
  `Papers.arxiv_2603_19590.vertexEnergy_splittingGraph`: **Corollary 1**, specializing to the
  splitting graph $S'(G)$ with scaling factors $\frac{3}{\sqrt{5}}$ and $\frac{2}{\sqrt{5}}$.
- `Papers.arxiv_2603_19590.energy_splittingGraph`: **Remark 2**, proving
  $\mathcal{E}(S'(G)) = \sqrt{5}\,\mathcal{E}(G)$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_19590

open scoped Matrix Kronecker Polynomial

/-- The `(1 + m) × (1 + m)` real symmetric splitting kernel matrix
$\begin{pmatrix} 1 & \mathbf{1}_{1 \times m} \\ \mathbf{1}_{m \times 1} & 0_m \end{pmatrix}$
on `Unit ⊕ Fin m`. -/
@[expose] def splittingKernel (m : ℕ) : Matrix (Unit ⊕ Fin m) (Unit ⊕ Fin m) ℝ :=
  Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) (Matrix.of fun _ _ ↦ 1)
    (Matrix.of fun _ _ ↦ 1) (0 : Matrix (Fin m) (Fin m) ℝ)

/-- Canonical bijection identifying the vertex type `V ⊕ (Fin m × V)` of `G.multiSplittingGraph m`
with `(Unit ⊕ Fin m) × V`. -/
@[expose] def multiSplittingMatrixEquiv (V : Type*) (m : ℕ) :
    V ⊕ (Fin m × V) ≃ (Unit ⊕ Fin m) × V where
  toFun
    | .inl v => (.inl (), v)
    | .inr (k, v) => (.inr k, v)
  invFun
    | (.inl (), v) => .inl v
    | (.inr k, v) => .inr (k, v)
  left_inv
    | .inl _ => rfl
    | .inr _ => rfl
  right_inv
    | (.inl (), _) => rfl
    | (.inr _, _) => rfl

private lemma splittingKernel_isHermitian (m : ℕ) : (splittingKernel m).IsHermitian := by
  ext (⟨⟩ | i) (⟨⟩ | j) <;> simp [splittingKernel]

private lemma adjMatrix_multiSplittingGraph_eq_reindex {V : Type*} (G : SimpleGraph V) (m : ℕ)
    [DecidableRel G.Adj] :
    (G.multiSplittingGraph m).adjMatrix ℝ =
      Matrix.reindex (multiSplittingMatrixEquiv V m).symm (multiSplittingMatrixEquiv V m).symm
        (splittingKernel m ⊗ₖ G.adjMatrix ℝ) := by
  ext (u | ⟨i, u⟩) (v | ⟨j, v⟩) <;>
    simp [multiSplittingMatrixEquiv, splittingKernel, SimpleGraph.adjMatrix_apply]

private lemma cfc_reindex {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {A : Matrix α α ℝ} (hA : A.IsHermitian) (e : α ≃ β) (f : ℝ → ℝ) :
    cfc f (Matrix.reindex e e A) = Matrix.reindex e e (cfc f A) := by
  classical
  have hB : (Matrix.reindex e e A).IsHermitian := by
    ext i j
    simpa [Matrix.IsHermitian] using hA.apply (e.symm i) (e.symm j)
  let s : Finset ℝ :=
    A.finite_real_spectrum.toFinset ∪ (Matrix.reindex e e A).finite_real_spectrum.toFinset
  let q : ℝ[X] := Lagrange.interpolate s id f
  have hq : ∀ x ∈ s, q.eval x = f x := fun x hx ↦
    Lagrange.eval_interpolate_at_node f (Set.injOn_id _) hx
  have hA_eq : cfc f A = Polynomial.aeval A q := by
    rw [← cfc_polynomial q A hA.isSelfAdjoint]
    exact cfc_congr fun x hx ↦ (hq x (by simp [s, hx])).symm
  have hB_eq : cfc f (Matrix.reindex e e A) = Polynomial.aeval (Matrix.reindex e e A) q := by
    rw [← cfc_polynomial q (Matrix.reindex e e A) hB.isSelfAdjoint]
    exact cfc_congr fun x hx ↦ (hq x (Finset.mem_union.mpr
      (Or.inr ((Matrix.reindex e e A).finite_real_spectrum.mem_toFinset.mpr hx)))).symm
  rw [hB_eq, hA_eq]
  simpa using Polynomial.aeval_algHom_apply (Matrix.reindexAlgEquiv ℝ ℝ e) A q

private lemma vecMulVec_mul_vecMulVec' {α : Type*} [Fintype α] (u₁ v₁ u₂ v₂ : α → ℝ) :
    Matrix.vecMulVec u₁ v₁ * Matrix.vecMulVec u₂ v₂ =
      (v₁ ⬝ᵥ u₂) • Matrix.vecMulVec u₁ v₂ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
    dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun r _ ↦ by ring

private def splitEigVec (m : ℕ) (α : ℝ) : Unit ⊕ Fin m → ℝ
  | .inl () => α
  | .inr _ => 1

private lemma splitEigVec_dot (m : ℕ) (α β : ℝ) :
    splitEigVec m α ⬝ᵥ splitEigVec m β = α * β + (m : ℝ) := by
  simp [dotProduct, splitEigVec]

private lemma cfc_abs_splittingKernel_succ (k : ℕ) :
    let m : ℕ := k + 1
    let s : ℝ := Real.sqrt (4 * (m : ℝ) + 1)
    (cfc (abs : ℝ → ℝ) (splittingKernel m)) (.inl ()) (.inl ()) = (2 * (m : ℝ) + 1) / s ∧
      ∀ j : Fin m, (cfc (abs : ℝ → ℝ) (splittingKernel m)) (.inr j) (.inr j) = 2 / s := by
  intro m s
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
  have h4m_pos : (0 : ℝ) < 4 * (m : ℝ) + 1 := by positivity
  have hs_sq : s ^ 2 = 4 * (m : ℝ) + 1 := Real.sq_sqrt h4m_pos.le
  have hs_gt_one : 1 < s := by
    have h1 : (1 : ℝ) < s ^ 2 := by linarith
    nlinarith [Real.sqrt_nonneg (4 * (m : ℝ) + 1)]
  have hs_pos : 0 < s := by linarith
  let α₁ : ℝ := (1 + s) / 2
  let α₂ : ℝ := (1 - s) / 2
  have hα₁_pos : 0 < α₁ := by dsimp [α₁]; linarith
  have hα₂_neg : α₂ < 0 := by dsimp [α₂]; linarith
  have hα₁_ne : α₁ ≠ 0 := hα₁_pos.ne'
  have hα₂_ne : α₂ ≠ 0 := hα₂_neg.ne
  have hα_mul : α₁ * α₂ = -(m : ℝ) := by
    calc
      α₁ * α₂ = (1 - s ^ 2) / 4 := by dsimp [α₁, α₂]; ring
      _ = (1 - (4 * (m : ℝ) + 1)) / 4 := by rw [hs_sq]
      _ = -(m : ℝ) := by ring
  have hd₁_pos : 0 < α₁ ^ 2 + (m : ℝ) := by positivity
  have hd₂_pos : 0 < α₂ ^ 2 + (m : ℝ) := by positivity
  have hd₁_eq : α₁ ^ 2 + (m : ℝ) = α₁ * s := by
    calc
      α₁ ^ 2 + (m : ℝ) = (1 + s) ^ 2 / 4 + (s ^ 2 - 1) / 4 := by
        dsimp [α₁]; rw [hs_sq]; ring
      _ = α₁ * s := by dsimp [α₁]; ring
  have hd₂_eq : α₂ ^ 2 + (m : ℝ) = -α₂ * s := by
    calc
      α₂ ^ 2 + (m : ℝ) = (1 - s) ^ 2 / 4 + (s ^ 2 - 1) / 4 := by
        dsimp [α₂]; rw [hs_sq]; ring
      _ = -α₂ * s := by dsimp [α₂]; ring
  let P₁ : Matrix (Unit ⊕ Fin m) (Unit ⊕ Fin m) ℝ :=
    (α₁ ^ 2 + (m : ℝ))⁻¹ • Matrix.vecMulVec (splitEigVec m α₁) (splitEigVec m α₁)
  let P₂ : Matrix (Unit ⊕ Fin m) (Unit ⊕ Fin m) ℝ :=
    (α₂ ^ 2 + (m : ℝ))⁻¹ • Matrix.vecMulVec (splitEigVec m α₂) (splitEigVec m α₂)
  let P₀ : Matrix (Unit ⊕ Fin m) (Unit ⊕ Fin m) ℝ := 1 - P₁ - P₂
  have h11 : P₁ * P₁ = P₁ := by
    dsimp [P₁]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, vecMulVec_mul_vecMulVec', splitEigVec_dot,
      smul_smul]
    refine congrArg (fun x : ℝ ↦ x • Matrix.vecMulVec (splitEigVec m α₁) (splitEigVec m α₁)) ?_
    field_simp
  have h22 : P₂ * P₂ = P₂ := by
    dsimp [P₂]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, vecMulVec_mul_vecMulVec', splitEigVec_dot,
      smul_smul]
    refine congrArg (fun x : ℝ ↦ x • Matrix.vecMulVec (splitEigVec m α₂) (splitEigVec m α₂)) ?_
    field_simp
  have h12 : P₁ * P₂ = 0 := by
    dsimp [P₁, P₂]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, vecMulVec_mul_vecMulVec',
      splitEigVec_dot, hα_mul, neg_add_cancel, zero_smul, smul_zero]
  have h21 : P₂ * P₁ = 0 := by
    dsimp [P₁, P₂]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, vecMulVec_mul_vecMulVec',
      splitEigVec_dot, mul_comm α₂ α₁, hα_mul, neg_add_cancel, zero_smul, smul_zero]
  have h10 : P₁ * P₀ = 0 := by
    dsimp [P₀]
    rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one, h11, h12, sub_self, sub_zero]
  have h01 : P₀ * P₁ = 0 := by
    dsimp [P₀]
    rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, h11, h21, sub_self, sub_zero]
  have h20 : P₂ * P₀ = 0 := by
    dsimp [P₀]
    rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one, h21, h22, sub_zero, sub_self]
  have h02 : P₀ * P₂ = 0 := by
    dsimp [P₀]
    rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, h12, h22, sub_zero, sub_self]
  have h00 : P₀ * P₀ = P₀ := by
    calc
      P₀ * P₀ = P₀ * (1 - P₁ - P₂) := rfl
      _ = P₀ * 1 - P₀ * P₁ - P₀ * P₂ := by rw [Matrix.mul_sub, Matrix.mul_sub]
      _ = P₀ := by rw [Matrix.mul_one, h01, h02, sub_zero, sub_zero]
  have hsum : P₁ + P₂ + P₀ = 1 := by
    dsimp [P₀]
    abel
  have hdecomp : splittingKernel m = α₁ • P₁ + α₂ • P₂ + (0 : ℝ) • P₀ := by
    rw [zero_smul, add_zero]
    ext (⟨⟩ | i) (⟨⟩ | j)
    · simp only [splittingKernel, Matrix.fromBlocks_apply₁₁, Matrix.one_apply_eq,
        Matrix.add_apply, Matrix.smul_apply, P₁, P₂, Matrix.vecMulVec_apply, splitEigVec,
        smul_eq_mul, hd₁_eq, hd₂_eq]
      have h1 : α₁ * ((α₁ * s)⁻¹ * (α₁ * α₁)) = α₁ ^ 2 / s := by
        field_simp
      have h2 : α₂ * ((-α₂ * s)⁻¹ * (α₂ * α₂)) = -(α₂ ^ 2 / s) := by
        field_simp
      rw [h1, h2]
      have hsqdiff : α₁ ^ 2 - α₂ ^ 2 = s := by
        dsimp [α₁, α₂]
        ring
      exact (calc
        α₁ ^ 2 / s + -(α₂ ^ 2 / s) = (α₁ ^ 2 - α₂ ^ 2) / s := by ring
        _ = s / s := by rw [hsqdiff]
        _ = 1 := div_self hs_pos.ne').symm
    · simp only [splittingKernel, Matrix.fromBlocks_apply₁₂, Matrix.of_apply,
        Matrix.add_apply, Matrix.smul_apply, P₁, P₂, Matrix.vecMulVec_apply, splitEigVec,
        smul_eq_mul, mul_one, hd₁_eq, hd₂_eq]
      have h1 : α₁ * ((α₁ * s)⁻¹ * α₁) = α₁ / s := by field_simp
      have h2 : α₂ * ((-α₂ * s)⁻¹ * α₂) = -(α₂ / s) := by field_simp
      rw [h1, h2]
      have hsub : α₁ - α₂ = s := by dsimp [α₁, α₂]; ring
      exact (calc
        α₁ / s + -(α₂ / s) = (α₁ - α₂) / s := by ring
        _ = s / s := by rw [hsub]
        _ = 1 := div_self hs_pos.ne').symm
    · simp only [splittingKernel, Matrix.fromBlocks_apply₂₁, Matrix.of_apply,
        Matrix.add_apply, Matrix.smul_apply, P₁, P₂, Matrix.vecMulVec_apply, splitEigVec,
        smul_eq_mul, one_mul, hd₁_eq, hd₂_eq]
      have h1 : α₁ * ((α₁ * s)⁻¹ * α₁) = α₁ / s := by field_simp
      have h2 : α₂ * ((-α₂ * s)⁻¹ * α₂) = -(α₂ / s) := by field_simp
      rw [h1, h2]
      have hsub : α₁ - α₂ = s := by dsimp [α₁, α₂]; ring
      exact (calc
        α₁ / s + -(α₂ / s) = (α₁ - α₂) / s := by ring
        _ = s / s := by rw [hsub]
        _ = 1 := div_self hs_pos.ne').symm
    · simp only [splittingKernel, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
        Matrix.add_apply, Matrix.smul_apply, P₁, P₂, Matrix.vecMulVec_apply, splitEigVec,
        smul_eq_mul, mul_one, hd₁_eq, hd₂_eq]
      have h1 : α₁ * (α₁ * s)⁻¹ = s⁻¹ := by field_simp
      have h2 : α₂ * (-α₂ * s)⁻¹ = -s⁻¹ := by field_simp
      rw [h1, h2, add_neg_cancel]
  let t : Finset ℝ := (splittingKernel m).finite_real_spectrum.toFinset ∪ {α₁, α₂, 0}
  let q : ℝ[X] := Lagrange.interpolate t id abs
  have hq : ∀ x ∈ t, q.eval x = |x| := fun x hx ↦
    Lagrange.eval_interpolate_at_node abs (Set.injOn_id _) hx
  have hcfc : cfc (abs : ℝ → ℝ) (splittingKernel m) = |α₁| • P₁ + |α₂| • P₂ := by
    have hpoly :
        cfc (abs : ℝ → ℝ) (splittingKernel m) = Polynomial.aeval (splittingKernel m) q := by
      rw [← cfc_polynomial q (splittingKernel m) (splittingKernel_isHermitian m).isSelfAdjoint]
      exact cfc_congr fun x hx ↦ (hq x (by simp [t, hx])).symm
    rw [hpoly, hdecomp,
      Matrix.aeval_sum_three_idempotents h11 h22 h00 h12 h21 h10 h01 h20 h02 hsum,
      hq α₁ (by simp [t]), hq α₂ (by simp [t]), hq 0 (by simp [t]), abs_zero, zero_smul,
      add_zero]
  refine ⟨?_, fun j ↦ ?_⟩
  · rw [hcfc]
    simp only [Matrix.add_apply, Matrix.smul_apply, P₁, P₂, Matrix.vecMulVec_apply, splitEigVec,
      smul_eq_mul, abs_of_pos hα₁_pos, abs_of_neg hα₂_neg, hd₁_eq, hd₂_eq]
    have h1 : α₁ * ((α₁ * s)⁻¹ * (α₁ * α₁)) = α₁ ^ 2 / s := by field_simp
    have h2 : -α₂ * ((-α₂ * s)⁻¹ * (α₂ * α₂)) = α₂ ^ 2 / s := by field_simp
    have hsum_sq : α₁ ^ 2 + α₂ ^ 2 = 2 * (m : ℝ) + 1 := by
      calc
        α₁ ^ 2 + α₂ ^ 2 = (1 + s ^ 2) / 2 := by dsimp [α₁, α₂]; ring
        _ = (1 + (4 * (m : ℝ) + 1)) / 2 := by rw [hs_sq]
        _ = 2 * (m : ℝ) + 1 := by ring
    rw [h1, h2, ← add_div, hsum_sq]
  · rw [hcfc]
    simp only [Matrix.add_apply, Matrix.smul_apply, P₁, P₂, Matrix.vecMulVec_apply, splitEigVec,
      smul_eq_mul, mul_one, abs_of_pos hα₁_pos, abs_of_neg hα₂_neg, hd₁_eq, hd₂_eq]
    have h1 : α₁ * (α₁ * s)⁻¹ = 1 / s := by field_simp
    have h2 : -α₂ * (-α₂ * s)⁻¹ = 1 / s := by field_simp
    rw [h1, h2]
    ring

private lemma cfc_abs_splittingKernel_inl (m : ℕ) :
    (cfc (abs : ℝ → ℝ) (splittingKernel m)) (.inl ()) (.inl ()) =
      (2 * (m : ℝ) + 1) / Real.sqrt (4 * (m : ℝ) + 1) := by
  cases m with
  | zero =>
    have h1 : splittingKernel 0 = 1 := by
      ext (⟨⟩ | k) (⟨⟩ | j)
      · simp [splittingKernel]
      · exact Fin.elim0 j
      · exact Fin.elim0 k
      · exact Fin.elim0 k
    have hcfc1 : cfc (abs : ℝ → ℝ) (1 : Matrix (Unit ⊕ Fin 0) (Unit ⊕ Fin 0) ℝ) = 1 := by
      simp
    rw [h1, hcfc1]
    norm_num
  | succ k => exact (cfc_abs_splittingKernel_succ k).1

private lemma cfc_abs_splittingKernel_inr (m : ℕ) (j : Fin m) :
    (cfc (abs : ℝ → ℝ) (splittingKernel m)) (.inr j) (.inr j) =
      2 / Real.sqrt (4 * (m : ℝ) + 1) := by
  cases m with
  | zero => exact Fin.elim0 j
  | succ k => exact (cfc_abs_splittingKernel_succ k).2 j

private lemma cfc_abs_multiSplittingGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (m : ℕ) [DecidableRel G.Adj] :
    cfc (abs : ℝ → ℝ) ((G.multiSplittingGraph m).adjMatrix ℝ) =
      Matrix.reindex (multiSplittingMatrixEquiv V m).symm (multiSplittingMatrixEquiv V m).symm
        (cfc (abs : ℝ → ℝ) (splittingKernel m) ⊗ₖ cfc (abs : ℝ → ℝ) (G.adjMatrix ℝ)) := by
  rw [adjMatrix_multiSplittingGraph_eq_reindex,
    cfc_reindex ((splittingKernel_isHermitian m).kronecker G.isHermitian_adjMatrix_real),
    (splittingKernel_isHermitian m).cfc_abs_kronecker G.isHermitian_adjMatrix_real]

/-- **Theorem 1 (`\label{thm1}`, original vertices)**: for any finite simple graph `G`, integer
`m : ℕ`, and original vertex `v : V`, the vertex energy of `Sum.inl v` in the $m$-splitting graph
`G.multiSplittingGraph m` equals `((2 * m + 1) / √(4 * m + 1)) * G.vertexEnergy v`. -/
theorem vertexEnergy_multiSplittingGraph_original {V : Type*} [Fintype V] (G : SimpleGraph V)
    (m : ℕ) (v : V) :
    (G.multiSplittingGraph m).vertexEnergy (.inl v) =
      ((2 * (m : ℝ) + 1) / Real.sqrt (4 * (m : ℝ) + 1)) * G.vertexEnergy v := by
  classical
  rw [(G.multiSplittingGraph m).vertexEnergy_eq_cfc_adjMatrix, cfc_abs_multiSplittingGraph,
    Matrix.reindex_apply, Matrix.submatrix_apply]
  have he : (multiSplittingMatrixEquiv V m).symm.symm (.inl v) = (.inl (), v) := rfl
  rw [he, Matrix.kronecker_apply, cfc_abs_splittingKernel_inl, G.vertexEnergy_eq_cfc_adjMatrix]

/-- **Theorem 1 (`\label{thm1}`, split vertices)**: for any finite simple graph `G`, integer
`m : ℕ`, copy index `k : Fin m`, and vertex `v : V`, the vertex energy of the duplicate vertex
`Sum.inr (k, v)` in `G.multiSplittingGraph m` equals `(2 / √(4 * m + 1)) * G.vertexEnergy v`. -/
theorem vertexEnergy_multiSplittingGraph_split {V : Type*} [Fintype V] (G : SimpleGraph V)
    (m : ℕ) (k : Fin m) (v : V) :
    (G.multiSplittingGraph m).vertexEnergy (.inr (k, v)) =
      (2 / Real.sqrt (4 * (m : ℝ) + 1)) * G.vertexEnergy v := by
  classical
  rw [(G.multiSplittingGraph m).vertexEnergy_eq_cfc_adjMatrix, cfc_abs_multiSplittingGraph,
    Matrix.reindex_apply, Matrix.submatrix_apply]
  have he : (multiSplittingMatrixEquiv V m).symm.symm (.inr (k, v)) = (.inr k, v) := rfl
  rw [he, Matrix.kronecker_apply, cfc_abs_splittingKernel_inr, G.vertexEnergy_eq_cfc_adjMatrix]

/-- **Theorem 1 (`\label{thm1}`, unified piecewise statement)**: vertex energy of every vertex
`w : V ⊕ (Fin m × V)` in the $m$-splitting graph `G.multiSplittingGraph m`. -/
theorem vertexEnergy_multiSplittingGraph {V : Type*} [Fintype V] (G : SimpleGraph V) (m : ℕ)
    (w : V ⊕ (Fin m × V)) :
    (G.multiSplittingGraph m).vertexEnergy w =
      match w with
      | .inl v => ((2 * (m : ℝ) + 1) / Real.sqrt (4 * (m : ℝ) + 1)) * G.vertexEnergy v
      | .inr (_, v) => (2 / Real.sqrt (4 * (m : ℝ) + 1)) * G.vertexEnergy v := by
  rcases w with v | ⟨k, v⟩
  · exact vertexEnergy_multiSplittingGraph_original G m v
  · exact vertexEnergy_multiSplittingGraph_split G m k v

/-- **Remark 1**: the total graph energy of the $m$-splitting graph `G.multiSplittingGraph m`
equals `√(4 * m + 1) * G.energy`. -/
theorem energy_multiSplittingGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (m : ℕ) [DecidableRel G.Adj] :
    (G.multiSplittingGraph m).energy = Real.sqrt (4 * (m : ℝ) + 1) * G.energy := by
  rw [← (G.multiSplittingGraph m).sum_vertexEnergy_eq_energy, Fintype.sum_sum_type,
    Fintype.sum_prod_type]
  simp_rw [vertexEnergy_multiSplittingGraph_original, vertexEnergy_multiSplittingGraph_split,
    ← Finset.mul_sum, G.sum_vertexEnergy_eq_energy, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  let s : ℝ := Real.sqrt (4 * (m : ℝ) + 1)
  change ((2 * (m : ℝ) + 1) / s) * G.energy + (2 / s) * ((m : ℝ) * G.energy) = s * G.energy
  calc
    ((2 * (m : ℝ) + 1) / s) * G.energy + (2 / s) * ((m : ℝ) * G.energy)
        = ((4 * (m : ℝ) + 1) / s) * G.energy := by ring
    _ = s * G.energy := by rw [Real.div_sqrt]

/-- **Corollary 1 (original vertices)**: for any finite simple graph `G` and original vertex
`v : V`, the vertex energy of `Sum.inl v` in the splitting graph `G.splittingGraph` equals
`(3 / √5) * G.vertexEnergy v`. -/
theorem vertexEnergy_splittingGraph_original {V : Type*} [Fintype V] (G : SimpleGraph V)
    (v : V) :
    G.splittingGraph.vertexEnergy (.inl v) = (3 / Real.sqrt 5) * G.vertexEnergy v := by
  have hiso : G.splittingGraph.vertexEnergy (.inl v) =
      (G.multiSplittingGraph 1).vertexEnergy (.inl v) :=
    G.multiSplittingGraphOneIso.vertexEnergy_eq (.inl v)
  have h1 := vertexEnergy_multiSplittingGraph_original G 1 v
  norm_num at h1
  exact hiso.trans h1

/-- **Corollary 1 (split vertices)**: for any finite simple graph `G` and split vertex
`Sum.inr v`, the vertex energy of `Sum.inr v` in `G.splittingGraph` equals
`(2 / √5) * G.vertexEnergy v`. -/
theorem vertexEnergy_splittingGraph_split {V : Type*} [Fintype V] (G : SimpleGraph V)
    (v : V) :
    G.splittingGraph.vertexEnergy (.inr v) = (2 / Real.sqrt 5) * G.vertexEnergy v := by
  have hiso : G.splittingGraph.vertexEnergy (.inr v) =
      (G.multiSplittingGraph 1).vertexEnergy (.inr (0, v)) :=
    G.multiSplittingGraphOneIso.vertexEnergy_eq (.inr (0, v))
  have h1 := vertexEnergy_multiSplittingGraph_split G 1 0 v
  norm_num at h1
  exact hiso.trans h1

/-- **Corollary 1 (unified piecewise statement)**: vertex energy of every vertex `w : V ⊕ V` in
the splitting graph `G.splittingGraph`. -/
theorem vertexEnergy_splittingGraph {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V ⊕ V) :
    G.splittingGraph.vertexEnergy w =
      match w with
      | .inl v => (3 / Real.sqrt 5) * G.vertexEnergy v
      | .inr v => (2 / Real.sqrt 5) * G.vertexEnergy v := by
  rcases w with v | v
  · exact vertexEnergy_splittingGraph_original G v
  · exact vertexEnergy_splittingGraph_split G v

/-- **Remark 2**: the total graph energy of the splitting graph `G.splittingGraph` equals
`√5 * G.energy`. -/
theorem energy_splittingGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.splittingGraph.energy = Real.sqrt 5 * G.energy := by
  classical
  have hiso : G.splittingGraph.energy = (G.multiSplittingGraph 1).energy :=
    (G.multiSplittingGraphOneIso.energy_eq).symm
  have h1 := energy_multiSplittingGraph G 1
  norm_num at h1
  exact hiso.trans h1

end Papers.arxiv_2603_19590
