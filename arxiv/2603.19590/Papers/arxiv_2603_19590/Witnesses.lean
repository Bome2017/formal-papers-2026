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

public import Papers.arxiv_2603_19590.Shadow
public import Papers.arxiv_2603_19590.Splitting

import Mathlib.LinearAlgebra.Lagrange

/-!
# Concrete Intended-Domain Witnesses (`arXiv:2603.19590v1`)

This module evaluates the vertex-energy and total-energy formulas of `arXiv:2603.19590v1` on
concrete finite simple graphs:
- the three-vertex path graph $P_3$ (`pathGraph 3`, a non-regular connected graph with distinct
  vertex energies $\sqrt{2}/2$ and $\sqrt{2}$ and a zero eigenvalue in its spectrum), and
- the complete graph $K_3$ (`⊤ : SimpleGraph (Fin 3)`, a non-bipartite regular graph with
  vertex energy $4/3$ and total energy $4$).

## Main declarations

- `Papers.arxiv_2603_19590.pathGraph_three_energy_eq`: total energy
  $\mathcal{E}(P_3) = 2\sqrt{2}$.
- `Papers.arxiv_2603_19590.pathGraph_three_twoSplitting_witness`: explicit vertex energies and
  total energy of $\mathrm{Spl}_2(P_3)$.
- `Papers.arxiv_2603_19590.pathGraph_three_splitting_witness`: explicit vertex energies and total
  energy of $S'(P_3)$.
- `Papers.arxiv_2603_19590.pathGraph_three_shadow_witness`: explicit vertex energies and total
  energies of $D_3(P_3)$ and $D_2(P_3)$.
- `Papers.arxiv_2603_19590.completeGraph_fin_three_vertexEnergy_eq`,
  `Papers.arxiv_2603_19590.completeGraph_fin_three_energy_eq`,
  `Papers.arxiv_2603_19590.completeGraph_fin_three_splitting_shadow_witness`: explicit vertex
  energies and total energies on $K_3$, $\mathrm{Spl}_2(K_3)$, and $D_3(K_3)$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_19590

open scoped Polynomial
open SimpleGraph (pathGraph)

/-- Total graph energy of `pathGraph 3`: `mathcal{E}(P_3) = 2 * √2`. -/
theorem pathGraph_three_energy_eq : (pathGraph 3).energy = 2 * Real.sqrt 2 := by
  have hv := SimpleGraph.vertexEnergy_pathGraph_three
  rw [← (pathGraph 3).sum_vertexEnergy_eq_energy, Fin.sum_univ_three, hv.1, hv.2.1, hv.2.2]
  ring

/-- Concrete witness for Theorem 1 and Remark 1 on `P_3` (`pathGraph 3`) with `m = 2`:
`Spl_2(P_3)` has original vertex energies `5 * √2 / 6` (leaves) and `5 * √2 / 3` (center),
duplicate vertex energies `√2 / 3` (leaves) and `2 * √2 / 3` (center), and total energy
`6 * √2`. -/
theorem pathGraph_three_twoSplitting_witness (k : Fin 2) :
    ((pathGraph 3).multiSplittingGraph 2).vertexEnergy (.inl 0) = 5 * Real.sqrt 2 / 6 ∧
    ((pathGraph 3).multiSplittingGraph 2).vertexEnergy (.inl 1) = 5 * Real.sqrt 2 / 3 ∧
    ((pathGraph 3).multiSplittingGraph 2).vertexEnergy (.inr (k, 0)) = Real.sqrt 2 / 3 ∧
    ((pathGraph 3).multiSplittingGraph 2).vertexEnergy (.inr (k, 1)) = 2 * Real.sqrt 2 / 3 ∧
    ((pathGraph 3).multiSplittingGraph 2).energy = 6 * Real.sqrt 2 := by
  have hv := SimpleGraph.vertexEnergy_pathGraph_three
  have hsqrt9 : Real.sqrt (4 * ((2 : ℕ) : ℝ) + 1) = 3 := by
    rw [show (4 * ((2 : ℕ) : ℝ) + 1) = (3 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [vertexEnergy_multiSplittingGraph_original, hsqrt9, hv.1]
    norm_num
    ring
  · rw [vertexEnergy_multiSplittingGraph_original, hsqrt9, hv.2.1]
    norm_num
    ring
  · rw [vertexEnergy_multiSplittingGraph_split, hsqrt9, hv.1]
    norm_num
  · rw [vertexEnergy_multiSplittingGraph_split, hsqrt9, hv.2.1]
    norm_num
    ring
  · rw [energy_multiSplittingGraph, hsqrt9, pathGraph_three_energy_eq]
    ring

/-- Concrete witness for Corollary 1 and Remark 2 on `P_3` (`pathGraph 3`):
`S'(P_3)` has original vertex energies `3 * √2 / (2 * √5)` and `3 * √2 / √5`, split vertex
energies `√2 / √5` and `2 * √2 / √5`, and total energy `2 * √10`. -/
theorem pathGraph_three_splitting_witness :
    (pathGraph 3).splittingGraph.vertexEnergy (.inl 0) = 3 * Real.sqrt 2 / (2 * Real.sqrt 5) ∧
    (pathGraph 3).splittingGraph.vertexEnergy (.inl 1) = 3 * Real.sqrt 2 / Real.sqrt 5 ∧
    (pathGraph 3).splittingGraph.vertexEnergy (.inr 0) = Real.sqrt 2 / Real.sqrt 5 ∧
    (pathGraph 3).splittingGraph.vertexEnergy (.inr 1) = 2 * Real.sqrt 2 / Real.sqrt 5 ∧
    (pathGraph 3).splittingGraph.energy = 2 * Real.sqrt 10 := by
  have hv := SimpleGraph.vertexEnergy_pathGraph_three
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [vertexEnergy_splittingGraph_original, hv.1]
    ring
  · rw [vertexEnergy_splittingGraph_original, hv.2.1]
    ring
  · rw [vertexEnergy_splittingGraph_split, hv.1]
    ring
  · rw [vertexEnergy_splittingGraph_split, hv.2.1]
    ring
  · rw [energy_splittingGraph, pathGraph_three_energy_eq]
    have hmul : Real.sqrt 5 * (2 * Real.sqrt 2) = 2 * (Real.sqrt 5 * Real.sqrt 2) := by ring
    rw [hmul, ← Real.sqrt_mul (by norm_num)]
    norm_num

/-- Concrete witness for Theorem 2, Remark 3, Corollary 2, and Remark 4 on `P_3` (`pathGraph 3`):
every copy of leaf `0` in `D_3(P_3)` and `D_2(P_3)` retains vertex energy `√2 / 2`, every copy of
center `1` retains vertex energy `√2`, `mathcal{E}(D_3(P_3)) = 6 * √2`, and
`mathcal{E}(D_2(P_3)) = 4 * √2`. -/
theorem pathGraph_three_shadow_witness (r : Fin 3) :
    ((pathGraph 3).shadowGraph 3).vertexEnergy (r, 0) = Real.sqrt 2 / 2 ∧
    ((pathGraph 3).shadowGraph 3).vertexEnergy (r, 1) = Real.sqrt 2 ∧
    (pathGraph 3).doubleShadowGraph.vertexEnergy (.inl 0) = Real.sqrt 2 / 2 ∧
    (pathGraph 3).doubleShadowGraph.vertexEnergy (.inr 1) = Real.sqrt 2 ∧
    ((pathGraph 3).shadowGraph 3).energy = 6 * Real.sqrt 2 ∧
    (pathGraph 3).doubleShadowGraph.energy = 4 * Real.sqrt 2 := by
  have hv := SimpleGraph.vertexEnergy_pathGraph_three
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [vertexEnergy_shadowGraph, hv.1]
  · rw [vertexEnergy_shadowGraph, hv.2.1]
  · rw [vertexEnergy_doubleShadowGraph_inl, hv.1]
  · rw [vertexEnergy_doubleShadowGraph_inr, hv.2.1]
  · rw [energy_shadowGraph, pathGraph_three_energy_eq]
    norm_num
    ring
  · rw [energy_doubleShadowGraph, pathGraph_three_energy_eq]
    ring

/-- On the non-bipartite complete graph `K_3` (`⊤ : SimpleGraph (Fin 3)`), every vertex has
vertex energy `4 / 3`. -/
theorem completeGraph_fin_three_vertexEnergy_eq (v : Fin 3) :
    (⊤ : SimpleGraph (Fin 3)).vertexEnergy v = 4 / 3 := by
  classical
  let G : SimpleGraph (Fin 3) := ⊤
  let u : Fin 3 → ℝ := fun _ ↦ 1
  let P₁ : Matrix (Fin 3) (Fin 3) ℝ := (1 / 3 : ℝ) • Matrix.vecMulVec u u
  let P₂ : Matrix (Fin 3) (Fin 3) ℝ := 1 - P₁
  let P₃ : Matrix (Fin 3) (Fin 3) ℝ := 0
  have h11 : P₁ * P₁ = P₁ := by
    ext i j
    simp [P₁, u, Matrix.mul_apply, Matrix.vecMulVec_apply]
  have h22 : P₂ * P₂ = P₂ := by
    calc
      P₂ * P₂ = (1 - P₁) * (1 - P₁) := rfl
      _ = 1 - P₁ - P₁ + P₁ * P₁ := by noncomm_ring
      _ = P₂ := by rw [h11]; dsimp [P₂]; abel
  have h12 : P₁ * P₂ = 0 := by
    calc
      P₁ * P₂ = P₁ * (1 - P₁) := rfl
      _ = P₁ - P₁ * P₁ := by noncomm_ring
      _ = 0 := by rw [h11, sub_self]
  have h21 : P₂ * P₁ = 0 := by
    calc
      P₂ * P₁ = (1 - P₁) * P₁ := rfl
      _ = P₁ - P₁ * P₁ := by noncomm_ring
      _ = 0 := by rw [h11, sub_self]
  have h33 : P₃ * P₃ = P₃ := Matrix.zero_mul 0
  have h13 : P₁ * P₃ = 0 := Matrix.mul_zero P₁
  have h31 : P₃ * P₁ = 0 := Matrix.zero_mul P₁
  have h23 : P₂ * P₃ = 0 := Matrix.mul_zero P₂
  have h32 : P₃ * P₂ = 0 := Matrix.zero_mul P₂
  have hsum : P₁ + P₂ + P₃ = 1 := by
    dsimp [P₂, P₃]
    abel
  have hadj : G.adjMatrix ℝ = (2 : ℝ) • P₁ + (-1 : ℝ) • P₂ + (0 : ℝ) • P₃ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      · simp [G, P₁, P₂, P₃, u, SimpleGraph.adjMatrix_apply, Matrix.vecMulVec_apply]
        norm_num
  let t : Finset ℝ := (G.adjMatrix ℝ).finite_real_spectrum.toFinset ∪ {2, -1, 0}
  let q : ℝ[X] := Lagrange.interpolate t id abs
  have hq : ∀ x ∈ t, q.eval x = |x| := fun x hx ↦
    Lagrange.eval_interpolate_at_node abs (Set.injOn_id _) hx
  have hcfc : cfc (abs : ℝ → ℝ) (G.adjMatrix ℝ) = (2 : ℝ) • P₁ + (1 : ℝ) • P₂ := by
    have hpoly : cfc (abs : ℝ → ℝ) (G.adjMatrix ℝ) = Polynomial.aeval (G.adjMatrix ℝ) q := by
      rw [← cfc_polynomial q (G.adjMatrix ℝ) G.isHermitian_adjMatrix_real.isSelfAdjoint]
      exact cfc_congr fun x hx ↦ (hq x (by simp [t, hx])).symm
    rw [hpoly, hadj,
      Matrix.aeval_sum_three_idempotents h11 h22 h33 h12 h21 h13 h31 h23 h32 hsum,
      hq 2 (by simp [t]), hq (-1) (by simp [t]), hq 0 (by simp [t]),
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_neg, abs_one, abs_zero, zero_smul, add_zero]
  change G.vertexEnergy v = 4 / 3
  rw [G.vertexEnergy_eq_cfc_adjMatrix, hcfc]
  simp only [Matrix.add_apply, Matrix.smul_apply, P₁, P₂, Matrix.vecMulVec_apply,
    Matrix.sub_apply, Matrix.one_apply_eq, u, smul_eq_mul]
  norm_num

/-- Total graph energy of `K_3` (`⊤ : SimpleGraph (Fin 3)`): `mathcal{E}(K_3) = 4`. -/
theorem completeGraph_fin_three_energy_eq : (⊤ : SimpleGraph (Fin 3)).energy = 4 := by
  rw [← (⊤ : SimpleGraph (Fin 3)).sum_vertexEnergy_eq_energy, Fin.sum_univ_three]
  simp_rw [completeGraph_fin_three_vertexEnergy_eq]
  norm_num

/-- Concrete non-bipartite regular witness on `K_3`: for `Spl_2(K_3)` and `D_3(K_3)`, vertex
energies are `20 / 9`, `8 / 9`, and `4 / 3`, and both derived graphs have total energy `12`. -/
theorem completeGraph_fin_three_splitting_shadow_witness (k : Fin 2) (r : Fin 3) (v : Fin 3) :
    ((⊤ : SimpleGraph (Fin 3)).multiSplittingGraph 2).vertexEnergy (.inl v) = 20 / 9 ∧
    ((⊤ : SimpleGraph (Fin 3)).multiSplittingGraph 2).vertexEnergy (.inr (k, v)) = 8 / 9 ∧
    ((⊤ : SimpleGraph (Fin 3)).multiSplittingGraph 2).energy = 12 ∧
    ((⊤ : SimpleGraph (Fin 3)).shadowGraph 3).vertexEnergy (r, v) = 4 / 3 ∧
    ((⊤ : SimpleGraph (Fin 3)).shadowGraph 3).energy = 12 := by
  have hsqrt9 : Real.sqrt (4 * ((2 : ℕ) : ℝ) + 1) = 3 := by
    rw [show (4 * ((2 : ℕ) : ℝ) + 1) = (3 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [vertexEnergy_multiSplittingGraph_original, hsqrt9, completeGraph_fin_three_vertexEnergy_eq]
    norm_num
  · rw [vertexEnergy_multiSplittingGraph_split, hsqrt9, completeGraph_fin_three_vertexEnergy_eq]
    norm_num
  · rw [energy_multiSplittingGraph, hsqrt9, completeGraph_fin_three_energy_eq]
    norm_num
  · rw [vertexEnergy_shadowGraph, completeGraph_fin_three_vertexEnergy_eq]
  · rw [energy_shadowGraph, completeGraph_fin_three_energy_eq]
    norm_num

end Papers.arxiv_2603_19590
