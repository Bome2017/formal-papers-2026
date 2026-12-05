module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meher Chaitanya, Cameron Musco, Aristides
   Gionis, "CAST: Canonical Approximate Schur Tree for Approximate Cholesky on Graphs",
   arXiv:2609.09255 (v1), https://arxiv.org/abs/2609.09255v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ElectricalNetwork.TransferCurrent
public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

import Mathlib.Tactic.Positivity

/-!
# SDDM Systems, Schur Cliques, and the CAST-`ρ` Update

Formalizes the graph-Laplacian / SDDM preliminaries, factor-reuse cost model, product-conductance
Schur cliques, and the `CAST-ρ` expanded-clique contraction of *CAST: Canonical Approximate Schur
Tree for Approximate Cholesky on Graphs* (`arXiv:2609.09255v1`).

## Main declarations

- `ker_weightedLapMatrix_iff_const`, `exists_weightedLapMatrix_mulVec_eq_iff`, `IsSDDMatrix`,
  `isSDDMatrix_iff_exists_laplacian_add_diagonal`, `posDef_laplacianMatrix_add_diagonal_iff`,
  `weightedDegreeMatrix`, `pprMatrix`, `pprMatrix_eq_laplacian_add_damping`,
  `pprMatrix_isSDDMatrix_and_posDef`: connected Laplacian kernel and solvability, SDDM
  characterization, positive-definiteness criterion, and Personalized PageRank SDDM property.
- `totalReuseCost`, `amortizedReuseCost`, `amortizedReuseCost_eq_div_add`: factor-reuse cost model.
- `weightSum`, `productCliqueNetwork`, `mpEffectiveResistance_productCliqueNetwork`,
  `schurCliqueNetwork`, `schurCliqueLaplacian`, `schurCliqueLaplacian_eq_sum_lt`,
  `pivotStarNetwork`, `schurCliqueLaplacian_eq_star_schurComplement`,
  `mpEffectiveResistance_schurClique`: product-conductance cliques, series effective resistances,
  and exact star Schur elimination yielding `K_v`.
- `AuxVertex`, `auxTerminal`, `auxConductance`, `expandedCliqueWeight`, `castAtomMatrix`,
  `castUpdate`, `wustExpectation`, `wustTreeProb`: `CAST-ρ` expanded clique, contracted update,
  and WUST expectation / probability mass.

## Source correspondence

`Preprint.tex` (`arXiv:2609.09255v1`):
- `\label{sec:preliminaries}` (`§2, L246–289`): `ker_weightedLapMatrix_iff_const`,
  `exists_weightedLapMatrix_mulVec_eq_iff`, `IsSDDMatrix`,
  `isSDDMatrix_iff_exists_laplacian_add_diagonal`, `posDef_laplacianMatrix_add_diagonal_iff`,
  `weightedDegreeMatrix`, `pprMatrix`, `pprMatrix_eq_laplacian_add_damping`,
  `pprMatrix_isSDDMatrix_and_posDef`, `totalReuseCost`, `amortizedReuseCost`,
  `amortizedReuseCost_eq_div_add`.
- `\label{eqn:pivot_clique}` (`§2, L290–303`, `§3.1, L411–415`): `productCliqueNetwork`,
  `mpEffectiveResistance_productCliqueNetwork`, `schurCliqueNetwork`, `schurCliqueLaplacian`,
  `schurCliqueLaplacian_eq_sum_lt`, `pivotStarNetwork`,
  `schurCliqueLaplacian_eq_star_schurComplement`, `mpEffectiveResistance_schurClique`.
- `\label{sec:cast-update}`, `\label{eqn:cast-update}`
  (`§3.1, L354–406`): `AuxVertex`, `auxTerminal`, `auxConductance`, `sum_auxConductance_block`,
  `weightSum_auxConductance`, `expandedCliqueWeight`, `resistorNetworkOfWeight_expandedClique_eq`,
  `castAtomMatrix`, `castAtomConductance_eq`, `castUpdate`, `castUpdate_eq_filter_diff_terminal`,
  `wustExpectation`, `wustTreeProb`, `sum_wustTreeProb_eq_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_09255

open Matrix SimpleGraph ElectricalNetwork
open scoped MatrixOrder BigOperators

/-! ### 1. Graph Laplacians, SDDM Matrices, and Personalized PageRank -/

section SDDM

variable {V : Type*} [Fintype V]

/-- On a connected weighted graph `(G, w)` with positive edge weights, a vector lies in the kernel
of `G.weightedLapMatrix w` if and only if it is constant on `V`. -/
theorem ker_weightedLapMatrix_iff_const {G : SimpleGraph V} (hG : G.Connected) {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeSet, 0 < w e) (x : V → ℝ) :
    (G.weightedLapMatrix w).mulVec x = 0 ↔ ∃ c : ℝ, x = Function.const V c := by
  classical
  have hw0 : ∀ e ∈ G.edgeSet, 0 ≤ w e := fun e he ↦ (hw e he).le
  have hconnN : (G.resistorNetworkOfWeight w).Connected :=
    (connected_resistorNetworkOfWeight_iff G hw).mpr hG
  rw [← laplacianMatrix_resistorNetworkOfWeight_eq_weightedLapMatrix hw0,
    ResistorNetwork.laplacianMatrix_mulVec_eq_netCurrent]
  have hzero : ((G.resistorNetworkOfWeight w).netCurrent x = 0) ↔
      (∀ u : V, (G.resistorNetworkOfWeight w).netCurrent x u = 0) :=
    ⟨fun h u ↦ congrFun h u, funext⟩
  rw [hzero, ResistorNetwork.netCurrent_eq_zero_iff_const_of_connected hconnN x]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, funext hc⟩, fun ⟨c, hc⟩ ↦ ⟨c, fun u ↦ congrFun hc u⟩⟩

/-- On a connected weighted graph `(G, w)` with positive edge weights, the linear system
`(G.weightedLapMatrix w) x = b` is solvable if and only if `b` sums to zero (`b ⊥ 1`). -/
theorem exists_weightedLapMatrix_mulVec_eq_iff {G : SimpleGraph V} (hG : G.Connected)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) (b : V → ℝ) :
    (∃ x : V → ℝ, (G.weightedLapMatrix w).mulVec x = b) ↔ ∑ v : V, b v = 0 := by
  classical
  have hw0 : ∀ e ∈ G.edgeSet, 0 ≤ w e := fun e he ↦ (hw e he).le
  have hconnN : (G.resistorNetworkOfWeight w).Connected :=
    (connected_resistorNetworkOfWeight_iff G hw).mpr hG
  rw [← laplacianMatrix_resistorNetworkOfWeight_eq_weightedLapMatrix hw0]
  simp_rw [ResistorNetwork.laplacianMatrix_mulVec_eq_netCurrent, funext_iff]
  rw [ResistorNetwork.exists_netCurrent_eq_iff]
  refine ⟨fun h ↦ ?_, fun hb ψ hψ ↦ ?_⟩
  · simpa using h (fun _ ↦ 1) (ResistorNetwork.netCurrent_const _ 1)
  · obtain ⟨c, hc⟩ := (ResistorNetwork.netCurrent_eq_zero_iff_const_of_connected hconnN ψ).mp hψ
    simp_rw [hc, ← Finset.mul_sum, hb, mul_zero]

variable [DecidableEq V]

/-- Symmetric diagonally dominant Z-matrix: symmetric, nonnegative on the diagonal, nonpositive off
the diagonal, and weakly row diagonally dominant `A_{ii} ≥ ∑_{j ≠ i} |A_{ij}|`. -/
def IsSDDMatrix (A : Matrix V V ℝ) : Prop :=
  A.IsSymm ∧ (∀ i : V, 0 ≤ A i i) ∧ (∀ i j : V, i ≠ j → A i j ≤ 0) ∧ A.IsRowDiagDominant

theorem isSDDMatrix_def (A : Matrix V V ℝ) :
    IsSDDMatrix A ↔
      A.IsSymm ∧ (∀ i : V, 0 ≤ A i i) ∧ (∀ i j : V, i ≠ j → A i j ≤ 0) ∧ A.IsRowDiagDominant := by
  rw [IsSDDMatrix]

/-- Decomposition equivalence: `A` satisfies `IsSDDMatrix A` if and only if
`A = N.laplacianMatrix + diagonal γ` for a finite resistor network `N` and `γ ≥ 0`. -/
theorem isSDDMatrix_iff_exists_laplacian_add_diagonal (A : Matrix V V ℝ) :
    IsSDDMatrix A ↔
      ∃ (N : ResistorNetwork V) (γ : V → ℝ),
        (∀ i : V, 0 ≤ γ i) ∧ A = N.laplacianMatrix + Matrix.diagonal γ := by
  refine ⟨fun ⟨hsym, hdiag, hoff, hdom⟩ ↦ ?_, fun ⟨N, γ, hγ, hA⟩ ↦ ?_⟩
  · let N : ResistorNetwork V :=
      { conductance := fun i j ↦ if i = j then 0 else -A i j
        conductance_nonneg := fun i j ↦ by
          by_cases hij : i = j
          · simp only [hij, ↓reduceIte, le_refl]
          · simp only [hij, ↓reduceIte, Left.nonneg_neg_iff]; exact hoff i j hij
        conductance_symm := fun i j ↦ by
          by_cases hij : i = j
          · subst hij; rfl
          · have hji : j ≠ i := Ne.symm hij
            simp only [hij, hji, ↓reduceIte, hsym.apply i j]
        conductance_self := fun i ↦ by simp only [↓reduceIte] }
    let γ : V → ℝ := fun i ↦ A i i + ∑ j ∈ Finset.univ.erase i, A i j
    have hsum_norm : ∀ i : V, A.offDiagRowSum i = -∑ j ∈ Finset.univ.erase i, A i j := fun i ↦ by
      rw [Matrix.offDiagRowSum_def, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      exact Real.norm_of_nonpos (hoff i j (Finset.ne_of_mem_erase hj).symm)
    have hγ : ∀ i : V, 0 ≤ γ i := fun i ↦ by
      have hd : A.offDiagRowSum i ≤ A i i := by
        simpa [Real.norm_of_nonneg (hdiag i)] using hdom i
      linarith [hsum_norm i]
    refine ⟨N, γ, hγ, ?_⟩
    ext i j
    rw [Matrix.add_apply, ResistorNetwork.laplacianMatrix_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, γ]
      have hsum : ∑ k : V, N.conductance i k = -∑ k ∈ Finset.univ.erase i, A i k := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), N.conductance_self, zero_add,
          ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hik : i ≠ k := (Finset.ne_of_mem_erase hk).symm
        change (if i = k then (0 : ℝ) else -A i k) = -A i k
        simp only [hik, ↓reduceIte]
      rw [hsum]; ring
    · simp only [hij, ↓reduceIte, add_zero]
      have hNij : N.conductance i j = -A i j := by
        change (if i = j then (0 : ℝ) else -A i j) = -A i j
        simp only [hij, ↓reduceIte]
      rw [hNij, neg_neg]
  · subst hA
    have hsym : (N.laplacianMatrix + Matrix.diagonal γ).IsSymm := by
      have h1 : N.laplacianMatrix.IsSymm := by
        rw [Matrix.IsSymm]
        simpa [Matrix.IsHermitian] using N.isHermitian_laplacianMatrix
      exact h1.add (Matrix.isSymm_diagonal γ)
    have hoff : ∀ i j : V, i ≠ j → (N.laplacianMatrix + Matrix.diagonal γ) i j ≤ 0 :=
      fun i j hij ↦ by
        rw [Matrix.add_apply, ResistorNetwork.laplacianMatrix_apply, Matrix.diagonal_apply]
        simp only [hij, ↓reduceIte, add_zero, Left.neg_nonpos_iff]
        exact N.conductance_nonneg i j
    have hoff_sum : ∀ i : V,
        (N.laplacianMatrix + Matrix.diagonal γ).offDiagRowSum i =
          ∑ j : V, N.conductance i j := fun i ↦ by
      rw [Matrix.offDiagRowSum_def, ← Finset.add_sum_erase _ (fun j ↦ N.conductance i j)
        (Finset.mem_univ i), N.conductance_self, zero_add]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      rw [Matrix.add_apply, ResistorNetwork.laplacianMatrix_apply, Matrix.diagonal_apply]
      simp only [hij, ↓reduceIte, add_zero, norm_neg,
        Real.norm_of_nonneg (N.conductance_nonneg i j)]
    have hdiag : ∀ i : V, 0 ≤ (N.laplacianMatrix + Matrix.diagonal γ) i i := fun i ↦ by
      rw [Matrix.add_apply, ResistorNetwork.laplacianMatrix_apply, Matrix.diagonal_apply]
      simp only [↓reduceIte]
      exact add_nonneg (Finset.sum_nonneg fun j _ ↦ N.conductance_nonneg i j) (hγ i)
    refine ⟨hsym, hdiag, hoff, fun i ↦ ?_⟩
    rw [hoff_sum i, Real.norm_of_nonneg (hdiag i), Matrix.add_apply,
      ResistorNetwork.laplacianMatrix_apply, Matrix.diagonal_apply]
    simp only [↓reduceIte, le_add_iff_nonneg_right]
    exact hγ i

/-- Componentwise positive-definiteness criterion for SDDM matrices:
`N.laplacianMatrix + diagonal γ` (`γ ≥ 0`) is positive definite if and only if every vertex `u` can
reach in `N.supportGraph` some vertex `v` with `0 < γ v`. -/
theorem posDef_laplacianMatrix_add_diagonal_iff (N : ResistorNetwork V) {γ : V → ℝ}
    (hγ : ∀ i : V, 0 ≤ γ i) :
    (N.laplacianMatrix + Matrix.diagonal γ).PosDef ↔
      ∀ u : V, ∃ v : V, N.supportGraph.Reachable u v ∧ 0 < γ v := by
  let A := N.laplacianMatrix + Matrix.diagonal γ
  have hdiag_herm : (Matrix.diagonal γ).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.diagonal_apply]
    by_cases h : j = i
    · subst h; rfl
    · have h' : i ≠ j := Ne.symm h
      simp only [h, h', ↓reduceIte]
  have hAherm : A.IsHermitian := N.isHermitian_laplacianMatrix.add hdiag_herm
  have hquad : ∀ x : V → ℝ,
      x ⬝ᵥ A.mulVec x = N.dirichletEnergy x + ∑ i : V, γ i * (x i) ^ 2 := fun x ↦ by
    rw [Matrix.add_mulVec, dotProduct_add, N.dotProduct_laplacianMatrix_mulVec]
    congr 1
    simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  refine ⟨fun hpd u ↦ ?_, fun hcomp ↦ ?_⟩
  · by_contra hno
    have hno' : ∀ v : V, N.supportGraph.Reachable u v → γ v ≤ 0 := fun v hv ↦
      le_of_not_gt fun hpos ↦ hno ⟨v, hv, hpos⟩
    let x : V → ℝ := fun w ↦
      @ite ℝ (N.supportGraph.Reachable u w) (Classical.propDecidable _) 1 0
    have hx_ne : x ≠ 0 := fun h0 ↦ by
      have hu : x u = 1 := by classical simp [x]
      have hu0 : x u = 0 := congrFun h0 u
      linarith
    have hxpos : 0 < x ⬝ᵥ A.mulVec x := by
      simpa using hpd.dotProduct_mulVec_pos hx_ne
    have hE0 : N.dirichletEnergy x = 0 := by
      refine (N.dirichletEnergy_eq_zero_iff_forall_adj x).mpr fun a b hab ↦ ?_
      have hadj : N.supportGraph.Adj a b := (N.supportGraph_adj a b).mpr hab
      have hr_iff : N.supportGraph.Reachable u a ↔ N.supportGraph.Reachable u b :=
        ⟨fun h ↦ h.trans hadj.reachable, fun h ↦ h.trans hadj.symm.reachable⟩
      classical
      by_cases ha : N.supportGraph.Reachable u a
      · have hb : N.supportGraph.Reachable u b := hr_iff.mp ha
        simp [x, ha, hb]
      · have hb : ¬ N.supportGraph.Reachable u b := mt hr_iff.mpr ha
        simp [x, ha, hb]
    have hγ0 : ∑ i : V, γ i * (x i) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hr : N.supportGraph.Reachable u i
      · have hγi0 : γ i = 0 := le_antisymm (hno' i hr) (hγ i)
        rw [hγi0, zero_mul]
      · have hxi0 : x i = 0 := by classical simp [x, hr]
        rw [hxi0]; ring
    linarith [hquad x]
  · refine Matrix.PosDef.of_dotProduct_mulVec_pos hAherm fun x hx ↦ ?_
    rw [star_trivial, hquad x]
    have hE_nn : 0 ≤ N.dirichletEnergy x := N.dirichletEnergy_nonneg x
    have hsum_nn : 0 ≤ ∑ i : V, γ i * (x i) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hγ i) (sq_nonneg _)
    obtain ⟨u, hu⟩ : ∃ u : V, x u ≠ 0 := Function.ne_iff.mp hx
    obtain ⟨v, huv, hγv⟩ := hcomp u
    by_cases hxv : x v = 0
    · have hEnz : N.dirichletEnergy x ≠ 0 := fun h0 ↦ by
        have heq := (N.dirichletEnergy_eq_zero_iff_forall_reachable x).mp h0 u v huv
        exact hu (heq.trans hxv)
      have hEpos : 0 < N.dirichletEnergy x := lt_of_le_of_ne hE_nn hEnz.symm
      linarith
    · have hterm_pos : 0 < γ v * (x v) ^ 2 := mul_pos hγv (sq_pos_of_ne_zero hxv)
      have hsum_pos : 0 < ∑ i : V, γ i * (x i) ^ 2 :=
        lt_of_lt_of_le hterm_pos (Finset.single_le_sum
          (fun i _ ↦ mul_nonneg (hγ i) (sq_nonneg _)) (Finset.mem_univ v))
      linarith

/-- Degree matrix `D = diag(W 1)` of a weighted adjacency matrix `W`. -/
def weightedDegreeMatrix (W : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.diagonal fun i ↦ ∑ j : V, W i j

theorem weightedDegreeMatrix_def (W : Matrix V V ℝ) :
    weightedDegreeMatrix W = Matrix.diagonal fun i ↦ ∑ j : V, W i j := by
  rw [weightedDegreeMatrix]

/-- Personalized PageRank coefficient matrix `D - α W` with damping parameter `α : ℝ`. -/
def pprMatrix (W : Matrix V V ℝ) (α : ℝ) : Matrix V V ℝ :=
  weightedDegreeMatrix W - α • W

theorem pprMatrix_def (W : Matrix V V ℝ) (α : ℝ) :
    pprMatrix W α = weightedDegreeMatrix W - α • W := by
  rw [pprMatrix]

/-- Algebraic decomposition `D - α W = α (D - W) + (1 - α) D` into scaled Laplacian plus damping. -/
theorem pprMatrix_eq_laplacian_add_damping (W : Matrix V V ℝ) (α : ℝ) :
    pprMatrix W α = α • (weightedDegreeMatrix W - W) + (1 - α) • weightedDegreeMatrix W := by
  ext i j
  simp only [pprMatrix_def, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- For symmetric nonnegative `W` and damping `α ∈ (0, 1)`, `D - α W` satisfies `IsSDDMatrix`, and
is positive definite whenever every vertex has strictly positive weighted degree. -/
theorem pprMatrix_isSDDMatrix_and_posDef {W : Matrix V V ℝ} (hWsym : W.IsSymm)
    (hWnn : ∀ i j : V, 0 ≤ W i j) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IsSDDMatrix (pprMatrix W α) ∧
      ((∀ i : V, 0 < ∑ j : V, W i j) → (pprMatrix W α).PosDef) := by
  have hsym : (pprMatrix W α).IsSymm :=
    (Matrix.isSymm_diagonal _).sub (hWsym.smul α)
  have hoff : ∀ i j : V, i ≠ j → pprMatrix W α i j ≤ 0 := fun i j hij ↦ by
    simp only [pprMatrix_def, weightedDegreeMatrix_def, Matrix.sub_apply, Matrix.diagonal_apply,
      hij, ↓reduceIte, Matrix.smul_apply, smul_eq_mul, zero_sub, Left.neg_nonpos_iff]
    exact mul_nonneg hα0.le (hWnn i j)
  have hmargin : ∀ i : V,
      pprMatrix W α i i - (pprMatrix W α).offDiagRowSum i =
        (1 - α) * ∑ j : V, W i j := fun i ↦ by
    rw [Matrix.offDiagRowSum_def]
    have hoff_eq : ∑ j ∈ Finset.univ.erase i, ‖pprMatrix W α i j‖ =
        α * ∑ j ∈ Finset.univ.erase i, W i j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      simp only [pprMatrix_def, weightedDegreeMatrix_def, Matrix.sub_apply, Matrix.diagonal_apply,
        hij, ↓reduceIte, Matrix.smul_apply, smul_eq_mul, zero_sub, norm_neg,
        Real.norm_of_nonneg (mul_nonneg hα0.le (hWnn i j))]
    have hdiag_eq : pprMatrix W α i i =
        (∑ j ∈ Finset.univ.erase i, W i j) + (1 - α) * W i i := by
      simp only [pprMatrix_def, weightedDegreeMatrix_def, Matrix.sub_apply, Matrix.diagonal_apply,
        ↓reduceIte, Matrix.smul_apply, smul_eq_mul]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      ring
    have hsplit : ∑ j : V, W i j = W i i + ∑ j ∈ Finset.univ.erase i, W i j :=
      (Finset.add_sum_erase Finset.univ (fun j ↦ W i j) (Finset.mem_univ i)).symm
    rw [hoff_eq, hdiag_eq, hsplit]; ring
  have hdiag : ∀ i : V, 0 ≤ pprMatrix W α i i := fun i ↦ by
    have h1 : 0 ≤ (pprMatrix W α).offDiagRowSum i := Matrix.offDiagRowSum_nonneg _ i
    have h2 : 0 ≤ (1 - α) * ∑ j : V, W i j :=
      mul_nonneg (by linarith) (Finset.sum_nonneg fun j _ ↦ hWnn i j)
    linarith [hmargin i]
  have hdom : (pprMatrix W α).IsRowDiagDominant := fun i ↦ by
    rw [Real.norm_of_nonneg (hdiag i)]
    have h2 : 0 ≤ (1 - α) * ∑ j : V, W i j :=
      mul_nonneg (by linarith) (Finset.sum_nonneg fun j _ ↦ hWnn i j)
    linarith [hmargin i]
  refine ⟨⟨hsym, hdiag, hoff, hdom⟩, fun hdeg ↦ ?_⟩
  have hstrict : (pprMatrix W α).IsStrictlyRowDiagDominant := fun i ↦ by
    have hpos_m : 0 < pprMatrix W α i i - (pprMatrix W α).offDiagRowSum i := by
      rw [hmargin i]; exact mul_pos (by linarith) (hdeg i)
    rw [Real.norm_of_nonneg (hdiag i)]; linarith
  have hherm : (pprMatrix W α).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hsym
  exact hherm.posDef_of_isStrictlyRowDiagDominant (fun i ↦ by simpa using hdiag i) hstrict

end SDDM

/-! ### 2. Factor-Reuse Cost Model -/

section FactorReuse

/-- Total workload cost `T_q^{total} = tBuild + q * tSolve` across `q` linear-system queries. -/
def totalReuseCost (tBuild tSolve : ℝ) (q : ℕ) : ℝ :=
  tBuild + (q : ℝ) * tSolve

theorem totalReuseCost_def (tBuild tSolve : ℝ) (q : ℕ) :
    totalReuseCost tBuild tSolve q = tBuild + (q : ℝ) * tSolve := by
  rw [totalReuseCost]

/-- Amortized per-query cost `T_q^{amort} = totalReuseCost tBuild tSolve q / q`. -/
noncomputable def amortizedReuseCost (tBuild tSolve : ℝ) (q : ℕ) : ℝ :=
  totalReuseCost tBuild tSolve q / (q : ℝ)

theorem amortizedReuseCost_def (tBuild tSolve : ℝ) (q : ℕ) :
    amortizedReuseCost tBuild tSolve q = totalReuseCost tBuild tSolve q / (q : ℝ) := by
  rw [amortizedReuseCost]

/-- For `1 ≤ q`, `amortizedReuseCost tBuild tSolve q = tBuild / q + tSolve`. -/
theorem amortizedReuseCost_eq_div_add (tBuild tSolve : ℝ) {q : ℕ} (hq : 1 ≤ q) :
    amortizedReuseCost tBuild tSolve q = tBuild / (q : ℝ) + tSolve := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [amortizedReuseCost_def, totalReuseCost_def, add_div, mul_div_cancel_left₀ _ hq0]

/-- One-shot (`q = 1`) amortized cost equals `tBuild + tSolve`. -/
@[simp]
theorem amortizedReuseCost_one (tBuild tSolve : ℝ) :
    amortizedReuseCost tBuild tSolve 1 = tBuild + tSolve := by
  rw [amortizedReuseCost_eq_div_add tBuild tSolve le_rfl, Nat.cast_one, div_one]

end FactorReuse

/-! ### 3. Product-Conductance Cliques, Star Elimination, and Schur Cliques -/

section SchurClique

variable {ι : Type*} [Fintype ι]

/-- Total weight `∑ i, θ i` of a finite vertex weight vector `θ : ι → ℝ`. -/
def weightSum (θ : ι → ℝ) : ℝ := ∑ i : ι, θ i

theorem weightSum_def (θ : ι → ℝ) : weightSum θ = ∑ i : ι, θ i := by
  rw [weightSum]

/-- On a nonempty finite type, strictly positive vertex weights have strictly positive sum. -/
theorem weightSum_pos [Nonempty ι] {θ : ι → ℝ} (hθ : ∀ i : ι, 0 < θ i) : 0 < weightSum θ :=
  Finset.sum_pos (fun i _ ↦ hθ i) Finset.univ_nonempty

variable [DecidableEq ι]

/-- Product-conductance complete resistor network on `ι` with off-diagonal conductances
`θ i * θ j / weightSum θ` for `i ≠ j` (clamped nonnegatively outside `θ > 0`). -/
noncomputable def productCliqueNetwork (θ : ι → ℝ) : ResistorNetwork ι where
  conductance i j := if i = j then 0 else max 0 (θ i * θ j / weightSum θ)
  conductance_nonneg i j := by
    by_cases h : i = j
    · simp only [h, ↓reduceIte, le_refl]
    · simp only [h, ↓reduceIte]; exact le_max_left 0 _
  conductance_symm i j := by
    by_cases h : i = j
    · subst h; rfl
    · have h' : j ≠ i := Ne.symm h
      simp only [h, h', ↓reduceIte, mul_comm (θ i) (θ j)]
  conductance_self i := by simp only [↓reduceIte]

/-- For strictly positive vertex weights `θ`, off-diagonal conductances of `productCliqueNetwork θ`
equal `θ i * θ j / weightSum θ`. -/
theorem productCliqueNetwork_conductance_of_ne {θ : ι → ℝ} (hθ : ∀ i : ι, 0 < θ i)
    {i j : ι} (hij : i ≠ j) :
    (productCliqueNetwork θ).conductance i j = θ i * θ j / weightSum θ := by
  have : Nonempty ι := ⟨i⟩
  have hpos : 0 ≤ θ i * θ j / weightSum θ :=
    div_nonneg (mul_nonneg (hθ i).le (hθ j).le) (weightSum_pos hθ).le
  change (if i = j then 0 else max 0 (θ i * θ j / weightSum θ)) = _
  simp only [hij, ↓reduceIte, max_eq_right hpos]

/-- For `θ > 0` on a nonempty finite type `ι`, the support graph of `productCliqueNetwork θ` is the
complete graph `⊤`. -/
theorem supportGraph_productCliqueNetwork [Nonempty ι] {θ : ι → ℝ} (hθ : ∀ i : ι, 0 < θ i) :
    (productCliqueNetwork θ).supportGraph = (⊤ : SimpleGraph ι) := by
  ext i j
  rw [ResistorNetwork.supportGraph_adj, SimpleGraph.top_adj]
  by_cases hij : i = j
  · subst hij; simp [ResistorNetwork.conductance_self]
  · rw [productCliqueNetwork_conductance_of_ne hθ hij]
    exact iff_of_true (div_pos (mul_pos (hθ i) (hθ j)) (weightSum_pos hθ)) hij

/-- For `θ > 0` on a nonempty finite type `ι`, `productCliqueNetwork θ` is connected. -/
theorem connected_productCliqueNetwork [Nonempty ι] {θ : ι → ℝ} (hθ : ∀ i : ι, 0 < θ i) :
    (productCliqueNetwork θ).Connected := by
  rw [ResistorNetwork.connected_iff, supportGraph_productCliqueNetwork hθ]
  exact SimpleGraph.connected_top

/-- Series effective resistance of a product-conductance complete clique: for `u ≠ v` and `θ > 0`,
`(productCliqueNetwork θ).mpEffectiveResistance u v = 1 / θ u + 1 / θ v`. -/
theorem mpEffectiveResistance_productCliqueNetwork {θ : ι → ℝ} (hθ : ∀ i : ι, 0 < θ i)
    {u v : ι} (huv : u ≠ v) :
    (productCliqueNetwork θ).mpEffectiveResistance u v = 1 / θ u + 1 / θ v := by
  have : Nonempty ι := ⟨u⟩
  let N := productCliqueNetwork θ
  have hconn : N.Connected := connected_productCliqueNetwork hθ
  have hΘpos : 0 < weightSum θ := weightSum_pos hθ
  let φ : ι → ℝ := fun z ↦ if z = u then 1 / θ u else if z = v then -(1 / θ v) else 0
  have hterm : ∀ z : ι, θ z * φ z = unitDemand u v z := fun z ↦ by
    rw [unitDemand_def]
    by_cases hzu : z = u
    · subst hzu
      simp only [φ, huv, ↓reduceIte, sub_zero]
      field_simp [(hθ z).ne']
    · by_cases hzv : z = v
      · subst hzv
        simp only [φ, hzu, ↓reduceIte, zero_sub]
        field_simp [(hθ z).ne']
      · simp only [φ, hzu, hzv, ↓reduceIte, mul_zero, sub_self]
  have hsum_θφ : ∑ z : ι, θ z * φ z = 0 := by
    simp_rw [hterm]
    exact sum_unitDemand u v
  have hpot : N.IsUnitPotential u v φ := fun x ↦ by
    rw [ResistorNetwork.netCurrent_apply]
    have hcalc : ∑ y : ι, N.conductance x y * (φ x - φ y) =
        ∑ y ∈ Finset.univ.erase x, (θ x * θ y / weightSum θ) * (φ x - φ y) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), N.conductance_self, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      rw [productCliqueNetwork_conductance_of_ne hθ (Finset.ne_of_mem_erase hy).symm]
    rw [hcalc]
    have hexp : ∑ y ∈ Finset.univ.erase x, (θ x * θ y / weightSum θ) * (φ x - φ y) =
        (θ x / weightSum θ) *
          (φ x * ∑ y ∈ Finset.univ.erase x, θ y - ∑ y ∈ Finset.univ.erase x, θ y * φ y) := by
      have h1 : ∀ y : ι, (θ x * θ y / weightSum θ) * (φ x - φ y) =
          (θ x / weightSum θ) * (φ x * θ y - θ y * φ y) := fun y ↦ by ring
      simp_rw [h1, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have herase1 : ∑ y ∈ Finset.univ.erase x, θ y = weightSum θ - θ x :=
      eq_sub_of_add_eq' (Finset.add_sum_erase Finset.univ θ (Finset.mem_univ x))
    have herase2 : ∑ y ∈ Finset.univ.erase x, θ y * φ y = -(θ x * φ x) := by
      have h := Finset.add_sum_erase Finset.univ (fun y ↦ θ y * φ y) (Finset.mem_univ x)
      linarith [hsum_θφ]
    rw [hexp, herase1, herase2]
    have hsimp : (θ x / weightSum θ) * (φ x * (weightSum θ - θ x) - -(θ x * φ x)) = θ x * φ x := by
      have : φ x * (weightSum θ - θ x) - -(θ x * φ x) = φ x * weightSum θ := by ring
      rw [this]
      field_simp [hΘpos.ne']
    rw [hsimp, hterm x]
  rw [N.mpEffectiveResistance_eq_effectiveResistance_of_connected hconn,
    N.effectiveResistance_eq_of_isUnitPotential hpot]
  have hφu : φ u = 1 / θ u := by simp only [φ, ↓reduceIte]
  have hφv : φ v = -(1 / θ v) := by simp only [φ, huv.symm, ↓reduceIte]
  rw [hφu, hφv, sub_neg_eq_add]

/-- Pivot Schur-clique resistor network on `Fin d` with incident star conductances `a : Fin d → ℝ`.
-/
noncomputable def schurCliqueNetwork {d : ℕ} (a : Fin d → ℝ) : ResistorNetwork (Fin d) :=
  productCliqueNetwork a

/-- Pivot Schur-clique Laplacian `K_v` on `Fin d`. -/
noncomputable def schurCliqueLaplacian {d : ℕ} (a : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (schurCliqueNetwork a).laplacianMatrix

theorem schurCliqueLaplacian_def {d : ℕ} (a : Fin d → ℝ) :
    schurCliqueLaplacian a = (schurCliqueNetwork a).laplacianMatrix := by
  rw [schurCliqueLaplacian]

/-- Explicit rank-one sum expansion `K_v = ∑_{i < j} (a_i a_j / a) • (e_i - e_j)(e_i - e_j)ᵀ`. -/
theorem schurCliqueLaplacian_eq_sum_lt {d : ℕ} {a : Fin d → ℝ} (ha : ∀ i : Fin d, 0 < a i) :
    schurCliqueLaplacian a =
      ∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 < p.2),
        (a p.1 * a p.2 / weightSum a) • rankOnePair p.1 p.2 := by
  rw [schurCliqueLaplacian_def, ResistorNetwork.laplacianMatrix_eq_sum_rankOnePair]
  ext r s
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  have hpair :
      (∑ i : Fin d, ∑ j : Fin d,
          (schurCliqueNetwork a).conductance i j * rankOnePair i j r s) =
        2 * ∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 < p.2),
          (a p.1 * a p.2 / weightSum a) * rankOnePair p.1 p.2 r s := by
    rw [← Finset.sum_product']
    let f : Fin d × Fin d → ℝ := fun p ↦
      (schurCliqueNetwork a).conductance p.1 p.2 * rankOnePair p.1 p.2 r s
    let S_lt := Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 < p.2)
    let S_gt := Finset.univ.filter (fun p : Fin d × Fin d ↦ p.2 < p.1)
    let S_eq := Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 = p.2)
    have huniv : (Finset.univ ×ˢ Finset.univ : Finset (Fin d × Fin d)) =
        S_lt ∪ (S_gt ∪ S_eq) := by
      ext p
      simp only [Finset.mem_product, Finset.mem_univ, and_self, Finset.mem_union,
        Finset.mem_filter, S_lt, S_gt, S_eq, true_and, true_iff]
      rcases lt_trichotomy p.1 p.2 with h1 | h2 | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inr h2)
      · exact Or.inr (Or.inl h3)
    have hdisj1 : Disjoint S_lt (S_gt ∪ S_eq) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_union, Finset.mem_filter, S_lt, S_gt, S_eq] at hp1 hp2
      rcases hp2 with ⟨_, hgt⟩ | ⟨_, heq⟩
      · exact lt_asymm hp1.2 hgt
      · exact hp1.2.ne heq
    have hdisj2 : Disjoint S_gt S_eq := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_filter, S_gt, S_eq] at hp1 hp2
      exact hp1.2.ne hp2.2.symm
    change ∑ p ∈ Finset.univ ×ˢ Finset.univ, f p = _
    rw [huniv, Finset.sum_union hdisj1, Finset.sum_union hdisj2]
    have h0 : ∑ p ∈ S_eq, f p = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have heq : p.1 = p.2 := (Finset.mem_filter.mp hp).2
      simp [f, heq]
    have hswap : ∑ p ∈ S_gt, f p = ∑ p ∈ S_lt, f p := by
      refine Finset.sum_bij (fun p _ ↦ (p.2, p.1))
        (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
        (fun p₁ _ p₂ _ h ↦ Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
        (fun q hq ↦ ⟨(q.2, q.1),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩, rfl⟩)
        (fun p _ ↦ ?_)
      simp only [f, (schurCliqueNetwork a).conductance_symm p.1 p.2, rankOnePair_symm p.1 p.2]
    have hlt_eq : ∑ p ∈ S_lt, f p =
        ∑ p ∈ S_lt, (a p.1 * a p.2 / weightSum a) * rankOnePair p.1 p.2 r s := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2.ne
      change (productCliqueNetwork a).conductance p.1 p.2 * rankOnePair p.1 p.2 r s = _
      rw [productCliqueNetwork_conductance_of_ne ha hne]
    rw [h0, add_zero, hswap, hlt_eq]; ring
  linarith

/-- Star resistor network on `Unit ⊕ Fin d` joining center `Sum.inl ()` to each leaf `Sum.inr i`
with conductance `max 0 (a i)`. -/
noncomputable def pivotStarNetwork {d : ℕ} (a : Fin d → ℝ) : ResistorNetwork (Unit ⊕ Fin d) where
  conductance
    | Sum.inl (), Sum.inl () => 0
    | Sum.inl (), Sum.inr j => max 0 (a j)
    | Sum.inr i, Sum.inl () => max 0 (a i)
    | Sum.inr _, Sum.inr _ => 0
  conductance_nonneg x y := by
    cases x <;> cases y <;> simp
  conductance_symm x y := by
    cases x <;> cases y <;> rfl
  conductance_self x := by
    cases x <;> rfl

/-- Exact Gaussian/Schur elimination of the center `Sum.inl ()` from `(pivotStarNetwork a)` yields
`schurCliqueLaplacian a`: `L_{UU} - L_{Uv} * L_{vv}⁻¹ * L_{vU} = K_v`. -/
theorem schurCliqueLaplacian_eq_star_schurComplement {d : ℕ} (hd : 1 ≤ d)
    {a : Fin d → ℝ} (ha : ∀ i : Fin d, 0 < a i) :
    let L := (pivotStarNetwork a).laplacianMatrix
    let L_vv : Matrix Unit Unit ℝ := L.submatrix Sum.inl Sum.inl
    let L_vU : Matrix Unit (Fin d) ℝ := L.submatrix Sum.inl Sum.inr
    let L_Uv : Matrix (Fin d) Unit ℝ := L.submatrix Sum.inr Sum.inl
    let L_UU : Matrix (Fin d) (Fin d) ℝ := L.submatrix Sum.inr Sum.inr
    L_UU - L_Uv * L_vv⁻¹ * L_vU = schurCliqueLaplacian a := by
  intro L L_vv L_vU L_Uv L_UU
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have ha_pos : 0 < weightSum a := weightSum_pos ha
  have hLvv_val : (pivotStarNetwork a).laplacianMatrix (Sum.inl ()) (Sum.inl ()) = weightSum a := by
    rw [ResistorNetwork.laplacianMatrix_apply]
    simp only [↓reduceIte, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]
    have h0 : (pivotStarNetwork a).conductance (Sum.inl ()) (Sum.inl ()) = 0 := rfl
    rw [h0, zero_add, weightSum_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change max 0 (a j) = a j
    exact max_eq_right (ha j).le
  have hLvv_inv : L_vv⁻¹ () () = (weightSum a)⁻¹ := by
    have hdet : L_vv.det = weightSum a := by
      rw [Matrix.det_unique]
      exact hLvv_val
    have hisu : IsUnit L_vv.det := hdet ▸ ha_pos.ne'.isUnit
    have hmul := congrFun (congrFun (L_vv.mul_nonsing_inv hisu) ()) ()
    simp only [Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton, Matrix.one_apply_eq]
      at hmul
    have h0 : L_vv () () = weightSum a := hLvv_val
    rw [h0] at hmul
    exact eq_inv_of_mul_eq_one_right hmul
  ext i j
  have hLUU : L_UU i j = if i = j then a i else 0 := by
    rw [show L_UU i j = (pivotStarNetwork a).laplacianMatrix (Sum.inr i) (Sum.inr j) from rfl,
      ResistorNetwork.laplacianMatrix_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]
      have h1 : (pivotStarNetwork a).conductance (Sum.inr i) (Sum.inl ()) = a i :=
        max_eq_right (ha i).le
      have h2 : ∑ x : Fin d, (pivotStarNetwork a).conductance (Sum.inr i) (Sum.inr x) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ rfl
      rw [h1, h2, add_zero]
    · have hne : Sum.inr i ≠ (Sum.inr j : Unit ⊕ Fin d) := fun h ↦ hij (Sum.inr.inj h)
      simp only [hne, hij, ↓reduceIte]
      change -(0 : ℝ) = 0; ring
  have hLUv : L_Uv i () = -a i := by
    rw [show L_Uv i () = (pivotStarNetwork a).laplacianMatrix (Sum.inr i) (Sum.inl ()) from rfl,
      ResistorNetwork.laplacianMatrix_apply]
    simp only [reduceCtorEq, ↓reduceIte]
    change -max 0 (a i) = -a i
    rw [max_eq_right (ha i).le]
  have hLvU : L_vU () j = -a j := by
    rw [show L_vU () j = (pivotStarNetwork a).laplacianMatrix (Sum.inl ()) (Sum.inr j) from rfl,
      ResistorNetwork.laplacianMatrix_apply]
    simp only [reduceCtorEq, ↓reduceIte]
    change -max 0 (a j) = -a j
    rw [max_eq_right (ha j).le]
  have hprod : (L_Uv * L_vv⁻¹ * L_vU) i j = a i * a j / weightSum a := by
    simp only [Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton, hLUv, hLvv_inv, hLvU,
      div_eq_mul_inv]
    ring
  rw [Matrix.sub_apply, hLUU, hprod, schurCliqueLaplacian_def,
    ResistorNetwork.laplacianMatrix_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    have hsum : ∑ k : Fin d, (schurCliqueNetwork a).conductance i k =
        a i - a i * a i / weightSum a := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        (schurCliqueNetwork a).conductance_self, zero_add]
      have herase : ∑ k ∈ Finset.univ.erase i, (schurCliqueNetwork a).conductance i k =
          ∑ k ∈ Finset.univ.erase i, a i * a k / weightSum a :=
        Finset.sum_congr rfl fun k hk ↦
          productCliqueNetwork_conductance_of_ne ha (Finset.ne_of_mem_erase hk).symm
      rw [herase]
      have hfactor : ∑ k ∈ Finset.univ.erase i, a i * a k / weightSum a =
          (a i / weightSum a) * ∑ k ∈ Finset.univ.erase i, a k := by
        have : ∀ k : Fin d, a i * a k / weightSum a = (a i / weightSum a) * a k := fun k ↦ by ring
        simp_rw [this, ← Finset.mul_sum]
      have hrem : ∑ k ∈ Finset.univ.erase i, a k = weightSum a - a i :=
        eq_sub_of_add_eq' (Finset.add_sum_erase Finset.univ a (Finset.mem_univ i))
      rw [hfactor, hrem]
      field_simp [ha_pos.ne']
    rw [hsum]
  · simp only [hij, ↓reduceIte, zero_sub]
    have hcond : (schurCliqueNetwork a).conductance i j = a i * a j / weightSum a :=
      productCliqueNetwork_conductance_of_ne ha hij
    rw [hcond]

/-- Series effective resistance between active neighbors `i ≠ j` in `schurCliqueNetwork a` equals
`1 / a i + 1 / a j`. -/
theorem mpEffectiveResistance_schurClique {d : ℕ} {a : Fin d → ℝ} (ha : ∀ i : Fin d, 0 < a i)
    {i j : Fin d} (hij : i ≠ j) :
    (schurCliqueNetwork a).mpEffectiveResistance i j = 1 / a i + 1 / a j :=
  mpEffectiveResistance_productCliqueNetwork ha hij

end SchurClique

/-! ### 4. The CAST-`ρ` Expanded Clique and Contracted Update -/

section CastUpdate

/-- Auxiliary-copy vertex type `P = Fin d × Fin ρ`. -/
abbrev AuxVertex (d ρ : ℕ) : Type := Fin d × Fin ρ

/-- Terminal projection `φ(p) = p.1 : Fin d` mapping an auxiliary copy to its terminal. -/
def auxTerminal {d ρ : ℕ} (p : AuxVertex d ρ) : Fin d := p.1

@[simp]
theorem auxTerminal_mk {d ρ : ℕ} (i : Fin d) (k : Fin ρ) :
    auxTerminal (i, k) = i := by
  rw [auxTerminal]

theorem auxTerminal_def {d ρ : ℕ} (p : AuxVertex d ρ) :
    auxTerminal p = p.1 := by
  rw [auxTerminal]

/-- Auxiliary-copy conductance `c_p = a_{φ(p)} / ρ`. -/
noncomputable def auxConductance {d ρ : ℕ} (a : Fin d → ℝ) (p : AuxVertex d ρ) : ℝ :=
  a (auxTerminal p) / (ρ : ℝ)

theorem auxConductance_def {d ρ : ℕ} (a : Fin d → ℝ) (p : AuxVertex d ρ) :
    auxConductance a p = a p.1 / (ρ : ℝ) := by
  rw [auxConductance, auxTerminal]

/-- When `1 ≤ ρ` and `a > 0`, every auxiliary copy carries strictly positive conductance. -/
theorem auxConductance_pos {d ρ : ℕ} (hρ : 1 ≤ ρ) {a : Fin d → ℝ}
    (ha : ∀ i : Fin d, 0 < a i) (p : AuxVertex d ρ) :
    0 < auxConductance a p := by
  rw [auxConductance_def]
  have hρ_pos : (0 : ℝ) < (ρ : ℝ) := Nat.cast_pos.mpr (by omega)
  exact div_pos (ha p.1) hρ_pos

/-- Block sum identity `∑_{k : Fin ρ} c_{(i, k)} = a_i` for `1 ≤ ρ`. -/
theorem sum_auxConductance_block {d ρ : ℕ} (hρ : 1 ≤ ρ) (a : Fin d → ℝ) (i : Fin d) :
    ∑ k : Fin ρ, auxConductance a (i, k) = a i := by
  have hρ0 : (ρ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [auxConductance_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hρ0]

/-- Total auxiliary conductance identity `weightSum (auxConductance a) = weightSum a` for `1 ≤ ρ`.
-/
theorem weightSum_auxConductance {d ρ : ℕ} (hρ : 1 ≤ ρ) (a : Fin d → ℝ) :
    weightSum (auxConductance (ρ := ρ) a) = weightSum a := by
  rw [weightSum_def, weightSum_def, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ ↦ sum_auxConductance_block hρ a i

/-- Expanded Schur-clique edge weight `w^{exp}_{pq} = c_p c_q / weightSum a` for `p ≠ q` (`0` on
`p = q`). -/
noncomputable def expandedCliqueWeight {d ρ : ℕ} (a : Fin d → ℝ) : Sym2 (AuxVertex d ρ) → ℝ :=
  Sym2.lift ⟨fun p q ↦ if p = q then 0 else auxConductance a p * auxConductance a q / weightSum a,
    fun p q ↦ by
      by_cases h : p = q
      · subst h; rfl
      · have h' : q ≠ p := Ne.symm h
        simp only [h, h', ↓reduceIte, mul_comm (auxConductance a p) (auxConductance a q)]⟩

/-- Off-diagonal evaluation `expandedCliqueWeight a s(p, q) = c_p c_q / weightSum a` for `p ≠ q`. -/
theorem expandedCliqueWeight_mk_of_ne {d ρ : ℕ} (a : Fin d → ℝ) {p q : AuxVertex d ρ}
    (hpq : p ≠ q) :
    expandedCliqueWeight a s(p, q) =
      auxConductance a p * auxConductance a q / weightSum a := by
  rw [expandedCliqueWeight]
  change (if p = q then 0 else auxConductance a p * auxConductance a q / weightSum a) = _
  simp only [hpq, ↓reduceIte]

@[simp]
theorem expandedCliqueWeight_mk_self {d ρ : ℕ} (a : Fin d → ℝ) (p : AuxVertex d ρ) :
    expandedCliqueWeight a s(p, p) = 0 := by
  rw [expandedCliqueWeight]
  change (if p = p then 0 else _) = 0
  simp only [↓reduceIte]

/-- For `1 ≤ d`, `1 ≤ ρ`, and `a > 0`, every edge of `(⊤ : SimpleGraph (AuxVertex d ρ))` has
strictly positive expanded-clique weight. -/
theorem expandedCliqueWeight_pos {d ρ : ℕ} (hd : 1 ≤ d) (hρ : 1 ≤ ρ) {a : Fin d → ℝ}
    (ha : ∀ i : Fin d, 0 < a i) {e : Sym2 (AuxVertex d ρ)}
    (he : e ∈ (⊤ : SimpleGraph (AuxVertex d ρ)).edgeSet) :
    0 < expandedCliqueWeight a e := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  induction e using Sym2.ind with
  | _ p q =>
    have hpq : p ≠ q := (SimpleGraph.mem_edgeSet _).mp he
    rw [expandedCliqueWeight_mk_of_ne a hpq]
    exact div_pos (mul_pos (auxConductance_pos hρ ha p) (auxConductance_pos hρ ha q))
      (weightSum_pos ha)

/-- For `1 ≤ d`, `1 ≤ ρ`, and `a > 0`, the resistor network induced by `(⊤, expandedCliqueWeight a)`
equals `productCliqueNetwork (auxConductance a)`. -/
theorem resistorNetworkOfWeight_expandedClique_eq {d ρ : ℕ} (hd : 1 ≤ d) (hρ : 1 ≤ ρ)
    {a : Fin d → ℝ} (ha : ∀ i : Fin d, 0 < a i) :
    (⊤ : SimpleGraph (AuxVertex d ρ)).resistorNetworkOfWeight (expandedCliqueWeight a) =
      productCliqueNetwork (auxConductance (ρ := ρ) a) := by
  ext p q
  by_cases hpq : p = q
  · subst hpq
    simp only [ResistorNetwork.conductance_self]
  · have hadj : (⊤ : SimpleGraph (AuxVertex d ρ)).Adj p q := hpq
    rw [resistorNetworkOfWeight_conductance_of_adj hadj, expandedCliqueWeight_mk_of_ne a hpq,
      productCliqueNetwork_conductance_of_ne (auxConductance_pos hρ ha) hpq,
      weightSum_auxConductance hρ a]
    have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
    exact max_eq_right (div_nonneg
      (mul_nonneg (auxConductance_pos hρ ha p).le (auxConductance_pos hρ ha q).le)
      (weightSum_pos ha).le)

/-- Reweighted contracted edge contribution `H_e = (c_p c_q / (c_p + c_q)) • (e_{φ(p)} - e_{φ(q)})
(e_{φ(p)} - e_{φ(q)})ᵀ`, vanishing automatically on within-block pairs `φ(p) = φ(q)`. -/
noncomputable def castAtomMatrix {d ρ : ℕ} (a : Fin d → ℝ) :
    Sym2 (AuxVertex d ρ) → Matrix (Fin d) (Fin d) ℝ :=
  Sym2.lift ⟨fun p q ↦
      (auxConductance a p * auxConductance a q /
        (auxConductance a p + auxConductance a q)) •
          rankOnePair (auxTerminal p) (auxTerminal q),
    fun p q ↦ by
      dsimp only
      rw [mul_comm (auxConductance a p) (auxConductance a q),
        add_comm (auxConductance a p) (auxConductance a q),
        rankOnePair_symm (auxTerminal p) (auxTerminal q)]⟩

@[simp]
theorem castAtomMatrix_mk {d ρ : ℕ} (a : Fin d → ℝ) (p q : AuxVertex d ρ) :
    castAtomMatrix a s(p, q) =
      (auxConductance a p * auxConductance a q /
        (auxConductance a p + auxConductance a q)) •
          rankOnePair (auxTerminal p) (auxTerminal q) := by
  rw [castAtomMatrix]; rfl

/-- Within-block auxiliary pairs (`φ(p) = φ(q)`) contract to self-loops and contribute zero to the
terminal Laplacian. -/
theorem castAtomMatrix_mk_of_same_terminal {d ρ : ℕ} (a : Fin d → ℝ) {p q : AuxVertex d ρ}
    (h : auxTerminal p = auxTerminal q) :
    castAtomMatrix a s(p, q) = 0 := by
  rw [castAtomMatrix_mk, h, rankOnePair_self, smul_zero]

/-- Explicit cross-block conductance identity: for `1 ≤ ρ`,
`c_p c_q / (c_p + c_q) = (1 / ρ) * (a_{p.1} * a_{q.1} / (a_{p.1} + a_{q.1}))`. -/
theorem castAtomConductance_eq {d ρ : ℕ} (hρ : 1 ≤ ρ) (a : Fin d → ℝ)
    (p q : AuxVertex d ρ) :
    auxConductance a p * auxConductance a q /
        (auxConductance a p + auxConductance a q) =
      (1 / (ρ : ℝ)) * (a p.1 * a q.1 / (a p.1 + a q.1)) := by
  have hρ0 : (ρ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [auxConductance_def]
  by_cases hsum : a p.1 + a q.1 = 0
  · have hsum' : a p.1 / (ρ : ℝ) + a q.1 / (ρ : ℝ) = 0 := by
      rw [← add_div, hsum, zero_div]
    rw [hsum, hsum', div_zero, div_zero, mul_zero]
  · field_simp [hρ0, hsum]

/-- Contracted `CAST-ρ` random Laplacian update `K̂_v(T) = ∑_{e ∈ E(T)} H_e` on `Fin d`. -/
noncomputable def castUpdate {d ρ : ℕ} (a : Fin d → ℝ)
    (T : SimpleGraph (AuxVertex d ρ)) : Matrix (Fin d) (Fin d) ℝ :=
  ∑ e ∈ (⊤ : SimpleGraph (AuxVertex d ρ)).edgeFinset,
    @ite (Matrix (Fin d) (Fin d) ℝ) (e ∈ T.edgeSet) (Classical.propDecidable _)
      (castAtomMatrix a e) 0

theorem castUpdate_def {d ρ : ℕ} (a : Fin d → ℝ) (T : SimpleGraph (AuxVertex d ρ)) :
    castUpdate a T =
      ∑ e ∈ (⊤ : SimpleGraph (AuxVertex d ρ)).edgeFinset,
        @ite (Matrix (Fin d) (Fin d) ℝ) (e ∈ T.edgeSet) (Classical.propDecidable _)
          (castAtomMatrix a e) 0 := by
  rw [castUpdate]

/-- `castUpdate a T` coincides with the sum restricted to cross-block edges `φ(p) ≠ φ(q)` in `T`. -/
theorem castUpdate_eq_filter_diff_terminal {d ρ : ℕ} (a : Fin d → ℝ)
    (T : SimpleGraph (AuxVertex d ρ)) :
    castUpdate a T =
      ∑ e ∈ (⊤ : SimpleGraph (AuxVertex d ρ)).edgeFinset.filter
          (fun e ↦ auxTerminal (edgeSrc e) ≠ auxTerminal (edgeDst e)),
        @ite (Matrix (Fin d) (Fin d) ℝ) (e ∈ T.edgeSet) (Classical.propDecidable _)
          (castAtomMatrix a e) 0 := by
  rw [castUpdate_def]
  refine (Finset.sum_subset (Finset.filter_subset _ _) fun e he hnot ↦ ?_).symm
  have hsame : auxTerminal (edgeSrc e) = auxTerminal (edgeDst e) := by
    by_contra hne
    exact hnot (Finset.mem_filter.mpr ⟨he, hne⟩)
  by_cases heT : e ∈ T.edgeSet
  · simp only [heT, ↓reduceIte]
    rw [← s_edgeSrc_edgeDst e]
    exact castAtomMatrix_mk_of_same_terminal a hsame
  · simp only [heT, ↓reduceIte]

/-- Weighted random spanning-tree expectation `𝔼_{T ~ WUST(G, w)}[F(T)]` in any `ℝ`-module `E`. -/
noncomputable def wustExpectation {W E : Type*} [Fintype W] [AddCommGroup E] [Module ℝ E]
    (G : SimpleGraph W) (w : Sym2 W → ℝ) (F : SimpleGraph W → E) : E :=
  (G.spanningTreePartitionFun w)⁻¹ • ∑ T ∈ G.spanningTrees, T.spanningTreeWeight w • F T

theorem wustExpectation_def {W E : Type*} [Fintype W] [AddCommGroup E] [Module ℝ E]
    (G : SimpleGraph W) (w : Sym2 W → ℝ) (F : SimpleGraph W → E) :
    wustExpectation G w F =
      (G.spanningTreePartitionFun w)⁻¹ • ∑ T ∈ G.spanningTrees, T.spanningTreeWeight w • F T := by
  rw [wustExpectation]

/-- WUST probability mass `∏_{e ∈ T} w_e / Z` assigned to `T ∈ G.spanningTrees` (`0` otherwise). -/
noncomputable def wustTreeProb {W : Type*} [Fintype W] (G : SimpleGraph W) (w : Sym2 W → ℝ)
    (T : SimpleGraph W) : ℝ :=
  @ite ℝ (T ∈ G.spanningTrees) (Classical.propDecidable _)
    (T.spanningTreeWeight w / G.spanningTreePartitionFun w) 0

theorem wustTreeProb_def {W : Type*} [Fintype W] (G : SimpleGraph W) (w : Sym2 W → ℝ)
    (T : SimpleGraph W) :
    wustTreeProb G w T =
      @ite ℝ (T ∈ G.spanningTrees) (Classical.propDecidable _)
        (T.spanningTreeWeight w / G.spanningTreePartitionFun w) 0 := by
  rw [wustTreeProb]

/-- On a connected graph with positive edge weights, `wustTreeProb G w` sums to `1` over
`G.spanningTrees`. -/
theorem sum_wustTreeProb_eq_one {W : Type*} [Fintype W] {G : SimpleGraph W} (hG : G.Connected)
    {w : Sym2 W → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) :
    ∑ T ∈ G.spanningTrees, wustTreeProb G w T = 1 := by
  have hZ : 0 < G.spanningTreePartitionFun w := hG.spanningTreePartitionFun_pos hw
  have hcongr : ∑ T ∈ G.spanningTrees, wustTreeProb G w T =
      ∑ T ∈ G.spanningTrees, T.spanningTreeWeight w / G.spanningTreePartitionFun w := by
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    rw [wustTreeProb_def]
    simp only [hT, ↓reduceIte]
  rw [hcongr, ← Finset.sum_div, ← SimpleGraph.spanningTreePartitionFun_def, div_self hZ.ne']

end CastUpdate

end Papers.arxiv_2609_09255

end
