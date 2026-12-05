module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zichong Ou, Jie Lu, "Robust Distributed
   Nonconvex Optimization Enabling Communication Acceleration and Privacy Protection",
   arXiv:2602.22670, https://arxiv.org/abs/2602.22670. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2602_22670.Chebyshev
public import Papers.arxiv_2602_22670.ConvergenceLemmas

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Spectral, Two-Agent Algebra, and Trajectory Helpers for RPP Counterexamples

Shared spectral identities, graph-Laplacian consensus lemmas, two-agent matrix algebra, quadratic
objective smoothness/lower-boundedness setups, RPP trajectory generators, and the unrepaired
Lyapunov potential `paperPotential` supporting the counterexample modules for *Robust Distributed
Nonconvex Optimization Enabling Communication Acceleration and Privacy Protection*
(`arXiv:2602.22670v1`), formalized in Lean with standard Lean axioms.

## Main declarations

* **Spectral & graph helpers**: `eigenvalues₀_cast_eq_of_charpoly`,
  `aeval_mulVec_of_mulVec_eq_smul`, `isConsensusMatrix_smul`, `isNeighborSparse_smul`,
  `connected_top_two`, `connected_top_three`, `connected_cycleFour`.
* **Two-agent Laplacian & matrix algebra**: `twoAgentLap`, `isConsensusMatrix_twoAgentLap`,
  `isNeighborSparse_twoAgentLap`, `largestEigenvalue_twoAgentLap`,
  `secondSmallestEigenvalue_twoAgentLap`, `twoAgentMat`, `matG_twoAgentLap`, `matB_twoAgentLap`,
  `inv_matB_twoAgentLap`, `wNorm_twoAgentMat`, `wNorm_twoAgentLap`, `condKappa_twoAgent`.
* **Quadratic objectives & trajectories**: `hasLipschitzGrad_quad_shift`,
  `hasLipschitzGrad_quad_lin`, `isLowerBoundedObj_of_nonneg`, `isLowerBoundedObj_quad_lin_two`,
  `optVal_quad_symm`, `norm_sq_sub_e0`, `norm_sq_add_e0`, `twoAgent_quad_shift_setup`,
  `rppStateStep`, `rppStateSeq`, `rppStateSeq_rppIter`, `rppAlg1_zero_witness`, `paperPotential`.
-/

@[expose] public section

open scoped InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2602_22670

/-! ### 1. Spectral Helpers, Graph Consensus Matrices, and Two-Agent Algebra -/

section SpectralAndTwoAgent

private lemma list_ofFn_eigenvalues₀_eq_of_charpoly {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) {d : Fin n → ℝ} (hd : Antitone d)
    (hchar : A.charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (d i))) :
    List.ofFn hA.eigenvalues₀ = List.ofFn d := by
  have hne : ∏ i : Fin n, (Polynomial.X - Polynomial.C (d i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _
  have hroots : A.charpoly.roots = Multiset.map d Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod _ Finset.univ hne]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  have hsort_lhs := hA.sort_roots_charpoly_eq_eigenvalues₀
  have hmap : A.charpoly.roots.map RCLike.re = Multiset.ofList (List.ofFn d) := by
    rw [hroots, Multiset.map_map, Fin.univ_val_map]
    rfl
  have hsorted : (List.ofFn d).Pairwise (· ≥ ·) := by
    rw [List.pairwise_ofFn]
    exact fun i j hij ↦ hd hij.le
  have hsort_rhs : (A.charpoly.roots.map RCLike.re).sort (· ≥ ·) = List.ofFn d := by
    rw [hmap, Multiset.coe_sort]
    exact List.mergeSort_eq_self _ hsorted
  exact hsort_lhs.symm.trans hsort_rhs

theorem eigenvalues₀_cast_eq_of_charpoly {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) {d : Fin n → ℝ} (hd : Antitone d)
    (hchar : A.charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (d i)))
    (i : Fin (Fintype.card (Fin n))) :
    hA.eigenvalues₀ i = d (i.cast (Fintype.card_fin n)) := by
  have hlist := list_ofFn_eigenvalues₀_eq_of_charpoly hA hd hchar
  have hget := congrArg (fun l : List ℝ ↦ l[i.val]?) hlist
  have hlt : i.val < n := lt_of_lt_of_eq i.isLt (Fintype.card_fin n)
  simp only [List.getElem?_ofFn, i.isLt, hlt, ↓reduceDIte, Option.some.injEq] at hget
  exact hget

theorem aeval_mulVec_of_mulVec_eq_smul {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (p : Polynomial ℝ) (v : Fin n → ℝ) (μ : ℝ) (hPv : P *ᵥ v = μ • v) :
    Polynomial.aeval P p *ᵥ v = p.eval μ • v := by
  have hpow : ∀ k : ℕ, (P ^ k) *ᵥ v = (μ ^ k) • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hPv, smul_smul,
        pow_succ', mul_comm μ (μ ^ k)]
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, Matrix.add_mulVec, Polynomial.eval_add, add_smul, hp, hq]
  | monomial k a =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul, Matrix.smul_mulVec, hpow k, smul_smul, Polynomial.eval_monomial]

theorem isConsensusMatrix_smul {N : ℕ} {Q : Matrix (Fin N) (Fin N) ℝ}
    (hQ : IsConsensusMatrix Q) {a : ℝ} (ha : 0 < a) : IsConsensusMatrix (a • Q) := by
  refine ⟨hQ.posSemidef.smul ha.le, fun x ↦ ?_⟩
  rw [Matrix.smul_mulVec, smul_eq_zero_iff_right ha.ne']
  exact hQ.mulVec_eq_zero_iff x

theorem isNeighborSparse_smul {N : ℕ} {G : SimpleGraph (Fin N)}
    {Q : Matrix (Fin N) (Fin N) ℝ} (hsp : IsNeighborSparse G Q) (a : ℝ) :
    IsNeighborSparse G (a • Q) := fun i j hij hnot ↦ by
  simp [hsp i j hij hnot]

theorem connected_top_two : (⊤ : SimpleGraph (Fin 2)).Connected := by
  refine ⟨fun u v ↦ ?_⟩
  rcases eq_or_ne u v with rfl | huv
  · exact SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable huv

theorem connected_top_three : (⊤ : SimpleGraph (Fin 3)).Connected := by
  refine ⟨fun u v ↦ ?_⟩
  rcases eq_or_ne u v with rfl | huv
  · exact SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable huv

theorem connected_cycleFour : (SimpleGraph.cycleGraph 4).Connected := by
  have h01 : (SimpleGraph.cycleGraph 4).Adj 0 1 := by simp [SimpleGraph.cycleGraph_adj]
  have h12 : (SimpleGraph.cycleGraph 4).Adj 1 2 := by simp [SimpleGraph.cycleGraph_adj]
  have h23 : (SimpleGraph.cycleGraph 4).Adj 2 3 := by simp [SimpleGraph.cycleGraph_adj]
  have hreach0 : ∀ v : Fin 4, (SimpleGraph.cycleGraph 4).Reachable 0 v := fun v ↦ by
    fin_cases v
    · exact SimpleGraph.Reachable.refl 0
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact h01.reachable.trans (h12.reachable.trans h23.reachable)
  exact ⟨fun u v ↦ (hreach0 u).symm.trans (hreach0 v)⟩

/-- Normalized complete-graph consensus matrix `(1 / 2) • L(K_2)` on `Fin 2`. -/
noncomputable def twoAgentLap : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 2 : ℝ) • (⊤ : SimpleGraph (Fin 2)).lapMatrix ℝ

theorem twoAgentLap_def :
    twoAgentLap = (1 / 2 : ℝ) • (⊤ : SimpleGraph (Fin 2)).lapMatrix ℝ := rfl

@[simp, grind =] theorem twoAgentLap_apply (i j : Fin 2) :
    twoAgentLap i j = if i = j then (1 / 2 : ℝ) else -(1 / 2 : ℝ) := by
  fin_cases i <;> fin_cases j <;>
    simp [twoAgentLap_def, SimpleGraph.lapMatrix, SimpleGraph.degMatrix]

theorem isConsensusMatrix_twoAgentLap : IsConsensusMatrix twoAgentLap := by
  rw [twoAgentLap_def]
  exact isConsensusMatrix_smul (isConsensusMatrix_lapMatrix ⊤ connected_top_two) (by norm_num)

theorem isNeighborSparse_twoAgentLap : IsNeighborSparse (⊤ : SimpleGraph (Fin 2)) twoAgentLap := by
  rw [twoAgentLap_def]
  exact isNeighborSparse_smul (isNeighborSparse_lapMatrix (⊤ : SimpleGraph (Fin 2))) _

private lemma charpoly_twoAgentLap :
    twoAgentLap.charpoly =
      ∏ i : Fin 2, (Polynomial.X - Polynomial.C (![(1 : ℝ), 0] i)) := by
  rw [Matrix.charpoly, Matrix.det_fin_two, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num
  have hc : (Polynomial.X * Polynomial.C (1 / 2 : ℝ) * 2) = Polynomial.X := by
    rw [mul_assoc, ← Polynomial.C_ofNat, ← Polynomial.C_mul]
    norm_num
  ring_nf
  rw [hc]

private lemma eigenvalues₀_twoAgentLap (i : Fin (Fintype.card (Fin 2))) :
    isConsensusMatrix_twoAgentLap.isHermitian.eigenvalues₀ i =
      (![(1 : ℝ), 0] (i.cast (Fintype.card_fin 2))) := by
  refine eigenvalues₀_cast_eq_of_charpoly isConsensusMatrix_twoAgentLap.isHermitian ?_
    charpoly_twoAgentLap i
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all

theorem largestEigenvalue_twoAgentLap :
    Matrix.largestEigenvalue isConsensusMatrix_twoAgentLap.isHermitian = 1 := by
  rw [Matrix.largestEigenvalue_def, eigenvalues₀_twoAgentLap]
  simp

theorem secondSmallestEigenvalue_twoAgentLap :
    Matrix.secondSmallestEigenvalue isConsensusMatrix_twoAgentLap.isHermitian (by simp) = 1 := by
  rw [Matrix.secondSmallestEigenvalue_def, eigenvalues₀_twoAgentLap]
  simp

/-- Two-dimensional symmetric matrix algebra `a • 1 - b • twoAgentLap` spanning `G`, `G⁻¹`,
`B`, `B⁻¹`, and the stability LMIs on `Fin 2`. -/
noncomputable def twoAgentMat (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  a • (1 : Matrix (Fin 2) (Fin 2) ℝ) - b • twoAgentLap

theorem twoAgentMat_def (a b : ℝ) :
    twoAgentMat a b = a • (1 : Matrix (Fin 2) (Fin 2) ℝ) - b • twoAgentLap := rfl

theorem twoAgentMat_isHermitian (a b : ℝ) : (twoAgentMat a b).IsHermitian :=
  (Matrix.isHermitian_one.smul (IsSelfAdjoint.all a)).sub
    (isConsensusMatrix_twoAgentLap.isHermitian.smul (IsSelfAdjoint.all b))

@[simp] theorem twoAgentLap_mul_self : twoAgentLap * twoAgentLap = twoAgentLap := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, twoAgentLap_apply] <;> norm_num

theorem twoAgentMat_mul (a₁ b₁ a₂ b₂ : ℝ) :
    twoAgentMat a₁ b₁ * twoAgentMat a₂ b₂ =
      twoAgentMat (a₁ * a₂) (a₁ * b₂ + b₁ * a₂ - b₁ * b₂) := by
  rw [twoAgentMat_def, twoAgentMat_def, twoAgentMat_def]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, twoAgentLap_mul_self]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem twoAgentMat_inv {a b : ℝ} (ha : a ≠ 0) (hab : a - b ≠ 0) :
    (twoAgentMat a b)⁻¹ = twoAgentMat a⁻¹ (a⁻¹ - (a - b)⁻¹) := by
  refine Matrix.inv_eq_left_inv ?_
  rw [twoAgentMat_mul]
  have h2 : a⁻¹ * b + (a⁻¹ - (a - b)⁻¹) * a - (a⁻¹ - (a - b)⁻¹) * b = 0 := by
    field_simp [ha, hab]
    ring
  have h1 : a⁻¹ * a = 1 := inv_mul_cancel₀ ha
  rw [h1, h2, twoAgentMat_def, one_smul, zero_smul, sub_zero]

theorem dotProduct_mulVec_twoAgentMat (a b : ℝ) (v : Fin 2 → ℝ) :
    v ⬝ᵥ (twoAgentMat a b *ᵥ v) =
      (a / 2) * (v 0 + v 1) ^ 2 + ((a - b) / 2) * (v 0 - v 1) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, twoAgentMat_def, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply, twoAgentLap_apply, smul_eq_mul]
  norm_num
  ring

theorem twoAgentMat_posSemidef {a b : ℝ} (ha : 0 ≤ a) (hab : 0 ≤ a - b) :
    (twoAgentMat a b).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (twoAgentMat_isHermitian a b) fun v ↦ ?_
  rw [star_trivial, dotProduct_mulVec_twoAgentMat]
  positivity

theorem twoAgentMat_posDef {a b : ℝ} (ha : 0 < a) (hab : 0 < a - b) :
    (twoAgentMat a b).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (twoAgentMat_isHermitian a b) fun v hv ↦ ?_
  rw [star_trivial, dotProduct_mulVec_twoAgentMat]
  have hvne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hv
    ext i
    fin_cases i <;> simp [h.1, h.2]
  have hsum : 0 < (v 0 + v 1) ^ 2 + (v 0 - v 1) ^ 2 := by
    have hid : (v 0 + v 1) ^ 2 + (v 0 - v 1) ^ 2 = 2 * (v 0 ^ 2 + v 1 ^ 2) := by ring
    rw [hid]
    rcases hvne with h0 | h1
    · have := sq_pos_iff.mpr h0
      linarith [sq_nonneg (v 1)]
    · have := sq_pos_iff.mpr h1
      linarith [sq_nonneg (v 0)]
  have hmin : min (a / 2) ((a - b) / 2) * ((v 0 + v 1) ^ 2 + (v 0 - v 1) ^ 2) ≤
      (a / 2) * (v 0 + v 1) ^ 2 + ((a - b) / 2) * (v 0 - v 1) ^ 2 := by
    nlinarith [min_le_left (a / 2) ((a - b) / 2), min_le_right (a / 2) ((a - b) / 2),
      sq_nonneg (v 0 + v 1), sq_nonneg (v 0 - v 1)]
  exact (mul_pos (lt_min (by positivity) (by positivity)) hsum).trans_le hmin

theorem largestEigenvalue_twoAgentMat (a b : ℝ) :
    Matrix.largestEigenvalue (twoAgentMat_isHermitian a b) = max a (a - b) := by
  let d : Fin 2 → ℝ := ![max a (a - b), min a (a - b)]
  have hd : Antitone d := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [d]
  have hchar : (twoAgentMat a b).charpoly = ∏ i : Fin 2, (Polynomial.X - Polynomial.C (d i)) := by
    rw [Matrix.charpoly, Matrix.det_fin_two, Fin.prod_univ_two]
    simp only [d, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    let M : Matrix (Fin 2) (Fin 2) (Polynomial ℝ) :=
      Matrix.scalar (Fin 2) Polynomial.X - (twoAgentMat a b).map Polynomial.C
    have hdiag : M 0 0 = Polynomial.X - Polynomial.C (a - b / 2) ∧
        M 1 1 = Polynomial.X - Polynomial.C (a - b / 2) := by
      constructor <;>
        · simp only [M, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, ↓reduceIte,
            Matrix.map_apply, twoAgentMat_def, Matrix.smul_apply, Matrix.one_apply,
            twoAgentLap_apply, smul_eq_mul, mul_one]
          congr 2
          ring
    have hoff : M 0 1 = -Polynomial.C (b / 2) ∧ M 1 0 = -Polynomial.C (b / 2) := by
      constructor <;>
        · simp only [M, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
            zero_ne_one, one_ne_zero, ↓reduceIte, Matrix.map_apply, twoAgentMat_def,
            Matrix.smul_apply, Matrix.one_apply, twoAgentLap_apply, smul_eq_mul, mul_zero,
            zero_sub]
          congr 2
          ring
    change M 0 0 * M 1 1 - M 0 1 * M 1 0 = _
    rw [hdiag.1, hdiag.2, hoff.1, hoff.2, neg_mul_neg]
    have hc : Polynomial.C (a - b / 2) * Polynomial.C (a - b / 2) -
        Polynomial.C (b / 2) * Polynomial.C (b / 2) = Polynomial.C (a * (a - b)) := by
      rw [← Polynomial.C_mul, ← Polynomial.C_mul, ← Polynomial.C_sub]
      congr 1
      ring
    have hc2 : Polynomial.C (a - b / 2) * 2 = Polynomial.C (2 * a - b) := by
      rw [← Polynomial.C_ofNat, ← Polynomial.C_mul]
      congr 1
      ring
    have hexp : (Polynomial.X - Polynomial.C (a - b / 2)) *
          (Polynomial.X - Polynomial.C (a - b / 2)) -
          Polynomial.C (b / 2) * Polynomial.C (b / 2) =
        (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C (a - b)) := by
      have hadd : Polynomial.C a + Polynomial.C (a - b) = Polynomial.C (2 * a - b) := by
        rw [← Polynomial.C_add]
        congr 1
        ring
      have hmul : Polynomial.C a * Polynomial.C (a - b) = Polynomial.C (a * (a - b)) := by
        rw [← Polynomial.C_mul]
      calc (Polynomial.X - Polynomial.C (a - b / 2)) *
            (Polynomial.X - Polynomial.C (a - b / 2)) -
            Polynomial.C (b / 2) * Polynomial.C (b / 2)
          = Polynomial.X ^ 2 - Polynomial.X * (Polynomial.C (a - b / 2) * 2) +
              (Polynomial.C (a - b / 2) * Polynomial.C (a - b / 2) -
                Polynomial.C (b / 2) * Polynomial.C (b / 2)) := by ring
        _ = Polynomial.X ^ 2 - Polynomial.X * Polynomial.C (2 * a - b) +
              Polynomial.C (a * (a - b)) := by rw [hc, hc2]
        _ = Polynomial.X ^ 2 - Polynomial.X * (Polynomial.C a + Polynomial.C (a - b)) +
              Polynomial.C a * Polynomial.C (a - b) := by rw [hadd, hmul]
        _ = (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C (a - b)) := by ring
    rw [hexp]
    rcases le_total a (a - b) with h | h
    · rw [max_eq_right h, min_eq_left h]
      ring
    · rw [max_eq_left h, min_eq_right h]
  rw [Matrix.largestEigenvalue_def,
    eigenvalues₀_cast_eq_of_charpoly (twoAgentMat_isHermitian a b) hd hchar]
  simp [d]

theorem matG_twoAgentLap (α β : ℝ) :
    matG α β twoAgentLap = twoAgentMat α β := rfl

theorem matB_twoAgentLap {α β ρ : ℝ} (hα : α ≠ 0) (hαβ : α - β ≠ 0) :
    matB α β ρ twoAgentLap = twoAgentMat α⁻¹ (α⁻¹ - ((α - β)⁻¹ - ρ)) := by
  rw [matB_def, matG_twoAgentLap, twoAgentMat_inv hα hαβ, twoAgentMat_def, twoAgentMat_def]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  ring

theorem inv_matB_twoAgentLap {α β ρ : ℝ} (hα : α ≠ 0) (hαβ : α - β ≠ 0)
    (hB2 : (α - β)⁻¹ - ρ ≠ 0) :
    (matB α β ρ twoAgentLap)⁻¹ = twoAgentMat α (α - ((α - β)⁻¹ - ρ)⁻¹) := by
  rw [matB_twoAgentLap hα hαβ, twoAgentMat_inv (inv_ne_zero hα) (by simpa using hB2)]
  rw [inv_inv α, show α⁻¹ - (α⁻¹ - ((α - β)⁻¹ - ρ)) = (α - β)⁻¹ - ρ by ring]

theorem kronIdMap_twoAgentMat_apply (a b : ℝ) (x : AgentVec 2 1) (i : Fin 2) :
    Matrix.kronIdMap (twoAgentMat a b) x i 0 =
      if i = 0 then (a - b / 2) * x 0 0 + (b / 2) * x 1 0
      else (b / 2) * x 0 0 + (a - b / 2) * x 1 0 := by
  rw [Matrix.kronIdMap_apply, Fin.sum_univ_two]
  fin_cases i <;> simp [twoAgentMat_def, twoAgentLap_apply] <;> ring

theorem kronIdMap_twoAgentLap_apply (x : AgentVec 2 1) (i : Fin 2) :
    Matrix.kronIdMap twoAgentLap x i 0 =
      if i = 0 then (1 / 2 : ℝ) * (x 0 0 - x 1 0) else (1 / 2 : ℝ) * (x 1 0 - x 0 0) := by
  rw [Matrix.kronIdMap_apply, Fin.sum_univ_two]
  fin_cases i <;> simp [twoAgentLap_apply] <;> ring

theorem wNorm_twoAgentMat (a b : ℝ) (x : AgentVec 2 1) :
    wNorm (twoAgentMat a b) x =
      (a / 2) * (x 0 0 + x 1 0) ^ 2 + ((a - b) / 2) * (x 0 0 - x 1 0) ^ 2 := by
  rw [wNorm_def, PiLp.inner_apply, Fin.sum_univ_two]
  have h0 : ⟪x 0, Matrix.kronIdMap (twoAgentMat a b) x 0⟫_ℝ =
      x 0 0 * ((a - b / 2) * x 0 0 + (b / 2) * x 1 0) := by
    have hk := kronIdMap_twoAgentMat_apply a b x 0
    simp only [↓reduceIte] at hk
    rw [PiLp.inner_apply, Finset.univ_unique, Finset.sum_singleton]
    simp only [Fin.default_eq_zero, RCLike.inner_apply, conj_trivial]
    rw [hk]
    ring
  have h1 : ⟪x 1, Matrix.kronIdMap (twoAgentMat a b) x 1⟫_ℝ =
      x 1 0 * ((b / 2) * x 0 0 + (a - b / 2) * x 1 0) := by
    have hk := kronIdMap_twoAgentMat_apply a b x 1
    simp only [one_ne_zero, ↓reduceIte] at hk
    rw [PiLp.inner_apply, Finset.univ_unique, Finset.sum_singleton]
    simp only [Fin.default_eq_zero, RCLike.inner_apply, conj_trivial]
    rw [hk]
    ring
  rw [h0, h1]
  ring

theorem wNorm_twoAgentLap (x : AgentVec 2 1) :
    wNorm twoAgentLap x = (1 / 2 : ℝ) * (x 0 0 - x 1 0) ^ 2 := by
  have hP : twoAgentLap = twoAgentMat 0 (-1) := by
    rw [twoAgentMat_def]
    simp
  rw [hP, wNorm_twoAgentMat]
  ring

theorem norm_sq_agentVec_two_one (x : AgentVec 2 1) :
    ‖x‖ ^ 2 = x 0 0 ^ 2 + x 1 0 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  have hn (i : Fin 2) : ‖x i‖ ^ 2 = x i 0 ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Finset.sum_fin_eq_sum_range, Finset.sum_range_one]
    simp [sq_abs]
  rw [hn 0, hn 1]

end SpectralAndTwoAgent

/-! ### 2. Quadratic Objectives, Privacy Noise Helpers, and RPP Trajectories -/

section ObjectiveAndSeqHelpers

theorem hasLipschitzGrad_quad_shift {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L : ℝ} (hL : 0 ≤ L) (a : E) :
    TauCeti.HasLipschitzGrad L (fun x ↦ (L / 2) * ‖x - a‖ ^ 2) (fun x ↦ L • (x - a)) := by
  refine ⟨hL, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hsub : HasFDerivAt (fun z : E ↦ z - a) (ContinuousLinearMap.id ℝ E) x :=
      (hasFDerivAt_id x).sub_const a
    have hsq := ((TauCeti.hasLipschitzGrad_half_norm_sq (E := E)).hasFDerivAt (x - a)).comp x hsub
    have hmul := hsq.const_mul L
    have hfn : (fun y : E ↦ L * ((fun x ↦ ‖x‖ ^ 2 / 2) ∘ fun z ↦ z - a) y) =
        fun z ↦ (L / 2) * ‖z - a‖ ^ 2 := by
      ext z
      dsimp
      ring
    rw [hfn] at hmul
    refine hmul.congr_fderiv ?_
    ext v
    simp
  · have hdiff : L • (x - a) - L • (y - a) = L • (x - y) := by
      rw [← smul_sub]
      congr 1
      abel
    rw [hdiff, norm_smul, Real.norm_of_nonneg hL]

theorem hasLipschitzGrad_quad_lin {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L : ℝ} (hL : 0 ≤ L) (b : E) (c : ℝ) :
    TauCeti.HasLipschitzGrad L (fun x ↦ (L / 2) * ‖x‖ ^ 2 + ⟪b, x⟫_ℝ + c)
      (fun x ↦ L • x + b) := by
  refine ⟨hL, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hsq := ((TauCeti.hasLipschitzGrad_half_norm_sq (E := E)).hasFDerivAt x).const_mul L
    have hlin : HasFDerivAt (fun z : E ↦ ⟪b, z⟫_ℝ) (innerSL ℝ b) x := (innerSL ℝ b).hasFDerivAt
    have htot := (hsq.add hlin).add (hasFDerivAt_const c x)
    have hfn : (fun z : E ↦ L * (‖z‖ ^ 2 / 2)) + (fun z ↦ ⟪b, z⟫_ℝ) + (fun _ ↦ c) =
        fun z ↦ (L / 2) * ‖z‖ ^ 2 + ⟪b, z⟫_ℝ + c := by
      ext z
      simp only [Pi.add_apply]
      ring
    rw [hfn] at htot
    refine htot.congr_fderiv ?_
    ext v
    simp
  · have hdiff : (L • x + b) - (L • y + b) = L • (x - y) := by
      rw [add_sub_add_right_eq_sub, ← smul_sub]
    rw [hdiff, norm_smul, Real.norm_of_nonneg hL]

theorem isLowerBoundedObj_of_nonneg {N d : ℕ}
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ i x, 0 ≤ f i x) :
    IsLowerBoundedObj f :=
  ⟨⟨0, Set.forall_mem_range.mpr fun x ↦ Finset.sum_nonneg fun i _ ↦ hf i x⟩⟩

theorem isLowerBoundedObj_quad_lin_two {Mbar : ℝ} (hMbar : 0 < Mbar)
    (b : Fin 2 → EuclideanSpace ℝ (Fin 1)) :
    IsLowerBoundedObj (fun i x ↦ (Mbar / 2) * ‖x‖ ^ 2 + ⟪b i, x⟫_ℝ) := by
  refine ⟨⟨-(‖b 0 + b 1‖ ^ 2 / (4 * Mbar)), Set.forall_mem_range.mpr fun x ↦ ?_⟩⟩
  rw [globalObj_def, Fin.sum_univ_two]
  have hcomb : ((Mbar / 2) * ‖x‖ ^ 2 + ⟪b 0, x⟫_ℝ) + ((Mbar / 2) * ‖x‖ ^ 2 + ⟪b 1, x⟫_ℝ) =
      Mbar * ‖x‖ ^ 2 + ⟪b 0 + b 1, x⟫_ℝ := by
    rw [inner_add_left]
    ring
  rw [hcomb]
  have hcs : -‖b 0 + b 1‖ * ‖x‖ ≤ ⟪b 0 + b 1, x⟫_ℝ := by
    have h := abs_real_inner_le_norm (b 0 + b 1) x
    linarith [neg_abs_le ⟪b 0 + b 1, x⟫_ℝ]
  have hsq : 0 ≤ (Mbar * ‖x‖ - ‖b 0 + b 1‖ / 2) ^ 2 := sq_nonneg _
  have hmul : 0 ≤ Mbar * (Mbar * ‖x‖ ^ 2 + ⟪b 0 + b 1, x⟫_ℝ + ‖b 0 + b 1‖ ^ 2 / (4 * Mbar)) := by
    have hid : Mbar * (‖b 0 + b 1‖ ^ 2 / (4 * Mbar)) = ‖b 0 + b 1‖ ^ 2 / 4 := by
      field_simp [hMbar.ne']
    nlinarith [mul_le_mul_of_nonneg_left hcs hMbar.le]
  have hnonneg : 0 ≤ Mbar * ‖x‖ ^ 2 + ⟪b 0 + b 1, x⟫_ℝ + ‖b 0 + b 1‖ ^ 2 / (4 * Mbar) :=
    nonneg_of_mul_nonneg_right hmul hMbar
  linarith

theorem optVal_quad_symm :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun i u ↦ if i = 0 then (1 / 2 : ℝ) * ‖u - e₀‖ ^ 2 else (1 / 2 : ℝ) * ‖u + e₀‖ ^ 2
    optVal f = 1 := by
  intro e₀ f
  have hlb : IsLowerBoundedObj f := isLowerBoundedObj_of_nonneg fun i u ↦ by
    fin_cases i <;> positivity
  have hge : ∀ u : EuclideanSpace ℝ (Fin 1), 1 ≤ globalObj f u := fun u ↦ by
    have he₀ : ‖u - e₀‖ ^ 2 + ‖u + e₀‖ ^ 2 = 2 * ‖u‖ ^ 2 + 2 := by
      have hpar := parallelogram_law_with_norm ℝ u e₀
      have hne : ‖e₀‖ = 1 := by simp [e₀]
      rw [hne, one_pow] at hpar
      linarith
    rw [globalObj_def, Fin.sum_univ_two]
    simp only [f, ↓reduceIte, Fin.isValue, one_ne_zero]
    linarith [sq_nonneg ‖u‖]
  have h0 : globalObj f 0 = 1 := by
    rw [globalObj_def, Fin.sum_univ_two]
    simp [f, e₀]
    norm_num
  refine le_antisymm ?_ (le_csInf (Set.range_nonempty _) ?_)
  · calc optVal f ≤ globalObj f 0 := optVal_le f 0
      _ = 1 := h0
  · rintro y ⟨u, rfl⟩
    exact hge u

/-- Single-step state transition `(x^k, d^k, d̂^k) ↦ (x^{k+1}, d^{k+1}, d̂^{k+1})` for RPP. -/
noncomputable def rppStateStep {N d : ℕ}
    (g : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (P Gmat : Matrix (Fin N) (Fin N) ℝ) (ρ η : ℝ) (e r : ℕ → AgentVec N d) (k : ℕ)
    (st : AgentVec N d × AgentVec N d × AgentVec N d) :
    AgentVec N d × AgentVec N d × AgentVec N d :=
  let xk := st.1
  let dk := st.2.1
  let dhatk := st.2.2
  let xNext := xk - Matrix.kronIdMap Gmat
    (stackedGrad g xk + r k + ρ • Matrix.kronIdMap P (xk + dk + e k))
  let dhatNext := dhatk + xNext
  let dNext := dhatNext + η • (dhatNext - dhatk)
  (xNext, dNext, dhatNext)

/-- Recursively constructed RPP state trajectory `(x^k, d^k, d̂^k)` from initial states and
noise sequences `(e, r)`. -/
noncomputable def rppStateSeq {N d : ℕ}
    (g : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (P Gmat : Matrix (Fin N) (Fin N) ℝ) (ρ η : ℝ)
    (x₀ d₀ dhat₀ : AgentVec N d) (e r : ℕ → AgentVec N d) :
    ℕ → AgentVec N d × AgentVec N d × AgentVec N d
  | 0 => (x₀, d₀, dhat₀)
  | k + 1 => rppStateStep g P Gmat ρ η e r k (rppStateSeq g P Gmat ρ η x₀ d₀ dhat₀ e r k)

theorem rppStateSeq_rppIter {N d : ℕ}
    (g : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (P Gmat : Matrix (Fin N) (Fin N) ℝ) (ρ η : ℝ)
    (x₀ d₀ dhat₀ : AgentVec N d) (e r : ℕ → AgentVec N d) :
    let st := rppStateSeq g P Gmat ρ η x₀ d₀ dhat₀ e r
    RppIter g P Gmat ρ η (fun k ↦ (st k).1) (fun k ↦ (st k).2.1) (fun k ↦ (st k).2.2) e r :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

theorem privacyNoiseCond_zero {N d : ℕ} (x : ℕ → AgentVec N d) :
    PrivacyNoiseCond 0 0 x (fun _ ↦ 0) (fun _ ↦ 0) :=
  ⟨le_rfl, le_rfl, fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp,
    fun _ _ _ ↦ by simp⟩

theorem privacyNoiseCond_supp_one {N d : ℕ} {σe σr : ℝ} (hσe : 0 ≤ σe) (hσr : 0 ≤ σr)
    (x e r : ℕ → AgentVec N d) (he0 : e 0 = 0) (hr0 : r 0 = 0)
    (he2 : ∀ k, 2 ≤ k → e k = 0) (hr2 : ∀ k, 2 ≤ k → r k = 0)
    (he_step0 : ∀ i, ‖e 1 i‖ ≤ σe * ‖x 1 i - x 0 i‖)
    (he_step1 : ∀ i, ‖e 1 i‖ ≤ σe * ‖x 2 i - x 1 i‖)
    (hr_step0 : ∀ i, ‖r 1 i‖ ≤ σr * ‖x 1 i - x 0 i‖)
    (hr_step1 : ∀ i, ‖r 1 i‖ ≤ σr * ‖x 2 i - x 1 i‖) :
    PrivacyNoiseCond σe σr x e r := by
  have hsupp_bound : ∀ {σ : ℝ} (hσ : 0 ≤ σ) (v : ℕ → AgentVec N d),
      (∀ k, 2 ≤ k → v k = 0) → (∀ i, ‖v 1 i‖ ≤ σ * ‖x 1 i - x 0 i‖) →
      ∀ k, 1 ≤ k → ∀ i, ‖v k i‖ ^ 2 ≤ σ ^ 2 * ‖x k i - x (k - 1) i‖ ^ 2 := by
    intro σ hσ v hv2 hv1 k hk i
    rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk2
    · omega
    · simp only [Nat.sub_self]
      calc ‖v 1 i‖ ^ 2 ≤ (σ * ‖x 1 i - x 0 i‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hv1 i) 2
        _ = σ ^ 2 * ‖x 1 i - x 0 i‖ ^ 2 := by ring
    · rw [hv2 k hk2]
      simp [mul_nonneg (sq_nonneg σ) (sq_nonneg _)]
  have hsupp_diff : ∀ {σ : ℝ} (hσ : 0 ≤ σ) (v : ℕ → AgentVec N d),
      v 0 = 0 → (∀ k, 2 ≤ k → v k = 0) → (∀ i, ‖v 1 i‖ ≤ σ * ‖x 1 i - x 0 i‖) →
      (∀ i, ‖v 1 i‖ ≤ σ * ‖x 2 i - x 1 i‖) →
      ∀ k, 1 ≤ k → ∀ i, ‖v k i - v (k - 1) i‖ ^ 2 ≤ σ ^ 2 * ‖x k i - x (k - 1) i‖ ^ 2 := by
    intro σ hσ v hv0 hv2 h0 h1 k hk i
    rcases Nat.lt_trichotomy k 2 with hk2 | rfl | hk3
    · have hk1 : k = 1 := by omega
      subst hk1
      simp only [Nat.sub_self, hv0, PiLp.zero_apply, sub_zero]
      calc ‖v 1 i‖ ^ 2 ≤ (σ * ‖x 1 i - x 0 i‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (h0 i) 2
        _ = σ ^ 2 * ‖x 1 i - x 0 i‖ ^ 2 := by ring
    · rw [hv2 2 le_rfl, PiLp.zero_apply, zero_sub, norm_neg]
      calc ‖v 1 i‖ ^ 2 ≤ (σ * ‖x 2 i - x 1 i‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (h1 i) 2
        _ = σ ^ 2 * ‖x 2 i - x 1 i‖ ^ 2 := by ring
    · rw [hv2 k (by omega), hv2 (k - 1) (by omega)]
      simp [mul_nonneg (sq_nonneg σ) (sq_nonneg _)]
  exact ⟨hσe, hσr, hsupp_bound hσe e he2 he_step0, hsupp_diff hσe e he0 he2 he_step0 he_step1,
    hsupp_bound hσr r hr2 hr_step0, hsupp_diff hσr r hr0 hr2 hr_step0 hr_step1⟩

/-- Two-agent 1-dimensional stacked vector `(a, b) ∈ AgentVec 2 1`. -/
noncomputable def vecTwoOne (a b : ℝ) : AgentVec 2 1 :=
  WithLp.toLp 2 fun i : Fin 2 ↦ (if i = 0 then a else b) • EuclideanSpace.single 0 1

@[simp] theorem vecTwoOne_apply_zero (a b : ℝ) : vecTwoOne a b 0 0 = a := by
  simp [vecTwoOne]

@[simp] theorem vecTwoOne_apply_one (a b : ℝ) : vecTwoOne a b 1 0 = b := by
  simp [vecTwoOne]

theorem vecTwoOne_eq_iff (x : AgentVec 2 1) (a b : ℝ) :
    x = vecTwoOne a b ↔ x 0 0 = a ∧ x 1 0 = b := by
  refine ⟨fun h ↦ by subst h; simp, fun ⟨h0, h1⟩ ↦ ?_⟩
  refine WithLp.ofLp_injective 2 <| funext fun i ↦ WithLp.ofLp_injective 2 <| funext fun j ↦ ?_
  fin_cases j
  fin_cases i
  · simpa using h0
  · simpa using h1

theorem norm_vecTwoOne_apply (a b : ℝ) (i : Fin 2) :
    ‖vecTwoOne a b i‖ = if i = 0 then |a| else |b| := by
  fin_cases i <;> simp [vecTwoOne, norm_smul]

theorem rppAlg1_zero_noise_eq {N d : ℕ}
    {g : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {P Gmat : Matrix (Fin N) (Fin N) ℝ} {ρ η : ℝ} {x dvar dhat e r : ℕ → AgentVec N d}
    (hAlg : RppAlg1 g P Gmat ρ η 0 0 x dvar dhat e r) (k : ℕ) : e k = 0 ∧ r k = 0 := by
  cases k with
  | zero => exact ⟨hAlg.e_zero, hAlg.r_zero⟩
  | succ m =>
    have he : ∀ i, e (m + 1) i = 0 := fun i ↦ by
      have h := hAlg.noise.e_bound (m + 1) (Nat.le_add_left 1 m) i
      simp only [zero_pow two_ne_zero, zero_mul] at h
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _)))
    have hr : ∀ i, r (m + 1) i = 0 := fun i ↦ by
      have h := hAlg.noise.r_bound (m + 1) (Nat.le_add_left 1 m) i
      simp only [zero_pow two_ne_zero, zero_mul] at h
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _)))
    exact ⟨WithLp.ofLp_injective 2 <| funext he, WithLp.ofLp_injective 2 <| funext hr⟩

theorem rppStateStep_twoAgent
    {g : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    (α β ρ : ℝ) (xk dk ek rk : AgentVec 2 1) :
    let z0 := g 0 (xk 0) 0 + rk 0 0 +
      ρ * ((1 / 2 : ℝ) * ((xk 0 0 + dk 0 0 + ek 0 0) - (xk 1 0 + dk 1 0 + ek 1 0)))
    let z1 := g 1 (xk 1) 0 + rk 1 0 +
      ρ * ((1 / 2 : ℝ) * ((xk 1 0 + dk 1 0 + ek 1 0) - (xk 0 0 + dk 0 0 + ek 0 0)))
    let xNext := xk - Matrix.kronIdMap (matG α β twoAgentLap)
      (stackedGrad g xk + rk + ρ • Matrix.kronIdMap twoAgentLap (xk + dk + ek))
    xNext 0 0 = xk 0 0 - ((α - β / 2) * z0 + (β / 2) * z1) ∧
    xNext 1 0 = xk 1 0 - ((β / 2) * z0 + (α - β / 2) * z1) := by
  dsimp only
  rw [matG_twoAgentLap]
  simp only [PiLp.sub_apply]
  rw [kronIdMap_twoAgentMat_apply, kronIdMap_twoAgentMat_apply]
  simp only [PiLp.add_apply, stackedGrad_apply, PiLp.smul_apply, smul_eq_mul,
    kronIdMap_twoAgentLap_apply, ↓reduceIte, one_ne_zero]
  constructor <;> trivial

theorem twoAgentMat_one (r : ℝ) : r • (1 : Matrix (Fin 2) (Fin 2) ℝ) = twoAgentMat r 0 := by
  rw [twoAgentMat_def, zero_smul, sub_zero]

theorem twoAgentMat_smul (s a b : ℝ) : s • twoAgentMat a b = twoAgentMat (s * a) (s * b) := by
  rw [twoAgentMat_def, twoAgentMat_def, smul_sub, smul_smul, smul_smul]

theorem twoAgentMat_add (a₁ b₁ a₂ b₂ : ℝ) :
    twoAgentMat a₁ b₁ + twoAgentMat a₂ b₂ = twoAgentMat (a₁ + a₂) (b₁ + b₂) := by
  rw [twoAgentMat_def, twoAgentMat_def, twoAgentMat_def, add_smul, add_smul]
  abel

theorem twoAgentMat_sub (a₁ b₁ a₂ b₂ : ℝ) :
    twoAgentMat a₁ b₁ - twoAgentMat a₂ b₂ = twoAgentMat (a₁ - a₂) (b₁ - b₂) := by
  rw [twoAgentMat_def, twoAgentMat_def, twoAgentMat_def, sub_smul, sub_smul]
  abel

theorem augLag_twoAgent (f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ) (ρ : ℝ)
    (x dvar : AgentVec 2 1) :
    augLag f twoAgentLap ρ x dvar =
      f 0 (x 0) + f 1 (x 1) +
        (ρ / 2) * (x 0 0 - x 1 0) * (dvar 0 0 - dvar 1 0) +
        (ρ / 4) * (x 0 0 - x 1 0) ^ 2 := by
  rw [augLag_def, stackedObj_def, Fin.sum_univ_two, wNorm_twoAgentLap, PiLp.inner_apply,
    Fin.sum_univ_two]
  have h0 : ⟪x 0, (ρ • Matrix.kronIdMap twoAgentLap dvar) 0⟫_ℝ =
      x 0 0 * (ρ * ((1 / 2 : ℝ) * (dvar 0 0 - dvar 1 0))) := by
    rw [PiLp.inner_apply, Finset.univ_unique, Finset.sum_singleton]
    simp only [Fin.default_eq_zero, RCLike.inner_apply, conj_trivial, PiLp.smul_apply, smul_eq_mul,
      kronIdMap_twoAgentLap_apply, ↓reduceIte]
    ring
  have h1 : ⟪x 1, (ρ • Matrix.kronIdMap twoAgentLap dvar) 1⟫_ℝ =
      x 1 0 * (ρ * ((1 / 2 : ℝ) * (dvar 1 0 - dvar 0 0))) := by
    rw [PiLp.inner_apply, Finset.univ_unique, Finset.sum_singleton]
    simp only [Fin.default_eq_zero, RCLike.inner_apply, conj_trivial, PiLp.smul_apply, smul_eq_mul,
      kronIdMap_twoAgentLap_apply, one_ne_zero, ↓reduceIte]
    ring
  rw [h0, h1]
  ring

theorem norm_sq_vec (u : EuclideanSpace ℝ (Fin 1)) : ‖u‖ ^ 2 = u 0 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Finset.univ_unique, Finset.sum_singleton]
  simp [Fin.default_eq_zero, sq_abs]

theorem norm_vec_diff_coord (u v : EuclideanSpace ℝ (Fin 1)) :
    ‖u - v‖ = |u 0 - v 0| := by
  rw [PiLp.norm_eq_of_L2, Finset.univ_unique, Finset.sum_singleton]
  simp [Fin.default_eq_zero, Real.sqrt_sq_eq_abs]

theorem norm_sq_sub_smul_e0 (u : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    ‖u - t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ ^ 2 = (u 0 - t) ^ 2 := by
  rw [norm_sq_vec, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  simp

theorem norm_sq_add_smul_e0 (u : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    ‖u + t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ ^ 2 = (u 0 + t) ^ 2 := by
  rw [norm_sq_vec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  simp

theorem norm_sq_sub_e0 (u : EuclideanSpace ℝ (Fin 1)) :
    ‖u - EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ ^ 2 = (u 0 - 1) ^ 2 := by
  simpa using norm_sq_sub_smul_e0 u 1

theorem norm_sq_add_e0 (u : EuclideanSpace ℝ (Fin 1)) :
    ‖u + EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ ^ 2 = (u 0 + 1) ^ 2 := by
  simpa using norm_sq_add_smul_e0 u 1

theorem norm_sq_smul_e0 (t : ℝ) :
    ‖t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ ^ 2 = t ^ 2 := by
  rw [norm_sq_vec, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  simp

theorem inner_smul_e0 (s : ℝ) (u : EuclideanSpace ℝ (Fin 1)) :
    ⟪s • EuclideanSpace.single (0 : Fin 1) (1 : ℝ), u⟫_ℝ = s * u 0 := by
  rw [inner_smul_left, EuclideanSpace.inner_single_left]
  simp

theorem twoAgent_smooth_quad_shift (Mbar s : ℝ) (hMbar : 0 < Mbar) :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    IsLocalSmooth (fun _ ↦ Mbar)
      (fun (i : Fin 2) u ↦
        if i = 0 then (Mbar / 2) * ‖u - s • e₀‖ ^ 2 else (Mbar / 2) * ‖u + s • e₀‖ ^ 2)
      (fun (i : Fin 2) u ↦ if i = 0 then Mbar • (u - s • e₀) else Mbar • (u + s • e₀)) := by
  intro e₀
  refine ⟨fun _ ↦ hMbar, fun i ↦ ?_⟩
  fin_cases i
  · simpa using hasLipschitzGrad_quad_shift (E := EuclideanSpace ℝ (Fin 1)) (L := Mbar) hMbar.le
      (s • e₀)
  · simpa [sub_neg_eq_add] using
      hasLipschitzGrad_quad_shift (E := EuclideanSpace ℝ (Fin 1)) (L := Mbar) hMbar.le (-(s • e₀))

theorem twoAgent_smooth_quad_lin (Mbar : ℝ) (hMbar : 0 < Mbar)
    (b : Fin 2 → EuclideanSpace ℝ (Fin 1)) :
    IsLocalSmooth (fun _ ↦ Mbar)
      (fun i u ↦ (Mbar / 2) * ‖u‖ ^ 2 + ⟪b i, u⟫_ℝ) (fun i u ↦ Mbar • u + b i) :=
  ⟨fun _ ↦ hMbar, fun i ↦ by
    simpa [add_zero] using
      hasLipschitzGrad_quad_lin (E := EuclideanSpace ℝ (Fin 1)) hMbar.le (b i) 0⟩

theorem twoAgent_matG_posDef {P : Matrix (Fin 2) (Fin 2) ℝ} (hP_eq : P = twoAgentLap)
    {α β : ℝ} (hα : 0 < α) (hαβ : 0 < α - β) : (matG α β P).PosDef := by
  subst hP_eq
  rw [matG_twoAgentLap]
  exact twoAgentMat_posDef hα hαβ

theorem twoAgent_matB_posDef {P : Matrix (Fin 2) (Fin 2) ℝ} (hP_eq : P = twoAgentLap)
    {α β ρ : ℝ} (hα : 0 < α) (hαβ : 0 < α - β)
    (hB2 : 0 < (α - β)⁻¹ - ρ) : (matB α β ρ P).PosDef := by
  subst hP_eq
  rw [matB_twoAgentLap hα.ne' hαβ.ne']
  exact twoAgentMat_posDef (inv_pos.mpr hα) (by linarith)

/-- Standing regularity, graph-consensus, and positive-definiteness setup for the symmetric
two-agent shifted quadratic objective on `twoAgentLap`. -/
theorem twoAgent_quad_shift_setup {Mbar s α β ρ : ℝ}
    (hMbar : 0 < Mbar) (hα : 0 < α) (hαβ : 0 < α - β) (hB2 : 0 < (α - β)⁻¹ - ρ) :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun i u ↦ if i = 0 then (Mbar / 2) * ‖u - s • e₀‖ ^ 2 else (Mbar / 2) * ‖u + s • e₀‖ ^ 2
    let g : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun i u ↦ if i = 0 then Mbar • (u - s • e₀) else Mbar • (u + s • e₀)
    IsLocalSmooth (fun _ ↦ Mbar) f g ∧
    IsLowerBoundedObj f ∧
    IsNeighborSparse (⊤ : SimpleGraph (Fin 2)) twoAgentLap ∧
    (matG α β twoAgentLap).PosDef ∧
    IsConsensusMatrix twoAgentLap ∧
    (matB α β ρ twoAgentLap).PosDef := by
  intro e₀ f g
  refine ⟨twoAgent_smooth_quad_shift Mbar s hMbar,
    isLowerBoundedObj_of_nonneg fun i u ↦ by fin_cases i <;> dsimp [f] <;> positivity,
    isNeighborSparse_twoAgentLap,
    twoAgent_matG_posDef rfl hα hαβ,
    isConsensusMatrix_twoAgentLap,
    twoAgent_matB_posDef rfl hα hαβ hB2⟩

theorem condKappa_twoAgent {P : Matrix (Fin 2) (Fin 2) ℝ} (hP_eq : P = twoAgentLap)
    {α β ρ : ℝ} (hP : IsConsensusMatrix P) (hB : (matB α β ρ P).PosDef)
    (hα : α ≠ 0) (hαβ : α - β ≠ 0) :
    condKappa hP.isHermitian (by simp) hB.isHermitian ρ = max α⁻¹ ((α - β)⁻¹ - ρ) / ρ := by
  subst hP_eq
  have hlamB : Matrix.largestEigenvalue hB.isHermitian = max α⁻¹ ((α - β)⁻¹ - ρ) := by
    have hBeq : matB α β ρ twoAgentLap = twoAgentMat α⁻¹ (α⁻¹ - ((α - β)⁻¹ - ρ)) :=
      matB_twoAgentLap hα hαβ
    have h1 := largestEigenvalue_twoAgentMat α⁻¹ (α⁻¹ - ((α - β)⁻¹ - ρ))
    have hsub : α⁻¹ - (α⁻¹ - ((α - β)⁻¹ - ρ)) = (α - β)⁻¹ - ρ := by ring
    rw [hsub] at h1
    simpa [hBeq] using h1
  have hlamP2 : Matrix.secondSmallestEigenvalue hP.isHermitian (by simp) = 1 :=
    secondSmallestEigenvalue_twoAgentLap
  rw [condKappa_def, hlamB, hlamP2, mul_one]

theorem rppAlg1_twoAgent_x1
    {g : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    {α β ρ η σe σr : ℝ} {x dvar dhat e r : ℕ → AgentVec 2 1}
    (hAlg : RppAlg1 g twoAgentLap (matG α β twoAgentLap) ρ η σe σr x dvar dhat e r) :
    x 1 = vecTwoOne (-((α - β / 2) * g 0 0 0 + (β / 2) * g 1 0 0))
      (-((β / 2) * g 0 0 0 + (α - β / 2) * g 1 0 0)) := by
  have hx1 := hAlg.x_one
  rw [matG_twoAgentLap] at hx1
  rw [vecTwoOne_eq_iff]
  have h0 := congrArg (fun u : AgentVec 2 1 ↦ u 0 0) hx1
  have h1 := congrArg (fun u : AgentVec 2 1 ↦ u 1 0) hx1
  rw [PiLp.neg_apply, PiLp.neg_apply, kronIdMap_twoAgentMat_apply] at h0 h1
  simp only [↓reduceIte, one_ne_zero, stackedGrad_apply, PiLp.zero_apply] at h0 h1
  exact ⟨h0, h1⟩

theorem rppAlg1_twoAgent_x1_symm
    {g : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    {α β ρ η σe σr s : ℝ} {x dvar dhat e r : ℕ → AgentVec 2 1}
    (hAlg : RppAlg1 g twoAgentLap (matG α β twoAgentLap) ρ η σe σr x dvar dhat e r)
    (hg0 : g 0 0 0 = -s) (hg1 : g 1 0 0 = s) :
    x 1 = vecTwoOne (s * (α - β)) (-(s * (α - β))) := by
  rw [rppAlg1_twoAgent_x1 hAlg, hg0, hg1]
  congr 1 <;> ring

theorem rppIter_twoAgent_step
    {g : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    {α β ρ η : ℝ} {x dvar dhat e r : ℕ → AgentVec 2 1}
    (hIter : RppIter g twoAgentLap (matG α β twoAgentLap) ρ η x dvar dhat e r) (k : ℕ) :
    let z0 := g 0 (x k 0) 0 + r k 0 0 +
      ρ * ((1 / 2 : ℝ) * ((x k 0 0 + dvar k 0 0 + e k 0 0) -
        (x k 1 0 + dvar k 1 0 + e k 1 0)))
    let z1 := g 1 (x k 1) 0 + r k 1 0 +
      ρ * ((1 / 2 : ℝ) * ((x k 1 0 + dvar k 1 0 + e k 1 0) -
        (x k 0 0 + dvar k 0 0 + e k 0 0)))
    x (k + 1) = vecTwoOne (x k 0 0 - ((α - β / 2) * z0 + (β / 2) * z1))
      (x k 1 0 - ((β / 2) * z0 + (α - β / 2) * z1)) := by
  have hstep := rppStateStep_twoAgent (g := g) α β ρ (x k) (dvar k) (e k) (r k)
  rw [← hIter.primal k] at hstep
  exact (vecTwoOne_eq_iff (x (k + 1)) _ _).mpr hstep

theorem rppIter_twoAgent_dual_zero_eta0
    {g : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    {P Gmat : Matrix (Fin 2) (Fin 2) ℝ} {ρ : ℝ} {x dvar dhat e r : ℕ → AgentVec 2 1}
    (hIter : RppIter g P Gmat ρ 0 x dvar dhat e r) (hdh0 : dhat 0 = 0) :
    dvar 1 = x 1 := by
  have h := hIter.dual 0
  have hdh1 := hIter.dualHat 0
  rw [hdh0, zero_add] at hdh1
  change dvar 1 = dhat 1 + (0 : ℝ) • (dhat 1 - dhat 0) at h
  simpa [hdh1] using h

theorem rppIter_twoAgent_dual_one_eta0
    {g : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    {P Gmat : Matrix (Fin 2) (Fin 2) ℝ} {ρ : ℝ} {x dvar dhat e r : ℕ → AgentVec 2 1}
    (hIter : RppIter g P Gmat ρ 0 x dvar dhat e r) (hdh0 : dhat 0 = 0) :
    dvar 2 = x 1 + x 2 := by
  have h := hIter.dual 1
  have hdh1 : dhat 1 = x 1 := by simpa [hdh0] using hIter.dualHat 0
  have hdh2 := hIter.dualHat 1
  rw [hdh1] at hdh2
  change dvar 2 = dhat 2 + (0 : ℝ) • (dhat 2 - dhat 1) at h
  simpa [hdh2] using h

theorem rppAlg1_zero_witness
    (g : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
    (P : Matrix (Fin 2) (Fin 2) ℝ) (α β ρ η : ℝ)
    {Q : (ℕ → AgentVec 2 1) → (ℕ → AgentVec 2 1) → (ℕ → AgentVec 2 1) → Prop}
    (hAll : ∀ x dvar dhat e r : ℕ → AgentVec 2 1,
      RppAlg1 g P (matG α β P) ρ η 0 0 x dvar dhat e r → Q x dvar dhat) :
    (∃ x dvar dhat e r : ℕ → AgentVec 2 1,
      RppAlg1 g P (matG α β P) ρ η 0 0 x dvar dhat e r ∧ Q x dvar dhat) ∧
    (∀ x dvar dhat e r : ℕ → AgentVec 2 1,
      RppAlg1 g P (matG α β P) ρ η 0 0 x dvar dhat e r → Q x dvar dhat) := by
  let st := rppStateSeq g P (matG α β P) ρ η 0 0 0 (fun _ ↦ 0) (fun _ ↦ 0)
  let x₀ : ℕ → AgentVec 2 1 := fun k ↦ (st k).1
  let d₀ : ℕ → AgentVec 2 1 := fun k ↦ (st k).2.1
  let dh₀ : ℕ → AgentVec 2 1 := fun k ↦ (st k).2.2
  have hAlg0 : RppAlg1 g P (matG α β P) ρ η 0 0 x₀ d₀ dh₀ (fun _ ↦ 0) (fun _ ↦ 0) :=
    ⟨rppStateSeq_rppIter _ _ _ _ _ _ _ _ _ _, privacyNoiseCond_zero _, rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨⟨x₀, d₀, dh₀, fun _ ↦ 0, fun _ ↦ 0, hAlg0, hAll _ _ _ _ _ hAlg0⟩, hAll⟩

/-- Unrepaired Lyapunov potential from equation (21) of the paper, using `2 + η` and the
literal `(1/2) (σ_r I + σ_e ρ L)` and `(c/2) (|η| + σ_e) ρ L` terms. -/
noncomputable def paperPotential {N d : ℕ} [NeZero N]
    (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    {P Bmat : Matrix (Fin N) (Fin N) ℝ} (hP : P.IsHermitian) (hN : 2 ≤ N)
    (hB : Bmat.IsHermitian) (Mbar ρ η σe σr c : ℝ)
    (xNext xCur dNext : AgentVec N d) : ℝ :=
  augLag f P ρ xNext dNext +
    wNorm ((5 / 2 * (2 + η) * coeffD1 Mbar ρ η σe σr *
      condKappa hP hN hB ρ) • Bmat⁻¹ + (1 / 2 : ℝ) • (σr • 1 + (σe * ρ) • P)) (xNext - xCur) +
    (c / 2) * (ρ * wNorm P xNext +
      wNorm (Bmat + (Mbar + σr) • 1 + ((|η| + σe) * ρ) • P) (xNext - xCur)) -
    (η * ρ / 2) * wNorm P xNext

theorem paperPotential_def {N d : ℕ} [NeZero N]
    (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    {P Bmat : Matrix (Fin N) (Fin N) ℝ} (hP : P.IsHermitian) (hN : 2 ≤ N)
    (hB : Bmat.IsHermitian) (Mbar ρ η σe σr c : ℝ)
    (xNext xCur dNext : AgentVec N d) :
    paperPotential f hP hN hB Mbar ρ η σe σr c xNext xCur dNext =
      augLag f P ρ xNext dNext +
        wNorm ((5 / 2 * (2 + η) * coeffD1 Mbar ρ η σe σr *
          condKappa hP hN hB ρ) • Bmat⁻¹ + (1 / 2 : ℝ) • (σr • 1 + (σe * ρ) • P))
          (xNext - xCur) +
        (c / 2) * (ρ * wNorm P xNext +
          wNorm (Bmat + (Mbar + σr) • 1 + ((|η| + σe) * ρ) • P) (xNext - xCur)) -
        (η * ρ / 2) * wNorm P xNext := rfl

end ObjectiveAndSeqHelpers

end Papers.arxiv_2602_22670
