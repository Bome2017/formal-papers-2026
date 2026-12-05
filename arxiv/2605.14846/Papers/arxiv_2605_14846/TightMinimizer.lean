module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xingxiao Chen, Mark Cannon, "Successive
   convex optimization for transformer encoder model predictive control", arXiv:2605.14846,
   https://arxiv.org/abs/2605.14846v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14846.CcpAlgorithm

import Mathlib.Topology.Order.Compact

/-!
# Tight-Simplex Parameterization and Subproblem Minimizer Existence

Constructs the canonical tight-simplex decision tuple `tightIterate θ Xp uLin u` achieving the
smallest feasible simplices `C(αᵢ*, βᵢ*)` for any candidate control sequence `u`, proves its
feasibility and dominance `ccpSubCost (tightIterate u) ≤ ccpSubCost d` over every feasible
tuple `d`, establishes continuity of `u ↦ ccpSubCost ... (tightIterate ... u)`, and proves
unconditional existence of a global minimizer `dMin` for the Algorithm 1 subproblem whenever
`0 < lam`.

## Main declarations

- `Papers.arxiv_2605_14846.tightAlpha1`, `Papers.arxiv_2605_14846.tightBeta1`,
  `Papers.arxiv_2605_14846.tightAlpha2`, `Papers.arxiv_2605_14846.tightBeta2`,
  `Papers.arxiv_2605_14846.tightAlpha3`, `Papers.arxiv_2605_14846.tightBeta3`,
  `Papers.arxiv_2605_14846.tightIterate`: canonical tight-simplex parameterization.
- `Papers.arxiv_2605_14846.tightIterate_feasible`,
  `Papers.arxiv_2605_14846.ccpSubCost_tightIterate_le`: feasibility and optimality dominance.
- `Papers.arxiv_2605_14846.continuous_embedZ1`,
  `Papers.arxiv_2605_14846.continuous_tightIterate`,
  `Papers.arxiv_2605_14846.continuous_ccpSubCost_tightIterate`: continuity of tight-simplex maps.
- `Papers.arxiv_2605_14846.exists_isMinOn_ccpSubproblem`: unconditional global minimizer
  existence for the Algorithm 1 CCP subproblem when `0 < lam`.

## Source correspondence

- Algorithm 1 (`\label{alg:MCCPA}`, `root.tex` lines 688–763) and Section 6 (`\label{sec:converge}`,
  lines 765–817): `tightIterate`, `tightIterate_feasible`, `ccpSubCost_tightIterate_le`,
  `exists_isMinOn_ccpSubproblem`.

## Formalization Notes

None (Stage 2 applies `(√d_k)⁻¹` scaling per `root.tex` lines 470–471).
-/

@[expose] public section

namespace Papers.arxiv_2605_14846

open Finset Matrix

section TightMinimizer

variable {w p d_k : ℕ}

/-- Tight Stage-1 lower vector `α₁* = -P̲(Z₁(u))`. -/
noncomputable def tightAlpha1 (θ : TfeWeights w p d_k) (Xp : Matrix (Fin w) (Fin 2) ℝ)
    (uLin u : Vec p) : MatVec (w + p) (w + p) :=
  matToVec fun i j ↦ -stage1PLower θ (embedZ1 θ Xp uLin) (embedZ1 θ Xp u) i j

/-- Entrywise unfolding of `tightAlpha1`. -/
theorem tightAlpha1_apply (θ : TfeWeights w p d_k) (Xp : Matrix (Fin w) (Fin 2) ℝ)
    (uLin u : Vec p) (q : Fin (w + p) × Fin (w + p)) :
    tightAlpha1 θ Xp uLin u q = -stage1PLower θ (embedZ1 θ Xp uLin) (embedZ1 θ Xp u) q.1 q.2 :=
  rfl

/-- Tight Stage-1 upper sum `β₁* = ∑ᵢⱼ P̄ᵢⱼ(Z₁(u))`. -/
noncomputable def tightBeta1 (θ : TfeWeights w p d_k) (Xp : Matrix (Fin w) (Fin 2) ℝ)
    (uLin u : Vec p) : ℝ :=
  ∑ i, ∑ j, stage1PUpper θ (embedZ1 θ Xp uLin) (embedZ1 θ Xp u) i j

/-- Definitional unfolding of `tightBeta1`. -/
theorem tightBeta1_def (θ : TfeWeights w p d_k) (Xp : Matrix (Fin w) (Fin 2) ℝ)
    (uLin u : Vec p) :
    tightBeta1 θ Xp uLin u = ∑ i, ∑ j, stage1PUpper θ (embedZ1 θ Xp uLin) (embedZ1 θ Xp u) i j :=
  rfl

/-- Nonnegativity of the tight Stage-1 simplex scale `β₁* + ∑ α₁*`. -/
theorem tightScale1_nonneg (θ : TfeWeights w p d_k) (Xp : Matrix (Fin w) (Fin 2) ℝ)
    (uLin u : Vec p) :
    0 ≤ simplexScale (tightAlpha1 θ Xp uLin u) (tightBeta1 θ Xp uLin u) := by
  have hmem : matToVec (attnLogits θ (embedZ1 θ Xp u)) ∈
      shiftedSimplex (tightAlpha1 θ Xp uLin u) (tightBeta1 θ Xp uLin u) := by
    rw [mem_shiftedSimplex_iff]
    refine ⟨fun ⟨i, j⟩ ↦ ?_, ?_⟩
    · change -(-stage1PLower θ (embedZ1 θ Xp uLin) (embedZ1 θ Xp u) i j) ≤ _
      rw [neg_neg]
      exact stage1PLower_le_attnLogits θ _ _ i j
    · rw [Fintype.sum_prod_type]
      exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
        attnLogits_le_stage1PUpper θ _ _ i j
  exact shiftedSimplex_nonempty_iff.mp ⟨_, hmem⟩

/-- Tight Stage-2 lower vector `α₂*ᵢⱼ = sup_{v} (-R̲ᵢⱼ((√d_k)⁻¹ • vertex_v(α₁*, β₁*)))`. -/
noncomputable def tightAlpha2 (θ : TfeWeights w p d_k) (Xp : Matrix (Fin w) (Fin 2) ℝ)
    (uLin u : Vec p) : MatVec (w + p) (w + p) :=
  matToVec fun i j ↦
    (Finset.univ : Finset (Option (Fin (w + p) × Fin (w + p)))).sup' Finset.univ_nonempty
      fun v ↦ -stage2MatRLower ((Real.sqrt d_k)⁻¹ • attnLogits θ (embedZ1 θ Xp uLin))
        ((Real.sqrt d_k)⁻¹ •
          vecToMat (simplexVertex (tightAlpha1 θ Xp uLin u) (tightBeta1 θ Xp uLin u) v)) i j

/-- Entrywise unfolding of `tightAlpha2`. -/
theorem tightAlpha2_apply (θ : TfeWeights w p d_k) (Xp : Matrix (Fin w) (Fin 2) ℝ)
    (uLin u : Vec p) (q : Fin (w + p) × Fin (w + p)) :
    tightAlpha2 θ Xp uLin u q =
      (Finset.univ : Finset (Option (Fin (w + p) × Fin (w + p)))).sup' Finset.univ_nonempty
        fun v ↦ -stage2MatRLower ((Real.sqrt d_k)⁻¹ • attnLogits θ (embedZ1 θ Xp uLin))
          ((Real.sqrt d_k)⁻¹ •
            vecToMat (simplexVertex (tightAlpha1 θ Xp uLin u) (tightBeta1 θ Xp uLin u) v))
          q.1 q.2 :=
  rfl

/-- Tight Stage-2 upper sum `β₂* = sup_{v} ∑ᵢⱼ R̄ᵢⱼ((√d_k)⁻¹ • vertex_v(α₁*, β₁*))`. -/
noncomputable def tightBeta2 (θ : TfeWeights w p d_k) (Xp : Matrix (Fin w) (Fin 2) ℝ)
    (uLin u : Vec p) : ℝ :=
  (Finset.univ : Finset (Option (Fin (w + p) × Fin (w + p)))).sup' Finset.univ_nonempty
    fun v ↦ ∑ i, ∑ j, stage2MatRUpper ((Real.sqrt d_k)⁻¹ • attnLogits θ (embedZ1 θ Xp uLin))
      ((Real.sqrt d_k)⁻¹ •
        vecToMat (simplexVertex (tightAlpha1 θ Xp uLin u) (tightBeta1 θ Xp uLin u) v)) i j

/-- Definitional unfolding of `tightBeta2`. -/
theorem tightBeta2_def (θ : TfeWeights w p d_k) (Xp : Matrix (Fin w) (Fin 2) ℝ)
    (uLin u : Vec p) :
    tightBeta2 θ Xp uLin u =
      (Finset.univ : Finset (Option (Fin (w + p) × Fin (w + p)))).sup' Finset.univ_nonempty
        fun v ↦ ∑ i, ∑ j, stage2MatRUpper ((Real.sqrt d_k)⁻¹ • attnLogits θ (embedZ1 θ Xp uLin))
          ((Real.sqrt d_k)⁻¹ •
            vecToMat (simplexVertex (tightAlpha1 θ Xp uLin u) (tightBeta1 θ Xp uLin u) v))
          i j :=
  rfl

private lemma convexOn_univ_sum {E α : Type*} [AddCommMonoid E] [Module ℝ E]
    (s : Finset α) (f : α → E → ℝ) (hf : ∀ j ∈ s, ConvexOn ℝ Set.univ (f j)) :
    ConvexOn ℝ Set.univ (fun x : E ↦ ∑ j ∈ s, f j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using convexOn_const (0 : ℝ) convex_univ
  | @insert a t ha ih =>
    have hf_a : ConvexOn ℝ Set.univ (f a) := hf a (Finset.mem_insert_self a t)
    have hf_t : ConvexOn ℝ Set.univ (fun x ↦ ∑ j ∈ t, f j x) :=
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have heq : (fun x : E ↦ ∑ j ∈ insert a t, f j x) = fun x ↦ f a x + ∑ j ∈ t, f j x := by
      ext x; rw [Finset.sum_insert ha]
    rw [heq]
    exact hf_a.add hf_t

private lemma convexOn_univ_sum2 {E α β : Type*} [AddCommMonoid E] [Module ℝ E]
    [Fintype α] [Fintype β] (f : α → β → E → ℝ)
    (hf : ∀ i j, ConvexOn ℝ Set.univ (f i j)) :
    ConvexOn ℝ Set.univ (fun x : E ↦ ∑ i : α, ∑ j : β, f i j x) :=
  convexOn_univ_sum Finset.univ (fun i x ↦ ∑ j : β, f i j x)
    fun i _ ↦ convexOn_univ_sum Finset.univ (fun j x ↦ f i j x) fun j _ ↦ hf i j

/-- Nonnegativity of the tight Stage-2 simplex scale `β₂* + ∑ α₂*`. -/
theorem tightScale2_nonneg (θ : TfeWeights w p d_k) (Xp : Matrix (Fin w) (Fin 2) ℝ)
    (uLin u : Vec p) :
    0 ≤ simplexScale (tightAlpha2 θ Xp uLin u) (tightBeta2 θ Xp uLin u) := by
  let P := attnLogits θ (embedZ1 θ Xp u)
  let Pk := (Real.sqrt d_k)⁻¹ • attnLogits θ (embedZ1 θ Xp uLin)
  let R := rowSoftmax ((Real.sqrt d_k)⁻¹ • P)
  let scaleL : MatVec (w + p) (w + p) →ₗ[ℝ] MatVec (w + p) (w + p) :=
    (Real.sqrt d_k)⁻¹ • LinearMap.id
  have hP_mem : matToVec P ∈ shiftedSimplex (tightAlpha1 θ Xp uLin u) (tightBeta1 θ Xp uLin u) := by
    rw [mem_shiftedSimplex_iff]
    refine ⟨fun ⟨i, j⟩ ↦ ?_, ?_⟩
    · change -(-stage1PLower θ (embedZ1 θ Xp uLin) (embedZ1 θ Xp u) i j) ≤ _
      rw [neg_neg]
      exact stage1PLower_le_attnLogits θ _ _ i j
    · rw [Fintype.sum_prod_type]
      exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
        attnLogits_le_stage1PUpper θ _ _ i j
  have hs1 := tightScale1_nonneg θ Xp uLin u
  have hR_mem : matToVec R ∈ shiftedSimplex (tightAlpha2 θ Xp uLin u) (tightBeta2 θ Xp uLin u) := by
    rw [mem_shiftedSimplex_iff]
    refine ⟨fun ⟨i, j⟩ ↦ ?_, ?_⟩
    · have hle : -vecToMat (tightAlpha2 θ Xp uLin u) i j ≤
          stage2MatRLower Pk ((Real.sqrt d_k)⁻¹ • P) i j := by
        have hconc : ConcaveOn ℝ Set.univ (fun Q : MatVec (w + p) (w + p) ↦
            stage2MatRLower Pk ((Real.sqrt d_k)⁻¹ • vecToMat Q) i j) :=
          (concaveOn_univ_stage2MatRLower Pk i j).comp_linearMap scaleL
        refine (concaveOn_ge_of_vertices hconc hs1).mpr (fun v ↦ ?_) (matToVec P) hP_mem
        have hsup := Finset.le_sup' (f := fun v ↦ -stage2MatRLower Pk
          ((Real.sqrt d_k)⁻¹ •
            vecToMat (simplexVertex (tightAlpha1 θ Xp uLin u) (tightBeta1 θ Xp uLin u) v)) i j)
          (Finset.mem_univ v)
        have hneg : -vecToMat (tightAlpha2 θ Xp uLin u) i j =
            -((Finset.univ : Finset (Option (Fin (w + p) × Fin (w + p)))).sup' Finset.univ_nonempty
              fun v ↦ -stage2MatRLower Pk ((Real.sqrt d_k)⁻¹ • vecToMat (simplexVertex
                (tightAlpha1 θ Xp uLin u) (tightBeta1 θ Xp uLin u) v)) i j) := rfl
        rw [hneg]
        linarith
      exact (by simpa using hle : -tightAlpha2 θ Xp uLin u (i, j) ≤ _).trans
        (stage2MatRLower_le_rowSoftmax Pk ((Real.sqrt d_k)⁻¹ • P) i j)
    · rw [Fintype.sum_prod_type]
      have hcvx : ConvexOn ℝ Set.univ (fun Q : MatVec (w + p) (w + p) ↦
          ∑ i, ∑ j, stage2MatRUpper Pk ((Real.sqrt d_k)⁻¹ • vecToMat Q) i j) :=
        convexOn_univ_sum2 _ fun i j ↦
          (convexOn_univ_stage2MatRUpper Pk i j).comp_linearMap scaleL
      have hup : ∑ i, ∑ j, stage2MatRUpper Pk ((Real.sqrt d_k)⁻¹ • P) i j ≤
          tightBeta2 θ Xp uLin u :=
        (convexOn_le_of_vertices hcvx hs1).mpr (fun v ↦ Finset.le_sup'
          (f := fun v ↦ ∑ i, ∑ j, stage2MatRUpper Pk
            ((Real.sqrt d_k)⁻¹ •
              vecToMat (simplexVertex (tightAlpha1 θ Xp uLin u) (tightBeta1 θ Xp uLin u) v))
            i j)
          (Finset.mem_univ v)) (matToVec P) hP_mem
      exact (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
        rowSoftmax_le_stage2MatRUpper Pk ((Real.sqrt d_k)⁻¹ • P) i j).trans hup
  exact shiftedSimplex_nonempty_iff.mp ⟨_, hR_mem⟩

/-- Tight Stage-3 lower vector `α₃*ᵢⱼ = sup_{v} (-S̲ᵢⱼ(vertex_v(α₂*, β₂*), Z₁(u)))`. -/
noncomputable def tightAlpha3 (θ : TfeWeights w p d_k) (Xp : Matrix (Fin w) (Fin 2) ℝ)
    (uLin u : Vec p) : MatVec (w + p) d_k :=
  let Z₁k := embedZ1 θ Xp uLin
  let Rk := rowSoftmax ((Real.sqrt d_k)⁻¹ • attnLogits θ Z₁k)
  let Z₁ := embedZ1 θ Xp u
  matToVec fun i j ↦
    (Finset.univ : Finset (Option (Fin (w + p) × Fin (w + p)))).sup' Finset.univ_nonempty
      fun v ↦ -stage3SLower θ Rk Z₁k
        (vecToMat (simplexVertex (tightAlpha2 θ Xp uLin u) (tightBeta2 θ Xp uLin u) v)) Z₁ i j

/-- Entrywise unfolding of `tightAlpha3`. -/
theorem tightAlpha3_apply (θ : TfeWeights w p d_k) (Xp : Matrix (Fin w) (Fin 2) ℝ)
    (uLin u : Vec p) (q : Fin (w + p) × Fin d_k) :
    tightAlpha3 θ Xp uLin u q =
      (Finset.univ : Finset (Option (Fin (w + p) × Fin (w + p)))).sup' Finset.univ_nonempty
        fun v ↦ -stage3SLower θ
          (rowSoftmax ((Real.sqrt d_k)⁻¹ • attnLogits θ (embedZ1 θ Xp uLin)))
          (embedZ1 θ Xp uLin)
          (vecToMat (simplexVertex (tightAlpha2 θ Xp uLin u) (tightBeta2 θ Xp uLin u) v))
          (embedZ1 θ Xp u) q.1 q.2 :=
  rfl

/-- Tight Stage-3 upper sum `β₃* = sup_{v} ∑ᵢⱼ S̄ᵢⱼ(vertex_v(α₂*, β₂*), Z₁(u))`. -/
noncomputable def tightBeta3 (θ : TfeWeights w p d_k) (Xp : Matrix (Fin w) (Fin 2) ℝ)
    (uLin u : Vec p) : ℝ :=
  let Z₁k := embedZ1 θ Xp uLin
  let Rk := rowSoftmax ((Real.sqrt d_k)⁻¹ • attnLogits θ Z₁k)
  let Z₁ := embedZ1 θ Xp u
  (Finset.univ : Finset (Option (Fin (w + p) × Fin (w + p)))).sup' Finset.univ_nonempty
    fun v ↦ ∑ i, ∑ j, stage3SUpper θ Rk Z₁k
      (vecToMat (simplexVertex (tightAlpha2 θ Xp uLin u) (tightBeta2 θ Xp uLin u) v)) Z₁ i j

/-- Definitional unfolding of `tightBeta3`. -/
theorem tightBeta3_def (θ : TfeWeights w p d_k) (Xp : Matrix (Fin w) (Fin 2) ℝ)
    (uLin u : Vec p) :
    tightBeta3 θ Xp uLin u =
      (Finset.univ : Finset (Option (Fin (w + p) × Fin (w + p)))).sup' Finset.univ_nonempty
        fun v ↦ ∑ i, ∑ j, stage3SUpper θ
          (rowSoftmax ((Real.sqrt d_k)⁻¹ • attnLogits θ (embedZ1 θ Xp uLin)))
          (embedZ1 θ Xp uLin)
          (vecToMat (simplexVertex (tightAlpha2 θ Xp uLin u) (tightBeta2 θ Xp uLin u) v))
          (embedZ1 θ Xp u) i j :=
  rfl

/-- Canonical tight-simplex decision tuple `tightIterate θ Xp uLin u` for a control vector `u`. -/
noncomputable def tightIterate (θ : TfeWeights w p d_k) (Xp : Matrix (Fin w) (Fin 2) ℝ)
    (uLin u : Vec p) : CcpVars w p d_k :=
  (u,
    tightAlpha1 θ Xp uLin u, tightBeta1 θ Xp uLin u,
    tightAlpha2 θ Xp uLin u, tightBeta2 θ Xp uLin u,
    tightAlpha3 θ Xp uLin u, tightBeta3 θ Xp uLin u)

@[simp]
lemma ccpU_tightIterate (θ : TfeWeights w p d_k) (Xp : Matrix (Fin w) (Fin 2) ℝ)
    (uLin u : Vec p) :
    ccpU (tightIterate θ Xp uLin u) = u := rfl

/-- `tightIterate θ Xp uLin u` is feasible for Algorithm 1 for every `u : Vec p`. -/
theorem tightIterate_feasible (θ : TfeWeights w p d_k) (Xp : Matrix (Fin w) (Fin 2) ℝ)
    (uLin u : Vec p) :
    IsCcpFeasible θ Xp uLin (tightIterate θ Xp uLin u) := by
  let Z₁k := embedZ1 θ Xp uLin
  let Pk := attnLogits θ Z₁k
  let Rk := rowSoftmax ((Real.sqrt d_k)⁻¹ • Pk)
  let Z₁ := embedZ1 θ Xp u
  let scaleL : MatVec (w + p) (w + p) →ₗ[ℝ] MatVec (w + p) (w + p) :=
    (Real.sqrt d_k)⁻¹ • LinearMap.id
  have hs1 := tightScale1_nonneg θ Xp uLin u
  have hs2 := tightScale2_nonneg θ Xp uLin u
  refine ⟨⟨fun i j ↦ ?_, ?_⟩, ?_, ?_⟩
  · change -(-stage1PLower θ Z₁k Z₁ i j) ≤ stage1PLower θ Z₁k Z₁ i j
    rw [neg_neg]
  · simp [tightIterate, tightBeta1]
  · intro pMat hpMat
    refine ⟨fun i j ↦ ?_, ?_⟩
    · have hconc : ConcaveOn ℝ Set.univ (fun Q : MatVec (w + p) (w + p) ↦
          stage2MatRLower ((Real.sqrt d_k)⁻¹ • Pk) ((Real.sqrt d_k)⁻¹ • vecToMat Q) i j) :=
        (concaveOn_univ_stage2MatRLower ((Real.sqrt d_k)⁻¹ • Pk) i j).comp_linearMap scaleL
      refine (concaveOn_ge_of_vertices hconc hs1).mpr (fun v ↦ ?_) pMat hpMat
      have hsup := Finset.le_sup' (f := fun v ↦ -stage2MatRLower ((Real.sqrt d_k)⁻¹ • Pk)
        ((Real.sqrt d_k)⁻¹ •
          vecToMat (simplexVertex (tightAlpha1 θ Xp uLin u) (tightBeta1 θ Xp uLin u) v)) i j)
        (Finset.mem_univ v)
      have hneg : -vecToMat (ccpAlpha2 (tightIterate θ Xp uLin u)) i j =
          -((Finset.univ : Finset (Option (Fin (w + p) × Fin (w + p)))).sup' Finset.univ_nonempty
            fun v ↦ -stage2MatRLower ((Real.sqrt d_k)⁻¹ • Pk) ((Real.sqrt d_k)⁻¹ • vecToMat
              (simplexVertex (tightAlpha1 θ Xp uLin u) (tightBeta1 θ Xp uLin u) v)) i j) := rfl
      rw [hneg]
      linarith
    · have hsum_cvx : ConvexOn ℝ Set.univ (fun Q : MatVec (w + p) (w + p) ↦
          ∑ i, ∑ j, stage2MatRUpper ((Real.sqrt d_k)⁻¹ • Pk)
            ((Real.sqrt d_k)⁻¹ • vecToMat Q) i j) :=
        convexOn_univ_sum2 _ fun i j ↦
          (convexOn_univ_stage2MatRUpper ((Real.sqrt d_k)⁻¹ • Pk) i j).comp_linearMap scaleL
      exact (convexOn_le_of_vertices hsum_cvx hs1).mpr (fun v ↦ Finset.le_sup'
        (f := fun v ↦ ∑ i, ∑ j, stage2MatRUpper ((Real.sqrt d_k)⁻¹ • Pk)
          ((Real.sqrt d_k)⁻¹ •
            vecToMat (simplexVertex (tightAlpha1 θ Xp uLin u) (tightBeta1 θ Xp uLin u) v)) i j)
        (Finset.mem_univ v)) pMat hpMat
  · intro rMat hrMat
    refine ⟨fun i j ↦ ?_, ?_⟩
    · have hconc : ConcaveOn ℝ Set.univ (fun R : MatVec (w + p) (w + p) ↦
          stage3SLower θ Rk Z₁k (vecToMat R) Z₁ i j) :=
        (concaveOn_univ_stage3SLower θ Rk Z₁k i j).comp_affineMap
          (AffineMap.prod (AffineMap.id ℝ _) (AffineMap.const ℝ _ (matToVec Z₁)))
      refine (concaveOn_ge_of_vertices hconc hs2).mpr (fun v ↦ ?_) rMat hrMat
      have hsup := Finset.le_sup' (f := fun v ↦ -stage3SLower θ Rk Z₁k
        (vecToMat (simplexVertex (tightAlpha2 θ Xp uLin u) (tightBeta2 θ Xp uLin u) v)) Z₁ i j)
        (Finset.mem_univ v)
      have hneg : -vecToMat (ccpAlpha3 (tightIterate θ Xp uLin u)) i j =
          -((Finset.univ : Finset (Option (Fin (w + p) × Fin (w + p)))).sup' Finset.univ_nonempty
            fun v ↦ -stage3SLower θ Rk Z₁k (vecToMat (simplexVertex (tightAlpha2 θ Xp uLin u)
              (tightBeta2 θ Xp uLin u) v)) Z₁ i j) := rfl
      rw [hneg]
      linarith
    · have hsum_cvx : ConvexOn ℝ Set.univ (fun R : MatVec (w + p) (w + p) ↦
          ∑ i, ∑ j, stage3SUpper θ Rk Z₁k (vecToMat R) Z₁ i j) :=
        convexOn_univ_sum2 _ fun i j ↦ (convexOn_univ_stage3SUpper θ Rk Z₁k i j).comp_affineMap
          (AffineMap.prod (AffineMap.id ℝ _) (AffineMap.const ℝ _ (matToVec Z₁)))
      exact (convexOn_le_of_vertices hsum_cvx hs2).mpr (fun v ↦ Finset.le_sup'
        (f := fun v ↦ ∑ i, ∑ j, stage3SUpper θ Rk Z₁k
          (vecToMat (simplexVertex (tightAlpha2 θ Xp uLin u) (tightBeta2 θ Xp uLin u) v)) Z₁ i j)
        (Finset.mem_univ v)) rMat hrMat

/-- Nonnegativity of the tight Stage-3 simplex scale `β₃* + ∑ α₃*`. -/
theorem tightScale3_nonneg (θ : TfeWeights w p d_k) (Xp : Matrix (Fin w) (Fin 2) ℝ)
    (uLin u : Vec p) :
    0 ≤ simplexScale (tightAlpha3 θ Xp uLin u) (tightBeta3 θ Xp uLin u) :=
  shiftedSimplex_nonempty_iff.mp ⟨_, (tightIterate_feasible θ Xp uLin u).containments.2.2⟩

/-- Any feasible tuple `d` has larger simplices than `tightIterate` at `d.u`:
`C(tight_3) ⊆ C(α₃, β₃)`, and hence `ccpSubCost (tightIterate d.u) ≤ ccpSubCost d`. -/
theorem ccpSubCost_tightIterate_le {θ : TfeWeights w p d_k} {Xp : Matrix (Fin w) (Fin 2) ℝ}
    {uLin yRef : Vec p} {uPrev lam : ℝ} {d : CcpVars w p d_k}
    (hd : IsCcpFeasible θ Xp uLin d) :
    ccpSubCost θ Xp yRef uPrev lam (tightIterate θ Xp uLin (ccpU d)) ≤
      ccpSubCost θ Xp yRef uPrev lam d := by
  have ht_feas := tightIterate_feasible θ Xp uLin (ccpU d)
  have h1_sub : shiftedSimplex (tightAlpha1 θ Xp uLin (ccpU d)) (tightBeta1 θ Xp uLin (ccpU d)) ⊆
      shiftedSimplex (ccpAlpha1 d) (ccpBeta1 d) := by
    intro x hx
    rw [mem_shiftedSimplex_iff] at hx ⊢
    refine ⟨fun ⟨i, j⟩ ↦ ?_, ?_⟩
    · have hxi := hx.1 (i, j)
      change -(-stage1PLower θ (embedZ1 θ Xp uLin) (embedZ1 θ Xp (ccpU d)) i j) ≤ x (i, j) at hxi
      rw [neg_neg] at hxi
      exact (hd.1.1 i j).trans hxi
    · rw [Fintype.sum_prod_type] at hx ⊢
      exact hx.2.trans hd.1.2
  have h2_sub : shiftedSimplex (tightAlpha2 θ Xp uLin (ccpU d)) (tightBeta2 θ Xp uLin (ccpU d)) ⊆
      shiftedSimplex (ccpAlpha2 d) (ccpBeta2 d) := by
    intro x hx
    rw [mem_shiftedSimplex_iff] at hx ⊢
    have hs1 := tightScale1_nonneg θ Xp uLin (ccpU d)
    have hα2 : ∀ i j, tightAlpha2 θ Xp uLin (ccpU d) (i, j) ≤ ccpAlpha2 d (i, j) := by
      intro i j
      dsimp only [tightAlpha2, matToVec_apply]
      refine Finset.sup'_le Finset.univ_nonempty _ fun v _ ↦ ?_
      have hv_mem := h1_sub (by
        rw [shiftedSimplex_eq_convexHull_vertices hs1]
        exact subset_convexHull ℝ _ ⟨v, rfl⟩)
      have h2 := (hd.2.1 _ hv_mem).1 i j
      linarith [show vecToMat (ccpAlpha2 d) i j = ccpAlpha2 d (i, j) from rfl]
    have hβ2 : tightBeta2 θ Xp uLin (ccpU d) ≤ ccpBeta2 d := by
      refine Finset.sup'_le Finset.univ_nonempty _ fun v _ ↦ ?_
      have hv_mem := h1_sub (by
        rw [shiftedSimplex_eq_convexHull_vertices hs1]
        exact subset_convexHull ℝ _ ⟨v, rfl⟩)
      exact (hd.2.1 _ hv_mem).2
    exact ⟨fun ⟨i, j⟩ ↦ (neg_le_neg (hα2 i j)).trans (hx.1 (i, j)), hx.2.trans hβ2⟩
  have h3_sub : shiftedSimplex (tightAlpha3 θ Xp uLin (ccpU d)) (tightBeta3 θ Xp uLin (ccpU d)) ⊆
      shiftedSimplex (ccpAlpha3 d) (ccpBeta3 d) := by
    intro x hx
    rw [mem_shiftedSimplex_iff] at hx ⊢
    have hs2 := tightScale2_nonneg θ Xp uLin (ccpU d)
    have hα3 : ∀ i j, tightAlpha3 θ Xp uLin (ccpU d) (i, j) ≤ ccpAlpha3 d (i, j) := by
      intro i j
      dsimp only [tightAlpha3, matToVec_apply]
      refine Finset.sup'_le Finset.univ_nonempty _ fun v _ ↦ ?_
      have hv_mem := h2_sub (by
        rw [shiftedSimplex_eq_convexHull_vertices hs2]
        exact subset_convexHull ℝ _ ⟨v, rfl⟩)
      have h3 := (hd.2.2 _ hv_mem).1 i j
      linarith [show vecToMat (ccpAlpha3 d) i j = ccpAlpha3 d (i, j) from rfl]
    have hβ3 : tightBeta3 θ Xp uLin (ccpU d) ≤ ccpBeta3 d := by
      refine Finset.sup'_le Finset.univ_nonempty _ fun v _ ↦ ?_
      have hv_mem := h2_sub (by
        rw [shiftedSimplex_eq_convexHull_vertices hs2]
        exact subset_convexHull ℝ _ ⟨v, rfl⟩)
      exact (hd.2.2 _ hv_mem).2
    exact ⟨fun ⟨i, j⟩ ↦ (neg_le_neg (hα3 i j)).trans (hx.1 (i, j)), hx.2.trans hβ3⟩
  let f : MatVec (w + p) d_k → ℝ := fun s ↦
    ‖readoutY θ (embedZ1 θ Xp (ccpU d)) (vecToMat s) - yRef‖ ^ 2
  have hf_cvx : ConvexOn ℝ Set.univ f :=
    (convexOn_univ_readoutErrSq θ Xp yRef).comp_affineMap
      (AffineMap.prod (AffineMap.const ℝ _ (ccpU d)) (AffineMap.id ℝ _))
  have hs3_t : 0 ≤ simplexScale (tightAlpha3 θ Xp uLin (ccpU d)) (tightBeta3 θ Xp uLin (ccpU d)) :=
    shiftedSimplex_nonempty_iff.mp ⟨_, ht_feas.containments.2.2⟩
  have hs3_d : 0 ≤ simplexScale (ccpAlpha3 d) (ccpBeta3 d) :=
    shiftedSimplex_nonempty_iff.mp ⟨_, hd.containments.2.2⟩
  have hsup_le : sSup (f '' shiftedSimplex (tightAlpha3 θ Xp uLin (ccpU d))
      (tightBeta3 θ Xp uLin (ccpU d))) ≤
      sSup (f '' shiftedSimplex (ccpAlpha3 d) (ccpBeta3 d)) := by
    rw [sSup_shiftedSimplex_eq_sup'_vertices hf_cvx hs3_t,
      sSup_shiftedSimplex_eq_sup'_vertices hf_cvx hs3_d]
    refine Finset.sup'_le _ _ fun v _ ↦ ?_
    have hv_mem : simplexVertex (tightAlpha3 θ Xp uLin (ccpU d))
        (tightBeta3 θ Xp uLin (ccpU d)) v ∈ shiftedSimplex (ccpAlpha3 d) (ccpBeta3 d) :=
      h3_sub (by
        rw [shiftedSimplex_eq_convexHull_vertices hs3_t]
        exact subset_convexHull ℝ _ ⟨v, rfl⟩)
    exact (convexOn_le_of_vertices hf_cvx hs3_d).mpr
      (fun u ↦ Finset.le_sup' (fun u ↦ f (simplexVertex (ccpAlpha3 d) (ccpBeta3 d) u))
        (Finset.mem_univ u)) _ hv_mem
  rw [ccpSubCost_def, ccpSubCost_def]
  change sSup (f '' shiftedSimplex (tightAlpha3 θ Xp uLin (ccpU d))
      (tightBeta3 θ Xp uLin (ccpU d))) + lam * ‖deltaU uPrev (ccpU d)‖ ^ 2 ≤
    sSup (f '' shiftedSimplex (ccpAlpha3 d) (ccpBeta3 d)) + lam * ‖deltaU uPrev (ccpU d)‖ ^ 2
  linarith

private lemma continuous_finset_sum' {X α : Type*} [TopologicalSpace X]
    (s : Finset α) (f : α → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using continuous_const
  | @insert a t ha ih =>
    have ha_c : Continuous (f a) := hf a (Finset.mem_insert_self a t)
    have ht_c : Continuous (fun x ↦ ∑ i ∈ t, f i x) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x := by
      ext x; rw [Finset.sum_insert ha]
    rw [heq]
    exact ha_c.add ht_c

/-- Continuity of `embedZ1 θ Xp` on `Vec p`. -/
theorem continuous_embedZ1 (θ : TfeWeights w p d_k) (Xp : Matrix (Fin w) (Fin 2) ℝ) :
    Continuous (fun u : Vec p ↦ matToVec (embedZ1 θ Xp u)) :=
  AffineMap.continuous_of_finiteDimensional (embedZ1Affine θ Xp)

private lemma continuous_matRow_comp {X : Type*} [TopologicalSpace X] {m n : ℕ}
    {f : X → MatVec m n} (hf : Continuous f) (i : Fin m) :
    Continuous (fun x ↦ matRow (vecToMat (f x)) i) := by
  have hof : Continuous (fun x ↦ (f x).ofLp) := (PiLp.continuous_ofLp 2 _).comp hf
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ (continuous_apply (i, j)).comp hof)

private lemma continuous_queryRow_comp {X : Type*} [TopologicalSpace X] (θ : TfeWeights w p d_k)
    {f : X → MatVec (w + p) d_k} (hf : Continuous f) (i : Fin (w + p)) :
    Continuous (fun x ↦ queryRow θ (vecToMat (f x)) i) := by
  have hof : Continuous (fun x ↦ (f x).ofLp) := (PiLp.continuous_ofLp 2 _).comp hf
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun c ↦ ?_)
  refine (continuous_finset_sum' Finset.univ (fun l x ↦ (f x).ofLp (i, l) * θ.wQ c l)
    fun l _ ↦ ((continuous_apply (i, l)).comp hof).mul continuous_const).add continuous_const

private lemma continuous_keyRow_comp {X : Type*} [TopologicalSpace X] (θ : TfeWeights w p d_k)
    {f : X → MatVec (w + p) d_k} (hf : Continuous f) (j : Fin (w + p)) :
    Continuous (fun x ↦ keyRow θ (vecToMat (f x)) j) := by
  have hof : Continuous (fun x ↦ (f x).ofLp) := (PiLp.continuous_ofLp 2 _).comp hf
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun c ↦ ?_)
  refine (continuous_finset_sum' Finset.univ (fun l x ↦ (f x).ofLp (j, l) * θ.wK c l)
    fun l _ ↦ ((continuous_apply (j, l)).comp hof).mul continuous_const).add continuous_const

private lemma continuous_valueCol_comp {X : Type*} [TopologicalSpace X] (θ : TfeWeights w p d_k)
    {f : X → MatVec (w + p) d_k} (hf : Continuous f) (j : Fin d_k) :
    Continuous (fun x ↦ valueCol θ (vecToMat (f x)) j) := by
  have hof : Continuous (fun x ↦ (f x).ofLp) := (PiLp.continuous_ofLp 2 _).comp hf
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  refine (continuous_finset_sum' Finset.univ (fun c x ↦ (f x).ofLp (i, c) * θ.wV j c)
    fun c _ ↦ ((continuous_apply (i, c)).comp hof).mul continuous_const).add continuous_const

private lemma continuous_attnLogits_comp {X : Type*} [TopologicalSpace X] (θ : TfeWeights w p d_k)
    {f : X → MatVec (w + p) d_k} (hf : Continuous f) (i j : Fin (w + p)) :
    Continuous (fun x ↦ attnLogits θ (vecToMat (f x)) i j) := by
  simp_rw [attnLogits_apply]
  exact (continuous_queryRow_comp θ hf i).inner (continuous_keyRow_comp θ hf j)

private lemma continuous_stage1PLower_comp {X : Type*} [TopologicalSpace X] (θ : TfeWeights w p d_k)
    {f₁ f₂ : X → MatVec (w + p) d_k} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (i j : Fin (w + p)) :
    Continuous (fun x ↦ stage1PLower θ (vecToMat (f₁ x)) (vecToMat (f₂ x)) i j) := by
  have hq1 := continuous_queryRow_comp θ hf₁ i
  have hq2 := continuous_queryRow_comp θ hf₂ i
  have hk1 := continuous_keyRow_comp θ hf₁ j
  have hk2 := continuous_keyRow_comp θ hf₂ j
  simp_rw [stage1PLower_eq_sub_sq]
  exact (continuous_attnLogits_comp θ hf₂ i j).sub
    (continuous_const.mul (((hq2.sub hq1).add (hk2.sub hk1)).norm.pow 2))

private lemma continuous_stage1PUpper_comp {X : Type*} [TopologicalSpace X] (θ : TfeWeights w p d_k)
    {f₁ f₂ : X → MatVec (w + p) d_k} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (i j : Fin (w + p)) :
    Continuous (fun x ↦ stage1PUpper θ (vecToMat (f₁ x)) (vecToMat (f₂ x)) i j) := by
  have hq1 := continuous_queryRow_comp θ hf₁ i
  have hq2 := continuous_queryRow_comp θ hf₂ i
  have hk1 := continuous_keyRow_comp θ hf₁ j
  have hk2 := continuous_keyRow_comp θ hf₂ j
  simp_rw [stage1PUpper_eq_add_sq]
  exact (continuous_attnLogits_comp θ hf₂ i j).add
    (continuous_const.mul (((hq2.sub hq1).sub (hk2.sub hk1)).norm.pow 2))

private lemma continuous_lseTangent_comp {X : Type*} [TopologicalSpace X] {n : ℕ}
    {fk f : X → MatVec n n} (hfk : Continuous fk) (hf : Continuous f) (i : Fin n) :
    Continuous (fun x ↦ lseTangent (vecToMat (fk x) i) (vecToMat (f x) i)) := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨i⟩
  have hfk_e : ∀ l : Fin n, Continuous (fun x ↦ vecToMat (fk x) i l) := fun l ↦
    (continuous_apply (i, l)).comp ((PiLp.continuous_ofLp 2 _).comp hfk)
  have hf_e : ∀ l : Fin n, Continuous (fun x ↦ vecToMat (f x) i l) := fun l ↦
    (continuous_apply (i, l)).comp ((PiLp.continuous_ofLp 2 _).comp hf)
  have hsum_exp : Continuous (fun x ↦ ∑ l : Fin n, Real.exp (vecToMat (fk x) i l)) :=
    continuous_finset_sum' Finset.univ _ fun l _ ↦ Real.continuous_exp.comp (hfk_e l)
  have hsum_ne : ∀ x, ∑ l : Fin n, Real.exp (vecToMat (fk x) i l) ≠ 0 := fun x ↦
    (Finset.sum_pos (fun l _ ↦ Real.exp_pos _) hne).ne'
  have hlse :
      Continuous (fun x ↦ (Finset.univ : Finset (Fin n)).logSumExp (vecToMat (fk x) i)) := by
    have heq : (fun x ↦ (Finset.univ : Finset (Fin n)).logSumExp (vecToMat (fk x) i)) =
        fun x ↦ Real.log (∑ l : Fin n, Real.exp (vecToMat (fk x) i l)) := by
      ext x
      rw [← Real.exp_injective.eq_iff, Finset.exp_logSumExp hne,
        Real.exp_log (Finset.sum_pos (fun l _ ↦ Real.exp_pos _) hne)]
    rw [heq]
    exact hsum_exp.log hsum_ne
  have hsoft : ∀ l : Fin n,
      Continuous (fun x ↦ (Finset.univ : Finset (Fin n)).softmax (vecToMat (fk x) i) l) :=
    fun l ↦ by
    simp_rw [Finset.softmax_apply]
    exact (Real.continuous_exp.comp (hfk_e l)).div hsum_exp hsum_ne
  change Continuous fun x ↦
    (Finset.univ : Finset (Fin n)).logSumExp (vecToMat (fk x) i) +
      ∑ l : Fin n, (Finset.univ : Finset (Fin n)).softmax (vecToMat (fk x) i) l *
        (vecToMat (f x) i l - vecToMat (fk x) i l)
  exact hlse.add (continuous_finset_sum' Finset.univ _ fun l _ ↦
    (hsoft l).mul ((hf_e l).sub (hfk_e l)))

private lemma continuous_stage2MatRUpper_comp {X : Type*} [TopologicalSpace X] {n : ℕ}
    {fk f : X → MatVec n n} (hfk : Continuous fk) (hf : Continuous f) (i j : Fin n) :
    Continuous (fun x ↦ stage2MatRUpper (vecToMat (fk x)) (vecToMat (f x)) i j) := by
  have hf_e : Continuous (fun x ↦ vecToMat (f x) i j) :=
    (continuous_apply (i, j)).comp ((PiLp.continuous_ofLp 2 _).comp hf)
  change Continuous fun x ↦
    Real.exp (vecToMat (f x) i j - lseTangent (vecToMat (fk x) i) (vecToMat (f x) i))
  exact Real.continuous_exp.comp (hf_e.sub (continuous_lseTangent_comp hfk hf i))

private lemma continuous_stage2MatRLower_comp {X : Type*} [TopologicalSpace X] {n : ℕ}
    {fk f : X → MatVec n n} (hfk : Continuous fk) (hf : Continuous f) (i j : Fin n) :
    Continuous (fun x ↦ stage2MatRLower (vecToMat (fk x)) (vecToMat (f x)) i j) := by
  have hf_e : ∀ l : Fin n, Continuous (fun x ↦ vecToMat (f x) i l) := fun l ↦
    (continuous_apply (i, l)).comp ((PiLp.continuous_ofLp 2 _).comp hf)
  have hlse := continuous_lseTangent_comp hfk hf i
  change Continuous fun x ↦
    1 - ∑ l ∈ Finset.univ.erase j,
      Real.exp (vecToMat (f x) i l - lseTangent (vecToMat (fk x) i) (vecToMat (f x) i))
  exact continuous_const.sub (continuous_finset_sum' (Finset.univ.erase j) _ fun l _ ↦
    Real.continuous_exp.comp ((hf_e l).sub hlse))

private lemma continuous_stage3SLower_comp {X : Type*} [TopologicalSpace X] (θ : TfeWeights w p d_k)
    {frk fr : X → MatVec (w + p) (w + p)} {fzk fz : X → MatVec (w + p) d_k}
    (hfrk : Continuous frk) (hfzk : Continuous fzk) (hfr : Continuous fr) (hfz : Continuous fz)
    (i : Fin (w + p)) (j : Fin d_k) :
    Continuous (fun x ↦ stage3SLower θ (vecToMat (frk x)) (vecToMat (fzk x))
      (vecToMat (fr x)) (vecToMat (fz x)) i j) := by
  have hrk := continuous_matRow_comp hfrk i
  have hvk := continuous_valueCol_comp θ hfzk j
  have hr := continuous_matRow_comp hfr i
  have hv := continuous_valueCol_comp θ hfz j
  simp_rw [stage3SLower_def]
  exact (((continuous_const.mul ((hrk.add hvk).norm.pow 2)).sub
    (continuous_const.mul ((hr.sub hv).norm.pow 2))).add
    (continuous_const.mul ((hrk.add hvk).inner (hr.sub hrk)))).add
    (continuous_const.mul ((hrk.add hvk).inner (hv.sub hvk)))

private lemma continuous_stage3SUpper_comp {X : Type*} [TopologicalSpace X] (θ : TfeWeights w p d_k)
    {frk fr : X → MatVec (w + p) (w + p)} {fzk fz : X → MatVec (w + p) d_k}
    (hfrk : Continuous frk) (hfzk : Continuous fzk) (hfr : Continuous fr) (hfz : Continuous fz)
    (i : Fin (w + p)) (j : Fin d_k) :
    Continuous (fun x ↦ stage3SUpper θ (vecToMat (frk x)) (vecToMat (fzk x))
      (vecToMat (fr x)) (vecToMat (fz x)) i j) := by
  have hrk := continuous_matRow_comp hfrk i
  have hvk := continuous_valueCol_comp θ hfzk j
  have hr := continuous_matRow_comp hfr i
  have hv := continuous_valueCol_comp θ hfz j
  simp_rw [stage3SUpper_def]
  exact (((continuous_const.mul ((hr.add hv).norm.pow 2)).sub
    (continuous_const.mul ((hrk.sub hvk).norm.pow 2))).sub
    (continuous_const.mul ((hrk.sub hvk).inner (hr.sub hrk)))).add
    (continuous_const.mul ((hrk.sub hvk).inner (hv.sub hvk)))

private theorem continuous_tight1_prod (θ : TfeWeights w p d_k) (Xp : Matrix (Fin w) (Fin 2) ℝ) :
    Continuous (fun q : Vec p × Vec p ↦ tightAlpha1 θ Xp q.1 q.2) ∧
      Continuous (fun q : Vec p × Vec p ↦ tightBeta1 θ Xp q.1 q.2) := by
  have hz1 : Continuous (fun q : Vec p × Vec p ↦ matToVec (embedZ1 θ Xp q.1)) :=
    (continuous_embedZ1 θ Xp).comp continuous_fst
  have hz2 : Continuous (fun q : Vec p × Vec p ↦ matToVec (embedZ1 θ Xp q.2)) :=
    (continuous_embedZ1 θ Xp).comp continuous_snd
  constructor
  · have heq : (fun q : Vec p × Vec p ↦ tightAlpha1 θ Xp q.1 q.2) =
        fun q ↦ matToVec fun i j ↦
          -stage1PLower θ (vecToMat (matToVec (embedZ1 θ Xp q.1)))
            (vecToMat (matToVec (embedZ1 θ Xp q.2))) i j := by
      ext q ⟨i, j⟩
      simp only [tightAlpha1, vecToMat_matToVec]
    rw [heq]
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun ⟨i, j⟩ ↦
      (continuous_stage1PLower_comp θ hz1 hz2 i j).neg)
  · have heq : (fun q : Vec p × Vec p ↦ tightBeta1 θ Xp q.1 q.2) =
        fun q ↦ ∑ i, ∑ j,
          stage1PUpper θ (vecToMat (matToVec (embedZ1 θ Xp q.1)))
            (vecToMat (matToVec (embedZ1 θ Xp q.2))) i j := by
      ext q
      simp only [tightBeta1, vecToMat_matToVec]
    rw [heq]
    exact continuous_finset_sum' Finset.univ _ fun i _ ↦
      continuous_finset_sum' Finset.univ _ fun j _ ↦
        continuous_stage1PUpper_comp θ hz1 hz2 i j

private theorem continuous_tight2_prod (θ : TfeWeights w p d_k) (Xp : Matrix (Fin w) (Fin 2) ℝ) :
    Continuous (fun q : Vec p × Vec p ↦ tightAlpha2 θ Xp q.1 q.2) ∧
      Continuous (fun q : Vec p × Vec p ↦ tightBeta2 θ Xp q.1 q.2) := by
  obtain ⟨ha1, hb1⟩ := continuous_tight1_prod θ Xp
  have hv : ∀ v, Continuous (fun q : Vec p × Vec p ↦
      (Real.sqrt d_k)⁻¹ •
        simplexVertex (tightAlpha1 θ Xp q.1 q.2) (tightBeta1 θ Xp q.1 q.2) v) := by
    intro v
    have hv0 : Continuous (fun q : Vec p × Vec p ↦
        simplexVertex (tightAlpha1 θ Xp q.1 q.2) (tightBeta1 θ Xp q.1 q.2) v) :=
      (AffineMap.continuous_of_finiteDimensional (simplexVertexAffine v)).comp (ha1.prodMk hb1)
    exact (continuous_const (y := (Real.sqrt d_k)⁻¹)).smul hv0
  have hpk : Continuous (fun q : Vec p × Vec p ↦
      (Real.sqrt d_k)⁻¹ • matToVec (attnLogits θ (embedZ1 θ Xp q.1))) := by
    have hz1 : Continuous (fun q : Vec p × Vec p ↦ matToVec (embedZ1 θ Xp q.1)) :=
      (continuous_embedZ1 θ Xp).comp continuous_fst
    have hpk0 : Continuous (fun q : Vec p × Vec p ↦
        matToVec (attnLogits θ (embedZ1 θ Xp q.1))) := by
      have heq : (fun q : Vec p × Vec p ↦ matToVec (attnLogits θ (embedZ1 θ Xp q.1))) =
          fun q ↦ matToVec fun i j ↦
            attnLogits θ (vecToMat (matToVec (embedZ1 θ Xp q.1))) i j := by
        ext q ⟨i, j⟩
        simp only [vecToMat_matToVec]
      rw [heq]
      exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun ⟨i, j⟩ ↦
        continuous_attnLogits_comp θ hz1 i j)
    exact (continuous_const (y := (Real.sqrt d_k)⁻¹)).smul hpk0
  constructor
  · have heq : (fun q : Vec p × Vec p ↦ tightAlpha2 θ Xp q.1 q.2) =
        fun q ↦ matToVec fun i j ↦
          (Finset.univ : Finset (Option (Fin (w + p) × Fin (w + p)))).sup' Finset.univ_nonempty
            fun v ↦ -stage2MatRLower
              (vecToMat ((Real.sqrt d_k)⁻¹ • matToVec (attnLogits θ (embedZ1 θ Xp q.1))))
              (vecToMat ((Real.sqrt d_k)⁻¹ •
                simplexVertex (tightAlpha1 θ Xp q.1 q.2) (tightBeta1 θ Xp q.1 q.2) v))
              i j := by
      ext q ⟨i, j⟩
      simp only [tightAlpha2, vecToMat_smul, vecToMat_matToVec]
    rw [heq]
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun ⟨i, j⟩ ↦ ?_)
    exact Continuous.finset_sup'_apply Finset.univ_nonempty fun v _ ↦
      (continuous_stage2MatRLower_comp hpk (hv v) i j).neg
  · have heq : (fun q : Vec p × Vec p ↦ tightBeta2 θ Xp q.1 q.2) =
        fun q ↦
          (Finset.univ : Finset (Option (Fin (w + p) × Fin (w + p)))).sup' Finset.univ_nonempty
            fun v ↦ ∑ i, ∑ j, stage2MatRUpper
              (vecToMat ((Real.sqrt d_k)⁻¹ • matToVec (attnLogits θ (embedZ1 θ Xp q.1))))
              (vecToMat ((Real.sqrt d_k)⁻¹ •
                simplexVertex (tightAlpha1 θ Xp q.1 q.2) (tightBeta1 θ Xp q.1 q.2) v))
              i j := by
      ext q
      simp only [tightBeta2, vecToMat_smul, vecToMat_matToVec]
    rw [heq]
    refine Continuous.finset_sup'_apply Finset.univ_nonempty fun v _ ↦ ?_
    exact continuous_finset_sum' Finset.univ _ fun i _ ↦
      continuous_finset_sum' Finset.univ _ fun j _ ↦
        continuous_stage2MatRUpper_comp hpk (hv v) i j

/-- Joint continuity of `(uLin, u) ↦ tightIterate θ Xp uLin u` on `Vec p × Vec p`. -/
theorem continuous_tightIterate_prod (θ : TfeWeights w p d_k) (Xp : Matrix (Fin w) (Fin 2) ℝ) :
    Continuous (fun q : Vec p × Vec p ↦ tightIterate θ Xp q.1 q.2) := by
  obtain ⟨ha1, hb1⟩ := continuous_tight1_prod θ Xp
  obtain ⟨ha2, hb2⟩ := continuous_tight2_prod θ Xp
  have hz1 : Continuous (fun q : Vec p × Vec p ↦ matToVec (embedZ1 θ Xp q.1)) :=
    (continuous_embedZ1 θ Xp).comp continuous_fst
  have hz2 : Continuous (fun q : Vec p × Vec p ↦ matToVec (embedZ1 θ Xp q.2)) :=
    (continuous_embedZ1 θ Xp).comp continuous_snd
  have hrk : Continuous (fun q : Vec p × Vec p ↦
      matToVec (rowSoftmax ((Real.sqrt d_k)⁻¹ • attnLogits θ (embedZ1 θ Xp q.1)))) := by
    have hpk : Continuous (fun q : Vec p × Vec p ↦
        matToVec (attnLogits θ (embedZ1 θ Xp q.1))) := by
      have heq : (fun q : Vec p × Vec p ↦ matToVec (attnLogits θ (embedZ1 θ Xp q.1))) =
          fun q ↦ matToVec fun i j ↦
            attnLogits θ (vecToMat (matToVec (embedZ1 θ Xp q.1))) i j := by
        ext q ⟨i, j⟩
        simp only [vecToMat_matToVec]
      rw [heq]
      exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun ⟨i, j⟩ ↦
        continuous_attnLogits_comp θ hz1 i j)
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun ⟨i, j⟩ ↦ ?_)
    have hne : (Finset.univ : Finset (Fin (w + p))).Nonempty := Finset.univ_nonempty_iff.mpr ⟨i⟩
    have hpk_e : ∀ l : Fin (w + p), Continuous (fun q : Vec p × Vec p ↦
        ((Real.sqrt d_k)⁻¹ • attnLogits θ (embedZ1 θ Xp q.1)) i l) := fun l ↦
      continuous_const.mul ((continuous_apply (i, l)).comp ((PiLp.continuous_ofLp 2 _).comp hpk))
    have hsum_exp : Continuous (fun q : Vec p × Vec p ↦
        ∑ l : Fin (w + p),
          Real.exp (((Real.sqrt d_k)⁻¹ • attnLogits θ (embedZ1 θ Xp q.1)) i l)) :=
      continuous_finset_sum' Finset.univ _ fun l _ ↦ Real.continuous_exp.comp (hpk_e l)
    have hsum_ne : ∀ q : Vec p × Vec p,
        ∑ l : Fin (w + p),
          Real.exp (((Real.sqrt d_k)⁻¹ • attnLogits θ (embedZ1 θ Xp q.1)) i l) ≠ 0 := fun q ↦
      (Finset.sum_pos (fun l _ ↦ Real.exp_pos _) hne).ne'
    change Continuous fun q : Vec p × Vec p ↦
      (Finset.univ : Finset (Fin (w + p))).softmax
        (((Real.sqrt d_k)⁻¹ • attnLogits θ (embedZ1 θ Xp q.1)) i) j
    simp_rw [Finset.softmax_apply]
    exact (Real.continuous_exp.comp (hpk_e j)).div hsum_exp hsum_ne
  have hv : ∀ v, Continuous (fun q : Vec p × Vec p ↦
      simplexVertex (tightAlpha2 θ Xp q.1 q.2) (tightBeta2 θ Xp q.1 q.2) v) := fun v ↦
    (AffineMap.continuous_of_finiteDimensional (simplexVertexAffine v)).comp (ha2.prodMk hb2)
  have ha3 : Continuous (fun q : Vec p × Vec p ↦ tightAlpha3 θ Xp q.1 q.2) := by
    have heq : (fun q : Vec p × Vec p ↦ tightAlpha3 θ Xp q.1 q.2) =
        fun q ↦ matToVec fun i j ↦
          (Finset.univ : Finset (Option (Fin (w + p) × Fin (w + p)))).sup' Finset.univ_nonempty
            fun v ↦ -stage3SLower θ
              (vecToMat (matToVec
                (rowSoftmax ((Real.sqrt d_k)⁻¹ • attnLogits θ (embedZ1 θ Xp q.1)))))
              (vecToMat (matToVec (embedZ1 θ Xp q.1)))
              (vecToMat (simplexVertex (tightAlpha2 θ Xp q.1 q.2) (tightBeta2 θ Xp q.1 q.2) v))
              (vecToMat (matToVec (embedZ1 θ Xp q.2))) i j := by
      ext q ⟨i, j⟩
      simp only [tightAlpha3, vecToMat_matToVec]
    rw [heq]
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun ⟨i, j⟩ ↦ ?_)
    exact Continuous.finset_sup'_apply Finset.univ_nonempty fun v _ ↦
      (continuous_stage3SLower_comp θ hrk hz1 (hv v) hz2 i j).neg
  have hb3 : Continuous (fun q : Vec p × Vec p ↦ tightBeta3 θ Xp q.1 q.2) := by
    have heq : (fun q : Vec p × Vec p ↦ tightBeta3 θ Xp q.1 q.2) =
        fun q ↦
          (Finset.univ : Finset (Option (Fin (w + p) × Fin (w + p)))).sup' Finset.univ_nonempty
            fun v ↦ ∑ i, ∑ j, stage3SUpper θ
              (vecToMat (matToVec
                (rowSoftmax ((Real.sqrt d_k)⁻¹ • attnLogits θ (embedZ1 θ Xp q.1)))))
              (vecToMat (matToVec (embedZ1 θ Xp q.1)))
              (vecToMat (simplexVertex (tightAlpha2 θ Xp q.1 q.2) (tightBeta2 θ Xp q.1 q.2) v))
              (vecToMat (matToVec (embedZ1 θ Xp q.2))) i j := by
      ext q
      simp only [tightBeta3, vecToMat_matToVec]
    rw [heq]
    refine Continuous.finset_sup'_apply Finset.univ_nonempty fun v _ ↦ ?_
    exact continuous_finset_sum' Finset.univ _ fun i _ ↦
      continuous_finset_sum' Finset.univ _ fun j _ ↦
        continuous_stage3SUpper_comp θ hrk hz1 (hv v) hz2 i j
  exact continuous_snd.prodMk (ha1.prodMk (hb1.prodMk (ha2.prodMk (hb2.prodMk (ha3.prodMk hb3)))))

/-- Joint continuity of `(uLin, u) ↦ ccpSubCost ... (tightIterate θ Xp uLin u)` on
`Vec p × Vec p`. -/
theorem continuous_ccpSubCost_tightIterate_prod (θ : TfeWeights w p d_k)
    (Xp : Matrix (Fin w) (Fin 2) ℝ) (yRef : Vec p) (uPrev lam : ℝ) :
    Continuous (fun q : Vec p × Vec p ↦
      ccpSubCost θ Xp yRef uPrev lam (tightIterate θ Xp q.1 q.2)) := by
  have heq :
      (fun q : Vec p × Vec p ↦ ccpSubCost θ Xp yRef uPrev lam (tightIterate θ Xp q.1 q.2)) =
      fun q ↦
        (Finset.univ : Finset (Option (Fin (w + p) × Fin d_k))).sup' Finset.univ_nonempty
          (fun v ↦ ‖readoutY θ (embedZ1 θ Xp q.2)
            (vecToMat (simplexVertex (tightAlpha3 θ Xp q.1 q.2) (tightBeta3 θ Xp q.1 q.2) v)) -
            yRef‖ ^ 2) +
          lam * ‖deltaU uPrev q.2‖ ^ 2 := by
    ext q
    have hfeas := tightIterate_feasible θ Xp q.1 q.2
    have hs3 : 0 ≤ simplexScale (tightAlpha3 θ Xp q.1 q.2) (tightBeta3 θ Xp q.1 q.2) :=
      shiftedSimplex_nonempty_iff.mp ⟨_, hfeas.containments.2.2⟩
    exact ccpSubCost_eq_sup'_vertices θ Xp yRef uPrev lam hs3
  rw [heq]
  have htight := continuous_tightIterate_prod θ Xp
  have ha3 : Continuous (fun q : Vec p × Vec p ↦ tightAlpha3 θ Xp q.1 q.2) :=
    continuous_fst.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
      (continuous_snd.comp (continuous_snd.comp htight)))))
  have hb3 : Continuous (fun q : Vec p × Vec p ↦ tightBeta3 θ Xp q.1 q.2) :=
    continuous_snd.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
      (continuous_snd.comp (continuous_snd.comp htight)))))
  have hz2 : Continuous (fun q : Vec p × Vec p ↦ matToVec (embedZ1 θ Xp q.2)) :=
    (continuous_embedZ1 θ Xp).comp continuous_snd
  have hread : Continuous (fun r : MatVec (w + p) d_k × MatVec (w + p) d_k ↦
      readoutY θ (vecToMat r.1) (vecToMat r.2)) :=
    AffineMap.continuous_of_finiteDimensional (readoutYAffine θ)
  refine Continuous.add (Continuous.finset_sup'_apply Finset.univ_nonempty fun v _ ↦ ?_) ?_
  · have hv : Continuous (fun q : Vec p × Vec p ↦
        simplexVertex (tightAlpha3 θ Xp q.1 q.2) (tightBeta3 θ Xp q.1 q.2) v) :=
      (AffineMap.continuous_of_finiteDimensional (simplexVertexAffine v)).comp (ha3.prodMk hb3)
    have herr : Continuous (fun q : Vec p × Vec p ↦
        readoutY θ (embedZ1 θ Xp q.2) (vecToMat (simplexVertex (tightAlpha3 θ Xp q.1 q.2)
          (tightBeta3 θ Xp q.1 q.2) v)) - yRef) :=
      (hread.comp (hz2.prodMk hv)).sub continuous_const
    exact (herr.norm).pow 2
  · exact continuous_const.mul (((continuous_deltaU uPrev).comp continuous_snd).norm.pow 2)

/-- Continuity of `u ↦ tightIterate θ Xp uLin u`. -/
theorem continuous_tightIterate (θ : TfeWeights w p d_k) (Xp : Matrix (Fin w) (Fin 2) ℝ)
    (uLin : Vec p) :
    Continuous (tightIterate θ Xp uLin) :=
  Continuous.comp (g := fun q : Vec p × Vec p ↦ tightIterate θ Xp q.1 q.2)
    (f := fun u : Vec p ↦ (uLin, u))
    (continuous_tightIterate_prod θ Xp)
    (continuous_const.prodMk continuous_id)

/-- Continuity of the tight-simplex subproblem cost `u ↦ ccpSubCost ... (tightIterate ... u)`. -/
theorem continuous_ccpSubCost_tightIterate (θ : TfeWeights w p d_k)
    (Xp : Matrix (Fin w) (Fin 2) ℝ) (uLin yRef : Vec p) (uPrev lam : ℝ) :
    Continuous (fun u : Vec p ↦ ccpSubCost θ Xp yRef uPrev lam (tightIterate θ Xp uLin u)) :=
  Continuous.comp (g := fun q : Vec p × Vec p ↦
      ccpSubCost θ Xp yRef uPrev lam (tightIterate θ Xp q.1 q.2))
    (f := fun u : Vec p ↦ (uLin, u))
    (continuous_ccpSubCost_tightIterate_prod θ Xp yRef uPrev lam)
    (continuous_const.prodMk continuous_id)

/-- Unconditional existence of a global minimizer `dMin` for the Algorithm 1 subproblem when
`0 < lam`. -/
theorem exists_isMinOn_ccpSubproblem (θ : TfeWeights w p d_k) (Xp : Matrix (Fin w) (Fin 2) ℝ)
    (uLin yRef : Vec p) (uPrev : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ∃ dMin : CcpVars w p d_k,
      IsCcpFeasible θ Xp uLin dMin ∧
        IsMinOn (ccpSubCost θ Xp yRef uPrev lam) {d | IsCcpFeasible θ Xp uLin d} dMin := by
  let g : Vec p → ℝ := fun u ↦ ccpSubCost θ Xp yRef uPrev lam (tightIterate θ Xp uLin u)
  have hg_cont : Continuous g := continuous_ccpSubCost_tightIterate θ Xp uLin yRef uPrev lam
  let C : ℝ := mpcCost θ Xp yRef uPrev lam uLin
  let u0Vec : Vec p := WithLp.toLp 2 (fun _ ↦ uPrev)
  have hdu0 : deltaU uPrev u0Vec = 0 := by
    ext j
    rw [deltaU_def]
    simp only [u0Vec, PiLp.zero_apply]
    split_ifs <;> ring
  let R : ℝ := ((p : ℝ) ^ 2 * (C / lam)).sqrt + 1
  have hR_pos : 0 < R := by positivity
  let B : Set (Vec p) := Metric.closedBall u0Vec R
  have hB_comp : IsCompact B := isCompact_closedBall u0Vec R
  have hB_ne : B.Nonempty := ⟨u0Vec, Metric.mem_closedBall_self hR_pos.le⟩
  obtain ⟨uMin, _, huMin_min⟩ := hB_comp.exists_isMinOn hB_ne hg_cont.continuousOn
  have huMin_le : g uMin ≤ C := by
    by_cases huLin_mem : uLin ∈ B
    · have h1 := huMin_min huLin_mem
      have h2 : g uLin ≤ ccpSubCost θ Xp yRef uPrev lam (singletonIterate θ Xp uLin) := by
        simpa [g] using ccpSubCost_tightIterate_le (singletonIterate_feasible θ Xp uLin)
      rw [ccpSubCost_singletonIterate] at h2
      exact h1.trans h2
    · exfalso
      have hgt : R < dist uLin u0Vec := by simpa [B, Metric.mem_closedBall] using huLin_mem
      have hcoer : C < lam * ‖deltaU uPrev uLin‖ ^ 2 := by
        have hdu_sq := deltaU_coercive_sq uPrev uLin u0Vec
        rw [hdu0, sub_zero, ← dist_eq_norm] at hdu_sq
        have hp_pos : 0 < (p : ℝ) := by
          by_contra hp0
          have hp_eq : p = 0 := Nat.eq_zero_of_not_pos fun hp ↦ hp0 (Nat.cast_pos.mpr hp)
          subst hp_eq
          have heq : uLin = u0Vec := Subsingleton.elim _ _
          rw [heq, dist_self] at hgt
          linarith
        have hdist_gt : (p : ℝ) ^ 2 * (C / lam) < dist uLin u0Vec ^ 2 := by
          have hR_sq : (p : ℝ) ^ 2 * (C / lam) < R ^ 2 := by
            have h0 : 0 ≤ (p : ℝ) ^ 2 * (C / lam) :=
              mul_nonneg (sq_nonneg _) (div_nonneg (mpcCost_nonneg θ Xp yRef uPrev hlam.le uLin)
                hlam.le)
            have hs : ((p : ℝ) ^ 2 * (C / lam)).sqrt < R := by simp [R]
            calc
              (p : ℝ) ^ 2 * (C / lam)
                = ((p : ℝ) ^ 2 * (C / lam)).sqrt ^ 2 := (Real.sq_sqrt h0).symm
              _ < R ^ 2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg ((p : ℝ) ^ 2 * (C / lam))]) hs
          exact hR_sq.trans (sq_lt_sq' (by linarith) hgt)
        have hmul_lt : C / lam < ‖deltaU uPrev uLin‖ ^ 2 := by
          have hp2 : 0 < (p : ℝ) ^ 2 := sq_pos_of_pos hp_pos
          nlinarith
        exact ((div_lt_iff₀ hlam).mp hmul_lt).trans_eq (mul_comm _ _)
      have hle_mpc : lam * ‖deltaU uPrev uLin‖ ^ 2 ≤ C := by
        dsimp only [C]
        rw [mpcCost_def]
        linarith [sq_nonneg ‖tfePredict θ Xp uLin - yRef‖]
      linarith
  refine ⟨tightIterate θ Xp uLin uMin, tightIterate_feasible θ Xp uLin uMin, fun d hd ↦ ?_⟩
  have htight_le := ccpSubCost_tightIterate_le (yRef := yRef) (uPrev := uPrev) (lam := lam) hd
  change g (ccpU d) ≤ ccpSubCost θ Xp yRef uPrev lam d at htight_le
  by_cases hmem : ccpU d ∈ B
  · exact (huMin_min hmem).trans htight_le
  · have hgt : R < dist (ccpU d) u0Vec := by simpa [B, Metric.mem_closedBall] using hmem
    have hdu_sq := deltaU_coercive_sq uPrev (ccpU d) u0Vec
    rw [hdu0, sub_zero, ← dist_eq_norm] at hdu_sq
    have hp_pos : 0 < (p : ℝ) := by
      by_contra hp0
      have hp_eq : p = 0 := Nat.eq_zero_of_not_pos fun hp ↦ hp0 (Nat.cast_pos.mpr hp)
      subst hp_eq
      have heq : ccpU d = u0Vec := Subsingleton.elim _ _
      rw [heq, dist_self] at hgt
      linarith
    have hR_sq : (p : ℝ) ^ 2 * (C / lam) < R ^ 2 := by
      have h0 : 0 ≤ (p : ℝ) ^ 2 * (C / lam) :=
        mul_nonneg (sq_nonneg _) (div_nonneg (mpcCost_nonneg θ Xp yRef uPrev hlam.le uLin) hlam.le)
      have hs : ((p : ℝ) ^ 2 * (C / lam)).sqrt < R := by simp [R]
      calc
        (p : ℝ) ^ 2 * (C / lam)
          = ((p : ℝ) ^ 2 * (C / lam)).sqrt ^ 2 := (Real.sq_sqrt h0).symm
        _ < R ^ 2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg ((p : ℝ) ^ 2 * (C / lam))]) hs
    have hdist_gt : (p : ℝ) ^ 2 * (C / lam) < dist (ccpU d) u0Vec ^ 2 :=
      hR_sq.trans (sq_lt_sq' (by linarith) hgt)
    have hdiv_lt : C / lam < ‖deltaU uPrev (ccpU d)‖ ^ 2 := by
      have hp2 : 0 < (p : ℝ) ^ 2 := sq_pos_of_pos hp_pos
      nlinarith
    have hmul_lt : C < lam * ‖deltaU uPrev (ccpU d)‖ ^ 2 :=
      ((div_lt_iff₀ hlam).mp hdiv_lt).trans_eq (mul_comm _ _)
    have hmpc_le_g : lam * ‖deltaU uPrev (ccpU d)‖ ^ 2 ≤ g (ccpU d) := by
      have h1 : lam * ‖deltaU uPrev (ccpU d)‖ ^ 2 ≤ mpcCost θ Xp yRef uPrev lam (ccpU d) := by
        rw [mpcCost_def]
        linarith [sq_nonneg ‖tfePredict θ Xp (ccpU d) - yRef‖]
      have h2 := (tightIterate_feasible θ Xp uLin (ccpU d)).mpcCost_le_ccpSubCost
        (yRef := yRef) (uPrev := uPrev) (lam := lam)
      simp only [ccpU_tightIterate] at h2
      exact h1.trans h2
    exact huMin_le.trans (hmul_lt.le.trans (hmpc_le_g.trans htight_le))

end TightMinimizer

end Papers.arxiv_2605_14846
